// fast-diff: a faster drop-in for makefun-diff 1.0.0 (MIT).
//
// run(input) returns exactly the answer makefun-diff 1.0.0's diffPatch returns
// for { old, new }: the same patch format, the same edit script. The rule, as
// the reference states it in vendor/makefun-diff/index.js:
//
//   Lines: a text is cut after every "\n" (the only separator); a last line
//   with no "\n" is a line too; two lines are equal only when they are the
//   same code units, newline or its absence included.
//   Edit script: the common prefix of lines is kept, then the common suffix
//   of the lines left; between them, Myers's greedy search from the first
//   lines, which keeps on each diagonal the path reaching furthest into the
//   old text and, when a deletion and an insertion reach the same point, the
//   deletion's (jsdiff takes the insertion's), never moves past either
//   text's end, prunes no edge diagonal, and follows every run of lines
//   equal in both as far as it goes; the first path to reach both ends is
//   the script.
//   Patch: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then
//   per hunk "@ os ol ns nl" and per line "= / - / +" lines; up to 3 kept
//   lines before/after each change run, runs at most 6 kept lines apart
//   share a hunk; a line ending its text with no newline is written with
//   one and followed by "%". Identical texts are the first line alone.
//
// How this is faster than the reference while answering identically:
//   * Lines are interned to small integer ids once, so the search compares
//     ints, never strings, and the common prefix/suffix scan is cheap.
//   * The search keeps, per edit count d, one Int32Array of the furthest
//     old position reached on each diagonal (the same values the
//     reference's path objects carry), with -1 for an unreachable diagonal.
//     No object is allocated per (d, k): the inner loop is plain typed
//     array reads and writes, and each diagonal's "snake" is a tight loop
//     over the id arrays.
//   * The script is rebuilt afterwards by walking the stored diagonals
//     back from the first (d, k) that reaches both ends, re-applying the
//     reference's tie-break (deletion wins) at every step, so the rebuilt
//     runs are the reference's runs.
//   * The patch is rendered with the reference's own formatting, ported
//     line for line, over the same runs.
//
// Nothing is cached between calls: every run(input) builds its own tables
// and answers its case alone. No dependencies, no I/O, no network.

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every distinct line to an id (one map for both texts, so equal
  // lines share an id); the search then compares ints.
  const ids = new Map();
  let nextId = 0;
  const A = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = a[i];
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    A[i] = id;
  }
  const B = new Int32Array(m);
  for (let j = 0; j < m; j++) {
    const s = b[j];
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    B[j] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const a0 = prefix;
  const b0 = prefix;
  const N = n - suffix - prefix;
  const M = m - suffix - prefix;

  // Myers's greedy search over the middle [a0, a0+N) x [b0, b0+M).
  // Vs[d] is an Int32Array of length 2d+1: Vs[d][k+d] is the furthest old
  // position (lines consumed, x) the best d-edit path reaches on diagonal
  // k = x - y after following its run of equal lines, or -1 when no
  // d-edit path reaches k. The predecessors are read from Vs[d-1] only,
  // exactly as the reference reads its (d-1) paths.
  const Vs = [];
  let x = 0;
  let y = 0;
  while (x < N && y < M && A[a0 + x] === B[b0 + y]) { x++; y++; }
  const v0 = new Int32Array(1);
  v0[0] = x;
  Vs.push(v0);
  let D = 0;
  let K = 0;
  if (!(x >= N && y >= M)) {
    outer:
    for (let d = 1; d <= N + M; d++) {
      const prev = Vs[d - 1];
      const cur = new Int32Array(2 * d + 1);
      Vs.push(cur);
      for (let k = -d; k <= d; k += 2) {
        const idx = k + d;
        // Diagonal k-1 (deletion) lives at prev[(k-1)+(d-1)] = prev[k+d-2];
        // diagonal k+1 (insertion) at prev[(k+1)+(d-1)] = prev[k+d].
        // Either is absent at the edges (k = -d / k = d) or unreachable.
        const removeX = k === -d ? -1 : prev[k + d - 2];
        const addX = k === d ? -1 : prev[k + d];
        // A move past the end of either text is no candidate.
        const canRemove = removeX >= 0 && removeX < N;
        const canAdd = addX >= 0 && (addX - 1 - k) < M;
        if (!canRemove && !canAdd) { cur[idx] = -1; continue; }
        // The candidate further into the old text, the deletion when both
        // reach the same point: deletion's x is removeX + 1, insertion's
        // is addX, so deletion wins exactly when removeX >= addX - 1.
        if (canRemove && (!canAdd || removeX >= addX - 1)) {
          x = removeX + 1;
        } else {
          x = addX;
        }
        y = x - k;
        // Follow every run of lines equal in both as far as it goes.
        while (x < N && y < M && A[a0 + x] === B[b0 + y]) { x++; y++; }
        cur[idx] = x;
        if (x >= N && y >= M) { D = d; K = k; break outer; }
      }
    }
  }

  // Rebuild the edit script by walking back from the first (D, K) that
  // reached both ends, re-applying the tie-break at every step. The list
  // is collected end-first (each step's snake, then its edit) and reversed.
  const ops = [];
  let d = D;
  let k = K;
  x = Vs[D][K + D];
  while (d > 0) {
    const prev = Vs[d - 1];
    const removeX = k === -d ? -1 : prev[k + d - 2];
    const addX = k === d ? -1 : prev[k + d];
    const canRemove = removeX >= 0 && removeX < N;
    const canAdd = addX >= 0 && (addX - 1 - k) < M;
    let xMid;
    let prevK;
    let prevX;
    let kind;
    if (canRemove && (!canAdd || removeX >= addX - 1)) {
      xMid = removeX + 1; prevK = k - 1; prevX = removeX; kind = DELETE;
    } else {
      xMid = addX; prevK = k + 1; prevX = addX; kind = INSERT;
    }
    const snake = x - xMid;
    if (snake > 0) ops.push({ kind: KEEP, count: snake });
    ops.push({ kind, count: 1 });
    x = prevX; k = prevK; d--;
  }
  if (x > 0) ops.push({ kind: KEEP, count: x });
  ops.reverse();

  // The runs: the prefix, the script, the suffix; adjacent runs of one
  // kind merged (the reference keeps them separate, which formats the same).
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs.length > 0 ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, prefix);
  for (let i = 0; i < ops.length; i++) pushRun(ops[i].kind, ops[i].count);
  pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i++) {
    const r = runs[i];
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * 3 kept lines apart share one.
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let i = 0; i < hunks.length; i++) {
    const h = hunks[i];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let j = 0; j < h.length; j++) {
      const c = h[j];
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let t = 0; t < c.dels; t++) out.push(written(DELETE, a[c.o + t]));
      for (let t = 0; t < c.ins; t++) out.push(written(INSERT, b[c.p + t]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
