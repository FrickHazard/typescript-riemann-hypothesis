// Declaration ranges of results files (tools/checkall.mjs, tools/status.mjs).
// A result key is MODULE (all its declarations) or MODULE#A-B (declarations [A, B)).
// A module is verified when its OK ranges cover all of its declarations.

/** { mod, a, b } of a result key, given the module's declaration count. */
export function parseKey(key, count) {
  const i = key.lastIndexOf("#");
  if (i >= 0 && /^\d+-\d+$/.test(key.slice(i + 1))) { const [a, b] = key.slice(i + 1).split("-").map(Number); return { mod: key.slice(0, i), a, b }; }
  return { mod: key, a: 0, b: count(key) };
}

/**
 * The edition of a module: its manifest entry's NDJSON hash (12 hex digits), which results
 * rows record (9th column), and whether rows without one are void (`strict`: the module
 * was regenerated with split theorems, tools/SplitExport.lean, so its declarations moved).
 */
export const editionOf = (m) => (x) => m[x] ? { ed: (m[x].ndjson ?? "").slice(0, 12), strict: !!m[x].split } : null;

/**
 * Read a results file: per module, OK intervals and failed (non-OK, not later OK) intervals.
 * With `edition` (editionOf(manifest modules)), rows of another edition of their module are
 * skipped: a range names declaration positions, which a regenerated module can reassign.
 */
export function readResults(text, count, edition) {
  const okR = new Map(), failR = new Map(), last = new Map();
  for (const l of text.split("\n")) {
    const [k, st, t, , err, peak, heap, cp, ed] = l.split("\t"); if (!k) continue;
    if (edition && !k.startsWith("@")) { const want = edition(parseKey(k, count).mod); if (want && (ed ? ed !== want.ed : want.strict)) continue; }
    last.set(k, { st, t: Number(t), err, peak: peak ? Number(peak) : undefined, heap: heap ? Number(heap) : undefined, cp: cp === "cp", ed });
  }
  for (const [k, r] of last) {
    if (k.startsWith("@")) continue;
    const { mod, a, b } = parseKey(k, count);
    const tgt = r.st === "OK" ? okR : failR;
    (tgt.get(mod) ?? tgt.set(mod, []).get(mod)).push({ a, b, st: r.st, err: r.err, t: r.t, peak: r.peak, heap: r.heap, cp: r.cp });
  }
  return { okR, failR, last };
}

/** Sorted disjoint union of intervals. */
export function union(iv) {
  const s = [...iv].sort((x, y) => x.a - y.a), out = [];
  for (const x of s) { const t = out[out.length - 1]; if (t && x.a <= t.b) t.b = Math.max(t.b, x.b); else out.push({ a: x.a, b: x.b }); }
  return out;
}

/** [0, n) minus the given intervals. */
export function gaps(n, iv) {
  const out = []; let p = 0;
  for (const x of union(iv)) { if (x.a > p) out.push({ a: p, b: Math.min(x.a, n) }); p = Math.max(p, x.b); }
  if (p < n) out.push({ a: p, b: n });
  return out;
}

export const covered = (n, iv) => union(iv).reduce((s, x) => s + Math.min(x.b, n) - Math.max(x.a, 0), 0);
