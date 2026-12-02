#!/usr/bin/env node
// The check plan (proof/plan.tsv, committed): how the proof's declarations are split into
// tsc units. tools/projects.mjs turns it into `tsc -b` projects (proof/build/).
//
//   node tools/plan.mjs PROOF_DIR [RESULTS.tsv...] [--dag-max N] [--dag-alone A] [--chunk C]
//
// One row per unit: module, declarations [a, b), the module's edition (its NDJSON hash, as
// in results files), and what a run measured for it: peak memory (MB), seconds, and `cp`
// (checked with Lean's cheaper conversion strategy, modcheck --cheap-proj). Measured fields
// are empty for an estimated unit.
//
// Every declaration of every module is in exactly one unit (tools/projects.mjs also has tsc
// check this). For each module, from its first declaration on:
//  - measured: the OK ranges of the given results files (default: every proof/results*.tsv)
//    and the measured rows of the existing plan, of this edition of the module. At each
//    position the range reaching furthest is taken (a part of a verified range: never more
//    work than all of it), preferring ranges that fitted a 12 GB heap;
//  - estimated, where nothing was measured: size-aware packing by term DAG size (as checkall
//    --dag-*): at most --chunk declarations (20) and --dag-max nodes (60000) per unit, a
//    declaration of --dag-alone nodes (20000) or more alone.
// The export (tools/modts.mjs) writes estimated rows for new or changed modules; rerun this
// with results to make the plan the measured one.

import { readFileSync, readdirSync, existsSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { writeAtomic } from "./atomic.mjs";
import { readResults, editionOf } from "./ranges.mjs";

const PEAK_MAX = 11500; // what a 12 GB heap (one job on a 16 GB PC) holds

/** Term DAG size of each declaration of a generated module (shared aliases counted once). */
export function dagSizes(src, decls) {
  const def = new Map();
  for (const l of src.split("\n")) { const d = l.match(/^type (\$\w+) = (.*);$/); if (d) def.set(d[1], d[2]); }
  const alias = new Map([...src.matchAll(/^("(?:[^"\\]|\\.)*"): (\$\w+);$/gm)].map((d) => [JSON.parse(d[1]), d[2]]));
  return decls.map((n) => {
    const seen = new Set(), st = [alias.get(n)]; let s = 0;
    while (st.length) { const y = st.pop(); if (!y || seen.has(y)) continue; seen.add(y); const b = def.get(y); if (!b) continue; s += (b.match(/</g) || []).length; for (const r of b.match(/\$\w+/g) || []) st.push(r); }
    return s;
  });
}

/** Estimated units [a, b) covering declarations [from, to) by DAG size. */
// Split pieces (`THM._split_<i>`, tools/split.sh) come from theorems too heavy for one unit:
// a unit of them holds at most pieceChunk and nothing else (as checkall --piece-chunk).
export const isPiece = (name) => /\._split_(\d+|alt)$/.test(name ?? "");

export function packBySize(sizes, from, to, { chunk = 20, dagMax = 60000, dagAlone = 20000, pieceChunk = 8, decls = [] } = {}) {
  const out = [];
  for (let a = from; a < to;) {
    let b = a + 1, s = sizes[a];
    const piece = isPiece(decls[a]), max = piece ? Math.min(chunk, pieceChunk) : chunk;
    if (s < dagAlone) while (b < to && b - a < max && sizes[b] < dagAlone && s + sizes[b] <= dagMax && isPiece(decls[b]) === piece) s += sizes[b++];
    out.push({ a, b });
    a = b;
  }
  return out;
}

export const PLAN_HEADER = "# module\ta\tb\tedition\tpeakMB\tsecs\tcp\n";

/** Read a plan file: module -> rows { a, b, ed, peak, secs, cp } (sorted by a). */
export function readPlan(file) {
  const plan = new Map();
  if (!existsSync(file)) return plan;
  for (const l of readFileSync(file, "utf8").split("\n")) {
    if (!l || l.startsWith("#")) continue;
    const [mod, a, b, ed, peak, secs, cp] = l.split("\t");
    (plan.get(mod) ?? plan.set(mod, []).get(mod)).push({ a: Number(a), b: Number(b), ed, peak: peak ? Number(peak) : undefined, secs: secs ? Number(secs) : undefined, cp: cp === "cp" });
  }
  for (const rows of plan.values()) rows.sort((x, y) => x.a - y.a);
  return plan;
}

export function writePlan(file, plan) {
  const lines = [];
  for (const mod of [...plan.keys()].sort()) for (const r of plan.get(mod))
    lines.push([mod, r.a, r.b, r.ed, r.peak ?? "", r.secs === undefined ? "" : r.secs.toFixed(1), r.cp ? "cp" : ""].join("\t"));
  writeAtomic(file, PLAN_HEADER + lines.join("\n") + "\n");
}

/**
 * The plan rows of one module of n declarations: measured candidates first (ranges with
 * { a, b, peak, secs, cp }), estimated packing where none applies.
 */
export function planModule(n, ed, measured, sizes, opts, decls = []) {
  const fits = (r) => r.peak === undefined || r.peak <= PEAK_MAX;
  const rows = [];
  for (let i = 0; i < n;) {
    let best = null;
    for (const r of measured) if (r.a <= i && i < r.b && r.b <= n) {
      const better = !best || (fits(r) && !fits(best)) || (fits(r) === fits(best) && (r.b > best.b || (r.b === best.b && (r.peak ?? 0) < (best.peak ?? 0))));
      if (better) best = r;
    }
    if (best) {
      const part = (best.b - i) / (best.b - best.a);
      rows.push({ a: i, b: best.b, ed, peak: best.peak, secs: best.secs === undefined ? undefined : best.secs * part, cp: best.cp });
      i = best.b; continue;
    }
    // up to the next position some measured range covers
    let j = n;
    for (const r of measured) if (r.a > i && r.a < j) j = r.a;
    for (const u of packBySize(sizes(), i, j, { ...opts, decls })) rows.push({ ...u, ed });
    i = j;
  }
  return rows;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  const opt = (f, d) => { const i = args.indexOf(f); return i >= 0 ? Number(args.splice(i, 2)[1]) : d; };
  const opts = { pieceChunk: opt("--piece-chunk", 8), chunk: opt("--chunk", 20), dagMax: opt("--dag-max", 60000), dagAlone: opt("--dag-alone", 20000) };
  const [proofArg, ...resultFiles] = args;
  const PROOF = resolve(proofArg);
  const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
  const edition = editionOf(m), count = (x) => m[x]?.decls.length ?? 0;
  const files = resultFiles.length ? resultFiles : readdirSync(PROOF).filter((f) => /^results.*\.tsv$/.test(f)).map((f) => join(PROOF, f));
  const meas = new Map();
  const add = (mod, r) => (meas.get(mod) ?? meas.set(mod, []).get(mod)).push(r);
  for (const f of files) {
    const { okR } = readResults(readFileSync(f, "utf8"), count, edition);
    for (const [mod, iv] of okR) if (m[mod]) for (const r of iv) add(mod, { a: r.a, b: r.b, peak: r.peak, secs: r.t, cp: r.cp });
  }
  const planFile = join(PROOF, "plan.tsv"), old = readPlan(planFile), plan = new Map();
  let nMeasured = 0, nEst = 0, units = 0;
  for (const mod of Object.keys(m).sort()) {
    const ed = edition(mod).ed, n = count(mod);
    for (const r of old.get(mod) ?? []) if (r.ed === ed && r.secs !== undefined) add(mod, r);
    let sz = null;
    const sizes = () => sz ??= dagSizes(readFileSync(join(PROOF, m[mod].ts), "utf8"), m[mod].decls);
    const rows = planModule(n, ed, meas.get(mod) ?? [], sizes, opts, m[mod].decls);
    plan.set(mod, rows); units += rows.length;
    for (const r of rows) (r.secs !== undefined ? (nMeasured += r.b - r.a) : (nEst += r.b - r.a));
  }
  writePlan(planFile, plan);
  console.log(`${planFile}: ${units} units, ${nMeasured} declarations in measured units, ${nEst} estimated (${files.length} results files)`);
}
