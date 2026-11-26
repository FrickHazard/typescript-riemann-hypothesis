#!/usr/bin/env node
// Progress of the full-proof check: verified modules and declarations from results.tsv.
//   node tools/status.mjs [PROOF_DIR] [RESULTS_FILE]   (default: newest results.*.tsv)
import { readFileSync, existsSync, readdirSync, statSync } from "node:fs";
import { join, resolve } from "node:path";
import { readResults, covered, gaps } from "./ranges.mjs";
const PROOF = resolve(process.argv[2] ?? "proof");
const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
const newest = readdirSync(PROOF).filter((f) => /^results\..*\.tsv$/.test(f)).sort((a, b) => statSync(join(PROOF, b)).mtimeMs - statSync(join(PROOF, a)).mtimeMs)[0];
const RES = process.argv[3] ? resolve(process.argv[3]) : join(PROOF, newest ?? "results.tsv");
console.log(`results: ${RES}`);
const count = (x) => m[x]?.decls.length ?? 0;
const text = existsSync(RES) ? readFileSync(RES, "utf8") : "";
let secs = 0;
for (const l of text.split("\n")) { const t = l.split("\t")[2]; if (t) secs += Number(t); }
const { okR, failR } = readResults(text, count);
let mods = 0, decls = 0, part = 0;
for (const [x, info] of Object.entries(m)) {
  const n = info.decls.length, k = covered(n, okR.get(x) ?? []);
  if (k >= n && n > 0) { mods++; decls += n; } else part += k;
}
const total = Object.values(m).reduce((a, x) => a + x.decls.length, 0);
console.log(`verified modules: ${mods}/${Object.keys(m).length}; declarations: ${decls + part}/${total} (${(100 * (decls + part) / total).toFixed(1)}%), ${part} of them in partly checked modules`);
console.log(`check time so far: ${(secs / 3600).toFixed(1)} core-hours`);
// Open failures: failed ranges not covered by OK ones. Single declarations are the kernel worklist.
const open = [];
for (const [x, fs] of failR) for (const f of fs) { const n = count(x); if (covered(n, [...(okR.get(x) ?? []), ...[]]) < n && gaps(n, okR.get(x) ?? []).some((g) => g.a < f.b && f.a < g.b)) open.push({ x, ...f }); }
const singles = open.filter((f) => f.b - f.a === 1);
console.log(`open failures: ${open.length} ranges, ${singles.length} of them single declarations (kernel worklist):`);
for (const f of singles.slice(0, 15)) console.log(`  ${f.x}#${f.a} ${m[f.x].decls[f.a]}: ${f.st} ${f.t}s ${(f.err ?? "").slice(0, 120)}`);
for (const f of open.filter((f) => f.b - f.a > 1).slice(0, 10)) console.log(`  ${f.x}#${f.a}-${f.b}: ${f.st} ${f.t}s ${(f.err ?? "").slice(0, 120)}`);
