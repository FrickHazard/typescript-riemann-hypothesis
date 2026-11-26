#!/usr/bin/env node
// Progress of the full-proof check: verified modules and declarations from results.tsv.
//   node tools/status.mjs [PROOF_DIR] [RESULTS_FILE]   (default: newest results.*.tsv)
import { readFileSync, existsSync, readdirSync, statSync } from "node:fs";
import { join, resolve } from "node:path";
const PROOF = resolve(process.argv[2] ?? "proof");
const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
const newest = readdirSync(PROOF).filter((f) => /^results\..*\.tsv$/.test(f)).sort((a, b) => statSync(join(PROOF, b)).mtimeMs - statSync(join(PROOF, a)).mtimeMs)[0];
const RES = process.argv[3] ? resolve(process.argv[3]) : join(PROOF, newest ?? "results.tsv");
console.log(`results: ${RES}`);
const ok = new Set(), bad = new Map();
let secs = 0;
if (existsSync(RES))
  for (const l of readFileSync(RES, "utf8").split("\n")) {
    const [k, st, t, , err] = l.split("\t"); if (!k) continue;
    secs += Number(t);
    if (st === "OK") { ok.add(k); bad.delete(k); } else if (!ok.has(k)) bad.set(k, `${st} ${err ?? ""}`.trim());
  }
let mods = 0, decls = 0, part = 0;
for (const [x, info] of Object.entries(m)) {
  const n = info.decls.length;
  if (ok.has(x)) { mods++; decls += n; continue; }
  let all = n > 0, k = 0;
  for (const key of ok) if (key.startsWith(x + "#")) { const [a, b] = key.slice(x.length + 1).split("-").map(Number); k += b - a; }
  if (k === n && n > 0) { mods++; decls += n; } else { part += k; all = false; }
}
const total = Object.values(m).reduce((a, x) => a + x.decls.length, 0);
console.log(`verified modules: ${mods}/${Object.keys(m).length}; declarations: ${decls + part}/${total} (${(100 * (decls + part) / total).toFixed(1)}%), ${part} of them in partly checked modules`);
console.log(`check time so far: ${(secs / 3600).toFixed(1)} core-hours; not OK (latest): ${bad.size}`);
for (const [k, v] of [...bad].slice(0, 10)) console.log(`  ${k}: ${v.slice(0, 160)}`);
