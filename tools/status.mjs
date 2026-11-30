#!/usr/bin/env node
// Progress of the full-proof check: verified modules and declarations from results.tsv.
//   node tools/status.mjs [PROOF_DIR] [RESULTS_FILE]   (default: newest results.*.tsv)
import { readFileSync, writeFileSync, existsSync, readdirSync, statSync } from "node:fs";
import { join, resolve } from "node:path";
import { readResults, covered, gaps, editionOf } from "./ranges.mjs";
const PROOF = resolve(process.argv[2] ?? "proof");
const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
const newest = readdirSync(PROOF).filter((f) => /^results\..*\.tsv$/.test(f)).sort((a, b) => statSync(join(PROOF, b)).mtimeMs - statSync(join(PROOF, a)).mtimeMs)[0];
const resArg = process.argv[3] && !process.argv[3].startsWith("--") ? process.argv[3] : null; // (not the --md flag)
const RES = resArg ? resolve(resArg) : join(PROOF, newest ?? "results.tsv");
console.log(`results: ${RES}`);
const count = (x) => m[x]?.decls.length ?? 0;
const text = existsSync(RES) ? readFileSync(RES, "utf8") : "";
let secs = 0;
for (const l of text.split("\n")) { const t = l.split("\t")[2]; if (t) secs += Number(t); }
const { okR, failR } = readResults(text, count, editionOf(m));
let mods = 0, decls = 0, part = 0;
for (const [x, info] of Object.entries(m)) {
  const n = info.decls.length, k = covered(n, okR.get(x) ?? []);
  if (k >= n && n > 0) { mods++; decls += n; } else part += k;
}
const total = Object.values(m).reduce((a, x) => a + x.decls.length, 0);
console.log(`verified modules: ${mods}/${Object.keys(m).length}; declarations: ${decls + part}/${total} (${(100 * (decls + part) / total).toFixed(1)}%), ${part} of them in partly checked modules`);
console.log(`check time so far: ${(secs / 3600).toFixed(1)} core-hours`);
// Exploration view: declarations some kernel version (this one or an earlier one) verified.
// It guides the work (tools/checkall.mjs checks what no kernel has checked before what an
// earlier one verified); it is not a verdict: that is one kernel's results over the proof.
const anyOk = new Map();
for (const f of readdirSync(PROOF).filter((f) => /^results\.k[0-9a-f]+\.tsv$/.test(f))) {
  const P = f === RES.split("/").pop() ? { okR } : readResults(readFileSync(join(PROOF, f), "utf8"), count, editionOf(m));
  for (const [x, iv] of P.okR) (anyOk.get(x) ?? anyOk.set(x, []).get(x)).push(...iv);
}
let anyDecls = 0;
for (const [x, iv] of anyOk) anyDecls += Math.min(count(x), covered(count(x), iv));
console.log(`checked by some kernel version: ${anyDecls}/${total} (${(100 * anyDecls / total).toFixed(1)}%)`);
// Open failures: failed ranges not covered by OK ones. Single declarations are the kernel worklist.
const open = [];
for (const [x, fs] of failR) for (const f of fs) { const n = count(x); if (covered(n, [...(okR.get(x) ?? []), ...[]]) < n && gaps(n, okR.get(x) ?? []).some((g) => g.a < f.b && f.a < g.b)) open.push({ x, ...f }); }
// Innermost only: a range whose bisection already produced a failing part is superseded.
for (let i = open.length - 1; i >= 0; i--) { const f = open[i]; if (open.some((g) => g !== f && g.x === f.x && f.a <= g.a && g.b <= f.b)) open.splice(i, 1); }
const singles = open.filter((f) => f.b - f.a === 1);
console.log(`open failures: ${open.length} ranges, ${singles.length} of them single declarations (kernel worklist):`);
for (const f of singles.slice(0, 15)) console.log(`  ${f.x}#${f.a} ${m[f.x].decls[f.a]}: ${f.st} ${f.t}s ${(f.err ?? "").slice(0, 120)}`);
for (const f of open.filter((f) => f.b - f.a > 1).slice(0, 10)) console.log(`  ${f.x}#${f.a}-${f.b}: ${f.st} ${f.t}s ${(f.err ?? "").slice(0, 120)}`);

// Memory: the goal is that every unit fits a 16 GB PC (one job with a 12 GB heap).
function memLine() {
  let max = 0, maxK = "", over6 = 0, n = 0;
  for (const l of text.split("\n")) {
    const c = l.split("\t"); if (c[1] !== "OK" || !c[5]) continue;
    const p = Number(c[5]); n++; if (p > max) { max = p; maxK = c[0]; } if (p > 6144) over6++;
  }
  return n ? `Memory (goal: every unit within a 16 GB PC, i.e. one job with a 12 GB heap): largest verified unit so far ${(max / 1024).toFixed(1)} GB peak (\`${maxK}\`); ${over6} of ${n} measured units above 6 GB.` : "Memory: no peak measurements yet.";
}

// --md FILE: write the progress statement (PROGRESS.md): overall and per part of the proof
// (Lean core, Mathlib and its dependencies, the Riemann Hypothesis development), with an
// estimate of the remaining check time from the time per declaration so far.
const mi = process.argv.indexOf("--md");
if (mi >= 0) {
  const group = (x) => /^(Init|Std|Lean)\./.test(x) || x === "Init" ? "Lean core (Init, Std, Lean)" :
    /^(Mathlib|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient)\b/.test(x) ? "Mathlib and dependencies" : "Riemann Hypothesis development";
  const g = new Map();
  for (const [x, info] of Object.entries(m)) {
    const n = info.decls.length, k = Math.min(n, covered(n, okR.get(x) ?? []));
    const e = g.get(group(x)) ?? g.set(group(x), { mods: 0, done: 0, decls: 0, okd: 0, secs: 0 }).get(group(x));
    e.mods++; e.decls += n; e.okd += k; if (k >= n) e.done++;
  }
  for (const l of text.split("\n")) {
    const [k, st, t] = l.split("\t"); if (!k || k.startsWith("@") || st !== "OK") continue;
    const mod = k.includes("#") ? k.slice(0, k.lastIndexOf("#")) : k; const e = g.get(group(mod)); if (e) e.secs += Number(t);
  }
  const commit = (RES.match(/results\.(k?[0-9a-f]+)\.tsv$/) ?? [])[1] ?? "?";
  const jobs = Number(process.env.JOBS ?? 4);
  let remCore = 0;
  const rows = [...g].map(([name, e]) => {
    const per = e.okd ? e.secs / e.okd : NaN, rem = (e.decls - e.okd) * per;
    if (Number.isFinite(rem)) remCore += rem;
    return `| ${name} | ${e.done}/${e.mods} | ${e.okd.toLocaleString("en")}/${e.decls.toLocaleString("en")} (${(100 * e.okd / e.decls).toFixed(1)}%) | ${Number.isFinite(per) ? per.toFixed(2) + " s" : "–"} |`;
  });
  const pct = (100 * (decls + part) / total).toFixed(1);
  const md = [
    "# Progress towards checking the whole proof with tsc",
    "",
    `Generated by \`node tools/status.mjs proof --md PROGRESS.md\` on ${new Date().toISOString().slice(0, 16).replace("T", " ")} UTC from the run on kernel \`${commit}\`.`,
    "Verdicts count only for that kernel commit; the final claim needs every declaration OK on one commit.",
    "",
    `**${pct}% of the proof's ${total.toLocaleString("en")} declarations verified** (${mods.toLocaleString("en")} of ${Object.keys(m).length.toLocaleString("en")} modules complete); ${(secs / 3600).toFixed(1)} core-hours of checking so far.`,
    "",
    `Checked by some kernel version so far (this one or an earlier one): ${(100 * anyDecls / total).toFixed(1)}% (${anyDecls.toLocaleString("en")} declarations). A new kernel checks first what failed with earlier ones, then what no kernel has checked, then what earlier ones verified; only this kernel's own results above count as verified.`,
    "",
    "| Part | Modules complete | Declarations verified | Time per declaration so far |",
    "|---|---|---|---|",
    ...rows,
    "",
    `Rough remaining check time at those rates: ${(remCore / 3600).toFixed(0)} core-hours (${(remCore / 3600 / jobs).toFixed(0)} h at ${jobs} jobs). It is an underestimate while the heaviest declarations (Riemann Hypothesis development) are mostly unchecked.`,
    "",
    memLine(),
    "",
    `Open failures: ${open.length} ranges, ${singles.length} single declarations that time out or run out of memory on their own (the kernel worklist). Heavy ranges are bisected automatically.`,
    ...singles.slice(0, 20).map((f) => `- \`${m[f.x].decls[f.a]}\` (${f.x}#${f.a}): ${f.st} after ${f.t}s`),
    ...open.filter((f) => f.b - f.a > 1).slice(0, 10).map((f) => `- ${f.x}#${f.a}-${f.b}: ${f.st} after ${f.t}s (being bisected)`),
    "",
  ].join("\n");
  writeFileSync(resolve(process.argv[mi + 1]), md);
  console.log(`wrote ${process.argv[mi + 1]}`);
}
