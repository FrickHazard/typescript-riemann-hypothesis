#!/usr/bin/env node
// Check every module of proof/ with tsc (via tools/modcheck.mjs), in parallel, resumably.
//
//   node tools/checkall.mjs PROOF_DIR [--jobs N] [--timeout SECONDS] [--heap MB] [--chunk K] [--results FILE]
//
// Results go to PROOF_DIR/results.<kernel commit>.tsv by default: verdicts belong to one
// kernel version, so run from a clean checkout (a worktree) of that commit.
//
// Modules with more than K declarations (default 120) are checked in chunks of K
// (modcheck --range), each its own tsc run: bounded memory, and big modules spread over
// cores. Result keys are MODULE or MODULE#A-B; a module is verified when its whole-module
// entry, or every one of its chunks, is OK.
//
// Modules run cheapest first (by the size of the interfaces their check must load). Each
// result is appended to PROOF_DIR/results.tsv:  module, status, seconds, declarations,
// first error. A module already recorded as OK is skipped, so rerunning continues; failed,
// timed-out or crashed modules are retried.

import { readFileSync, appendFileSync, existsSync } from "node:fs";
import { join, resolve } from "node:path";
import { spawn } from "node:child_process";

const args = process.argv.slice(2);
const opt = (f, d) => { const i = args.indexOf(f); return i >= 0 ? args[i + 1] : d; };
const PROOF = resolve(args[0]);
const JOBS = Number(opt("--jobs", 5)), TIMEOUT = Number(opt("--timeout", 7200)), HEAP = opt("--heap", "8000");
const CHUNK = Number(opt("--chunk", 120));
// --prune: pruned environments (modcheck --prune; needs PROOF_DIR/apirefs.tsv, tools/apirefs.mjs).
const PRUNE = args.includes("--prune") ? ["--prune"] : [];
const REPO = resolve(new URL("..", import.meta.url).pathname);
const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
import { execFileSync } from "node:child_process";
const commit = execFileSync("git", ["-C", REPO, "rev-parse", "--short=12", "HEAD"], { encoding: "utf8" }).trim();
const dirty = execFileSync("git", ["-C", REPO, "status", "--porcelain", "--", "src"], { encoding: "utf8" }).trim();
if (dirty) { console.error(`kernel (src/) has uncommitted changes; refusing to record verdicts:\n${dirty}`); process.exit(2); }
const results = resolve(opt("--results", join(PROOF, `results.${commit}.tsv`)));
console.error(`kernel ${commit}; results -> ${results}`);
const ok = new Set();
if (existsSync(results)) for (const l of readFileSync(results, "utf8").split("\n")) { const [mod, st] = l.split("\t"); if (st === "OK") ok.add(mod); }

// Cost: bytes of the interfaces in the transitive closure plus the module itself.
const memo = new Map();
const clo = (x) => { if (memo.has(x)) return memo.get(x); const s = new Set(); for (const u of m[x].uses) { s.add(u); for (const v of clo(u)) s.add(v); } memo.set(x, s); return s; };
const cost = (x) => { let b = m[x].bytes; for (const u of clo(x)) b += m[u].apiBytes ?? m[u].bytes; return b; };
const units = [];
// Units of their own: the kernel itself, fully type-checked (proof checks load its
// declaration files without re-checking them, skipLibCheck), and the global name table
// (tools/names.mjs), which must be free of duplicates.
if (!ok.has("@kernel")) units.push({ key: "@kernel", tsconfig: join(REPO, "kernel.tsconfig.json"), decls: 0, cost: -2 });
if (!ok.has("@names")) units.push({ key: "@names", tsconfig: join(PROOF, "names.tsconfig.json"), decls: 0, cost: -1 });
for (const x of Object.keys(m)) {
  if (ok.has(x)) continue;
  const n = m[x].decls.length;
  if (n <= CHUNK) { units.push({ key: x, mod: x, args: [], decls: n, cost: cost(x) }); continue; }
  for (let a = 0; a < n; a += CHUNK) {
    const b = Math.min(n, a + CHUNK), key = `${x}#${a}-${b}`;
    if (!ok.has(key)) units.push({ key, mod: x, args: ["--range", `${a}:${b}`], decls: b - a, cost: cost(x) });
  }
}
units.sort((a, b) => a.cost - b.cost || (a.key < b.key ? -1 : 1));
const todo = units;
const modsLeft = new Set(units.filter((u) => u.mod).map((u) => u.mod)).size;
console.error(`${Object.keys(m).length} modules, ${Object.keys(m).length - modsLeft} verified, ${todo.length} units (chunks of <= ${CHUNK}) to check, ${JOBS} at a time`);

let next = 0, done = 0, okNow = 0, bad = 0;
const t0 = Date.now();
function run() {
  if (next >= todo.length) return Promise.resolve();
  const u = todo[next++], mod = u.key;
  return new Promise((res) => {
    const t = Date.now();
    const p = u.tsconfig ?
      spawn(join(REPO, "tools/tsc.sh"), ["-p", u.tsconfig], { env: { ...process.env, TSC_HEAP_MB: HEAP }, detached: true }) :
      spawn("node", [join(REPO, "tools/modcheck.mjs"), PROOF, u.mod, ...u.args, ...PRUNE], { env: { ...process.env, TSC_HEAP_MB: HEAP }, detached: true });
    let out = "";
    p.stdout.on("data", (d) => (out += d)); p.stderr.on("data", (d) => (out += d));
    // Kill the whole process group on timeout: modcheck and the tsc it started.
    const timer = setTimeout(() => { try { process.kill(-p.pid, "SIGKILL"); } catch {} }, TIMEOUT * 1000);
    p.on("close", (code, sig) => {
      clearTimeout(timer);
      const secs = ((Date.now() - t) / 1000).toFixed(1);
      const status = sig ? "TIMEOUT" : u.tsconfig ? (code === 0 ? "OK" : / error TS\d+/.test(out) ? "FAILED" : "CRASH") :
        out.includes("OK, all verified") ? "OK" : out.includes("FAILED") ? "FAILED" : "CRASH";
      const err = status === "OK" ? "" : (out.split("\n").find((l) => l.startsWith("    ")) ?? out.split("\n").filter(Boolean).pop() ?? "").trim().slice(0, 300);
      appendFileSync(results, `${mod}\t${status}\t${secs}\t${u.decls}\t${err}\n`);
      done++; if (status === "OK") okNow++; else bad++;
      if (done % 50 === 0 || status !== "OK")
        console.error(`[${((Date.now() - t0) / 60000).toFixed(1)} min] ${done}/${todo.length} checked (${okNow} OK, ${bad} not): ${mod} ${status} ${secs}s ${err.slice(0, 120)}`);
      res(run());
    });
  });
}
await Promise.all(Array.from({ length: JOBS }, run));
console.error(`done: ${okNow} OK, ${bad} not OK of ${todo.length} in ${((Date.now() - t0) / 60000).toFixed(1)} min`);
