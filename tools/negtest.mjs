#!/usr/bin/env node
// Soundness probe on real proof data. For a module, pairs of its theorems (A, B), A != B:
// check Thm<A.name, A.lparams, A.type, B.value> (A's statement with B's proof); every one
// must be rejected. --self pairs each theorem with its own proof instead (a control: all
// must be accepted, showing the probe can see acceptance).
//   node tools/negtest.mjs MODULE [MAX_PAIRS] [--self]
import { readFileSync, writeFileSync } from "node:fs";
import { execFileSync, spawnSync } from "node:child_process";
import { dirname, relative } from "node:path";
const argv = process.argv.slice(2);
const self = argv.includes("--self");
const [mod, maxPairs = "12"] = argv.filter((a) => a !== "--self");
const man = JSON.parse(readFileSync("proof/manifest.json", "utf8")).modules[mod];
const p = mod.split(".").join("/");
execFileSync("node", ["tools/modcheck.mjs", "proof", mod, "--no-run"]);
const base = readFileSync(`proof/check/${p}.check.ts`, "utf8").split("\n").filter((l) => !l.startsWith("export type C"));
const src = readFileSync(`proof/ts/${p}.ts`, "utf8");
const thms = man.decls.filter((n) => new RegExp(`^${JSON.stringify(n).replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}: \\$`, "m").test(src));
const isThm = (n) => { const id = src.match(new RegExp(`^${JSON.stringify(n).replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}: (\\$[0-9a-z]+);`, "m"))[1]; return new RegExp(`^type \\${id} = Th<`, "m").test(src); };
const ts = thms.filter(isThm);
const pairs = [];
for (const a of ts) for (const b of ts) if ((self ? a === b : a !== b) && pairs.length < Number(maxPairs)) pairs.push([a, b]);
const lines = [...base, `import type { Thm as Th } from "${base[1].match(/from "(.*)"/)[1]}";`];
pairs.forEach(([a, b], k) => {
  const A = `Own[${JSON.stringify(a)}]`, B = `Own[${JSON.stringify(b)}]`;
  // A fresh name with its own environment entry, after every declaration of the module
  // (CheckDeclAt checks a declaration only as the environment's entry at its position).
  lines.push(`type D${k} = Th<"negtest.probe${k}", ${A}["lparams"], ${A}["type"], ${B}["value"]>;`);
  lines.push(`type N${k} = CheckDeclAt<Env & { "negtest.probe${k}": Idx<D${k}, ${man.decls.length}> }, D${k}, ${man.decls.length}>;`);
  lines.push(`export const n${k}: N${k} extends true ? "ACCEPTED" : "rejected" = "rejected";`);
});
const f = `proof/check/${p}.neg.check.ts`;
writeFileSync(f, lines.join("\n") + "\n");
writeFileSync(f.replace(/\.neg\.check\.ts$/, ".neg.tsconfig.json").replace(/\/([^/]+)$/, "/tsconfig.$1"),
  JSON.stringify({ compilerOptions: { strict: true, noEmit: true, skipLibCheck: true, noLib: true, types: [], moduleResolution: "bundler", module: "esnext", target: "esnext" },
    files: [relative(dirname(f), "src/lib.d.ts"), "./" + f.split("/").pop()] }));
const cfg = f.replace(/[^/]+$/, "") + "tsconfig." + f.split("/").pop().replace(/\.neg\.check\.ts$/, ".neg.tsconfig.json");
const r = spawnSync("tools/tsc.sh", ["-p", f.replace(/[^/]+$/, "") + "tsconfig." + p.split("/").pop() + ".neg.tsconfig.json"], { encoding: "utf8", env: { ...process.env, TSC_HEAP_MB: "6000" } });
const out = r.stdout + r.stderr;
const accepted = (out.match(/"rejected"' is not assignable to type '"ACCEPTED"'/g) ?? []).length;
console.log(`${mod}: ${pairs.length} ${self ? "matching" : "mismatched"} (statement, proof) pairs; accepted ${accepted}, other errors ${(out.match(/error TS/g) ?? []).length - accepted}`);
// tsc exits 0 with no errors only if every probe was rejected (or, with --self, if none was
// accepted and none failed); a crash (out of memory) prints no TS errors at all, which would
// otherwise read as "all rejected".
if (r.signal || (r.status !== 0 && !/error TS/.test(out)) || (self && accepted === 0))
  console.log(`  tsc ${r.signal ? "killed by " + r.signal : "exit " + r.status}: probe inconclusive${self && accepted === 0 ? " (the control accepted nothing)" : ""}\n  ${out.trim().split("\n").slice(-3).join("\n  ")}`);
