#!/usr/bin/env node
// node tools/splitorder.mjs PROOF_DIR (run by tools/split.sh): in every split module, each declaration
// references only own declarations at earlier positions (else the kernel, which lets a
// declaration see only earlier ones, fails it with "unknown constant").
// Every declaration of a module references only own declarations at earlier positions.
import { readFileSync } from "node:fs";
const P = process.argv[2], man = JSON.parse(readFileSync(P + "/manifest.json", "utf8")).modules;
let bad = 0, mods = 0;
for (const [x, info] of Object.entries(man)) {
  if (!info.split) continue; mods++;
  const src = readFileSync(P + "/" + info.ts, "utf8"), def = new Map(), lit = new Map();
  for (const l of src.split("\n")) { const d = l.match(/^type ([\w$]+) = (.*);$/); if (d) { def.set(d[1], d[2]); if (d[1].startsWith("_")) lit.set(d[1], JSON.parse(d[2])); } }
  const pos = new Map(info.decls.map((d, i) => [d, i]));
  const memo = new Map();
  const consts = (id) => { if (memo.has(id)) return memo.get(id); const out = new Set(); memo.set(id, out); const b = def.get(id) ?? "";
    for (const m of b.matchAll(/C<("(?:[^"\\]|\\.)*"|_[\w]+)/g)) out.add(m[1].startsWith('"') ? JSON.parse(m[1]) : lit.get(m[1]));
    for (const m of b.replace(/"(?:[^"\\]|\\.)*"/g, "").matchAll(/\$[\w]+/g)) for (const c of consts(m[0])) out.add(c);
    return out; };
  for (const [, n, a] of src.matchAll(/^"([^"]+)": ([\w$]+);$/gm)) {
    const i = pos.get(n);
    for (const c of consts(a)) { const j = pos.get(c); if (j !== undefined && j >= i && c !== n) { console.log(`${x}: ${n} (#${i}) uses ${c} (#${j})`); bad++; } }
  }
}
console.log(`${mods} split modules, ${bad} references to own declarations at or after their position`);
if (bad) process.exit(1);
