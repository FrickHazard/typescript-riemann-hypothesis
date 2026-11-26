#!/usr/bin/env node
// Constant references of every declaration as importers see it (the X.api.ts files:
// theorem statements only, definition bodies, inductive data), for pruning environments.
//
//   node tools/apirefs.mjs PROOF_DIR            -> PROOF_DIR/apirefs.tsv
//   node tools/apirefs.mjs PROOF_DIR --measure MODULE
//
// apirefs.tsv: name <TAB> module <TAB> bytes <TAB> referenced declaration names (JSON
// array; only strings that name a declaration of the proof). bytes is the size of the declaration's interface terms (its reachable nodes).
// --measure prints, for MODULE, the declarations reachable from its own (full) terms
// through interface references, against what importing whole module interfaces loads.

import { readFileSync, writeFileSync, existsSync } from "node:fs";
import { join, resolve } from "node:path";

const args = process.argv.slice(2);
const PROOF = resolve(args[0]);
const mi = args.indexOf("--measure");
const MEASURE = mi >= 0 ? args[mi + 1] : null;
const m = JSON.parse(readFileSync(join(PROOF, "manifest.json"), "utf8")).modules;
const file = (mod, api) => join(PROOF, "ts", mod.split(".").join("/") + (api ? ".api.ts" : ".ts"));

const ALIAS = /^type (\$[0-9a-z]+|_[0-9a-z]+) = (.*);$/;
const DECL = /^("(?:[^"\\]|\\.)*"): (\$[0-9a-z]+);$/;
const IDS = /"(?:[^"\\]|\\.)*"|(\$[0-9a-z]+|_[0-9a-z]+)/g;
// Every string literal (or string-table alias) in a declaration's terms: constant nodes,
// but also names the kernel looks up from data (inductive ctor lists, recursor rules,
// ctor -> inductive). Filtered to declared names where the index is used.
const STR = /("(?:[^"\\]|\\.)*")|\b(_[0-9a-z]+)\b/g;

/** For one generated file: decl name -> { refs: Set(names), bytes } */
function parse(text) {
  const def = new Map(), decls = [];
  for (const line of text.split("\n")) {
    let r = ALIAS.exec(line);
    if (r) { def.set(r[1], r[2]); continue; }
    r = DECL.exec(line);
    if (r) decls.push([JSON.parse(r[1]), r[2]]);
  }
  const lit = (x) => (x.startsWith('"') ? JSON.parse(x) : JSON.parse(def.get(x)));
  const memo = new Map();
  const reach = (id) => { // nodes reachable from id (ids only), memoized as sets would be huge: walk per decl
    const seen = new Set([id]), stack = [id];
    while (stack.length) {
      const x = stack.pop(), t = def.get(x);
      if (t === undefined) continue;
      for (const mm of t.matchAll(IDS)) if (mm[1] && mm[1][0] === "$" && !seen.has(mm[1])) { seen.add(mm[1]); stack.push(mm[1]); }
    }
    return seen;
  };
  const out = new Map();
  for (const [name, id] of decls) {
    const nodes = reach(id), refs = new Set();
    let bytes = 0;
    for (const x of nodes) {
      const t = def.get(x) ?? "";
      bytes += t.length;
      for (const c of t.matchAll(STR)) { const v = c[1] ?? c[2]; if (c[2] && !def.has(c[2])) continue; const n = lit(v); if (typeof n === "string" && n) refs.add(n); }
    }
    refs.delete(name);
    out.set(name, { refs, bytes });
  }
  return out;
}

const declared = new Set(Object.values(m).flatMap((x) => x.decls));

if (!MEASURE) {
  const lines = [];
  let k = 0;
  for (const mod of Object.keys(m).sort()) {
    for (const [name, { refs, bytes }] of parse(readFileSync(file(mod, true), "utf8")))
      lines.push(`${JSON.stringify(name)}\t${mod}\t${bytes}\t${JSON.stringify([...refs].filter((r) => declared.has(r)).sort())}`);
    if (++k % 1000 === 0) console.error(`${k} modules`);
  }
  writeFileSync(join(PROOF, "apirefs.tsv"), lines.join("\n") + "\n");
  console.error(`${lines.length} declarations -> ${join(PROOF, "apirefs.tsv")}`);
} else {
  const idx = new Map();
  for (const l of readFileSync(join(PROOF, "apirefs.tsv"), "utf8").split("\n")) {
    if (!l) continue;
    const [n, mod, b, r] = l.split("\t");
    idx.set(JSON.parse(n), { mod, bytes: Number(b), refs: JSON.parse(r) });
  }
  const own = parse(readFileSync(file(MEASURE, false), "utf8"));
  const seen = new Set(), stack = [];
  for (const { refs } of own.values()) for (const r of refs) if (!own.has(r) && !seen.has(r)) { seen.add(r); stack.push(r); }
  while (stack.length) {
    const x = stack.pop(), e = idx.get(x);
    if (!e) continue;
    for (const r of e.refs) if (!seen.has(r) && !own.has(r)) { seen.add(r); stack.push(r); }
  }
  let bytes = 0; const mods = new Set();
  for (const x of seen) { const e = idx.get(x); if (e) { bytes += e.bytes; mods.add(e.mod); } }
  const clo = new Set(), st = [...m[MEASURE].uses];
  while (st.length) { const x = st.pop(); if (clo.has(x)) continue; clo.add(x); st.push(...m[x].uses); }
  let full = 0, fulld = 0; for (const x of clo) { full += m[x].apiBytes; fulld += m[x].decls.length; }
  console.log(`${MEASURE}: whole-module interfaces: ${clo.size} modules, ${fulld} decls, ${(full / 1e6).toFixed(1)} MB`);
  console.log(`  reachable through references: ${seen.size} decls in ${mods.size} modules, ~${(bytes / 1e6).toFixed(1)} MB of terms (upper bound: shared nodes counted per decl)`);
}
