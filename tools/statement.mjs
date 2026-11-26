#!/usr/bin/env node
// Print a declaration of the generated proof (tools/modts.mjs) as readable Lean-like text,
// straight from the TypeScript types the kernel checks, for human review of statements.
//
//   node tools/statement.mjs PROOF_DIR NAME [--defs]
//
// --defs also prints the definitions the statement mentions, transitively, up to the
// declarations of Lean core / Mathlib (where review stops trusting names).
// Binders get the names x0, x1, ...; `{inst}` marks instance arguments (`_inst`-like
// constants and `inst*` names are printed as-is, so nothing is hidden).

import { readFileSync } from "node:fs";
import { join } from "node:path";

const args = process.argv.slice(2);
const defs = args.includes("--defs");
const [proofArg, root] = args.filter((a) => !a.startsWith("--"));
const manifest = JSON.parse(readFileSync(join(proofArg, "manifest.json"), "utf8")).modules;
const owner = new Map();
for (const [m, v] of Object.entries(manifest)) for (const d of v.decls) owner.set(d, m);

const files = new Map();
function load(mod) {
  if (files.has(mod)) return files.get(mod);
  const def = new Map(), decls = new Map();
  for (const l of readFileSync(join(proofArg, "ts", mod.split(".").join("/") + ".ts"), "utf8").split("\n")) {
    let r = /^type (\S+) = (.*);$/.exec(l); if (r) { def.set(r[1], r[2]); continue; }
    r = /^("(?:[^"\\]|\\.)*"): (\S+);$/.exec(l); if (r) decls.set(JSON.parse(r[1]), r[2]);
  }
  const f = { def, decls }; files.set(mod, f); return f;
}

// Parse the type-level term syntax into a tree: Name<arg, ...>, [..] lists, "strings", numbers.
function parse(src, def) {
  let i = 0;
  const ws = () => { while (src[i] === " ") i++; };
  function term() {
    ws();
    if (src[i] === '"') { const j = src.indexOf('"', i + 1); while (src[j - 1] === "\\") throw new Error("escaped string"); const s = JSON.parse(src.slice(i, j + 1)); i = j + 1; return s; }
    if (src[i] === "{") { i++; const o = {}; ws(); while (src[i] !== "}") { const k = /^[A-Za-z]+/.exec(src.slice(i))[0]; i += k.length; ws(); i++; o[k] = term(); ws(); if (src[i] === ";") i++; ws(); } i++; return o; }
    if (src[i] === "[") { i++; const xs = []; ws(); while (src[i] !== "]") { xs.push(term()); ws(); if (src[i] === ",") i++; ws(); } i++; return xs; }
    const m = /^[$_A-Za-z0-9]+/.exec(src.slice(i)); i += m[0].length;
    const id = m[0];
    if (src[i] === "<") { i++; const as = []; ws(); while (src[i] !== ">") { as.push(term()); ws(); if (src[i] === ",") i++; ws(); } i++; return { k: id, as }; }
    if (/^[0-9]+$/.test(id)) return Number(id);
    if (def.has(id)) return parse(def.get(id), def);
    return { k: id, as: [] };
  }
  return term();
}

function lvl(l) {
  if (l.k === "Z") return "0";
  if (l.k === "Q") return l.as[0];
  if (l.k === "U") { let n = 1, x = l.as[0]; while (x.k === "U") { n++; x = x.as[0]; } return x.k === "Z" ? String(n) : `${lvl(x)}+${n}`; }
  if (l.k === "M") return `max ${lvl(l.as[0])} ${lvl(l.as[1])}`;
  if (l.k === "I") return `imax ${lvl(l.as[0])} ${lvl(l.as[1])}`;
  return JSON.stringify(l);
}
const usesVar = (e, d) => e && typeof e === "object" && !Array.isArray(e) &&
  (e.k === "B" ? e.as[0] === d : e.k === "P" || e.k === "L" ? usesVar(e.as[0], d) || usesVar(e.as[1], d + 1) :
   e.k === "T" ? usesVar(e.as[0], d) || usesVar(e.as[1], d) || usesVar(e.as[2], d + 1) : e.as.some((a) => usesVar(a, d)));

const mentioned = new Set();
function show(e, ctx, prec = 0) {
  const par = (s, p) => (prec > p ? `(${s})` : s);
  switch (e.k) {
    case "B": return ctx[ctx.length - 1 - e.as[0]] ?? `#${e.as[0]}`;
    case "C": mentioned.add(e.as[0]); return e.as[1]?.length ? `${e.as[0]}.{${e.as[1].map(lvl).join(", ")}}` : e.as[0];
    case "S": return e.as[0].k === "Z" ? "Prop" : `Sort ${lvl(e.as[0])}`;
    case "N": return e.as[0];
    case "R": return JSON.stringify(e.as[0]);
    case "A": { const as = []; let f = e; while (f.k === "A") { as.unshift(f.as[1]); f = f.as[0]; }
      return par([show(f, ctx, 2), ...as.map((a) => show(a, ctx, 2))].join(" "), 1); }
    case "P": case "L": {
      const x = `x${ctx.length}`;
      if (e.k === "P" && !usesVar(e.as[1], 0)) return par(`${show(e.as[0], ctx, 1)} → ${show(e.as[1], [...ctx, x], 0)}`, 0);
      return par(`${e.k === "P" ? "∀" : "fun"} (${x} : ${show(e.as[0], ctx, 0)})${e.k === "P" ? "," : " ↦"} ${show(e.as[1], [...ctx, x], 0)}`, 0);
    }
    case "T": { const x = `x${ctx.length}`; return par(`let ${x} : ${show(e.as[0], ctx)} := ${show(e.as[1], ctx)}; ${show(e.as[2], [...ctx, x])}`, 0); }
    case "J": return `${show(e.as[2], ctx, 2)}.${e.as[1] + 1}`;
    default: return `${e.k}<${e.as.map((a) => JSON.stringify(a)).join(", ")}>`;
  }
}

const KIND = { Ax: "axiom", Df: "def", Th: "theorem", Op: "opaque", Qu: "quot", In: "inductive", Ct: "ctor", Rc: "recursor" };
function print(name) {
  const mod = owner.get(name);
  if (!mod) { console.log(`-- ${name}: not in the proof`); return; }
  const { def, decls } = load(mod);
  const d = parse(def.get(decls.get(name)), def);
  const [n, ps, ty, val] = d.as;
  const u = ps.length ? `.{${ps.join(", ")}}` : "";
  console.log(`-- ${mod}\n${KIND[d.k] ?? d.k} ${n}${u} : ${show(ty, [])}`);
  if (d.k === "Df" && defs) console.log(`  := ${show(val, [])}`);
  if (d.k === "In") console.log(`  constructors: ${val.ctors.join(", ")}`);
  console.log();
}

print(root);
if (defs) {
  const done = new Set([root]);
  for (let changed = true; changed;) {
    changed = false;
    for (const n of [...mentioned]) if (!done.has(n)) {
      done.add(n); changed = true;
      const m = owner.get(n) ?? "";
      if (m.startsWith("Init.") || m.startsWith("Mathlib.") || m.startsWith("Std.") || m.startsWith("Lean.")) continue;
      print(n);
    }
  }
}
