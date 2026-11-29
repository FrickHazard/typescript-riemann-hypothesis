#!/usr/bin/env node
// Writes node_modules/typescript/lib/_tsc.prof.js: a copy of the (limit-patched) tsc that
// times every conditional-type instantiation that misses tsc's cache, attributed to the type
// alias it belongs to (Whnf, Defeq, InferK, Mm, ...). Self time excludes nested aliases.
// For measuring only; verdicts come from the plain tsc. Usage:
//   node tools/proftsc.mjs
//   TS_PROF_OUT=/tmp/p node --stack-size=262144 --max-old-space-size=5000 \
//     node_modules/typescript/lib/_tsc.prof.js -p proof/check/.../tsconfig.X.pruned.json
//   head -30 /tmp/p     # self seconds, share, cache misses, alias
// TS_PROF_LIVE=30 also rewrites $TS_PROF_OUT.live every 30 s (for runs that may crash).
import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";

const lib = dirname(createRequire(import.meta.url).resolve("typescript/lib/_tsc.js"));
let s = readFileSync(join(lib, "_tsc.js"), "utf8");
const header = `globalThis.__PROF = new Map(); globalThis.__PROF_STACK = [];
globalThis.__PROF_DUMP = (file) => { const rows = [...globalThis.__PROF].sort((a, b) => b[1][1] - a[1][1]).slice(0, 40);
  const tot = [...globalThis.__PROF.values()].reduce((a, x) => a + x[1], 0) || 1;
  require("fs").writeFileSync(file, rows.map(([n, [c, t]]) => \`\${(t/1000).toFixed(2).padStart(8)}s \${(100*t/tot).toFixed(1).padStart(5)}% \${String(c).padStart(10)}  \${n}\`).join("\\n") + "\\n"); };
process.on("exit", () => globalThis.__PROF_DUMP(process.env.TS_PROF_OUT || "/dev/stderr"));
// (checked from the instantiation hook: tsc checks synchronously, so a timer would never fire)
globalThis.__PROF_LIVE = process.env.TS_PROF_LIVE && process.env.TS_PROF_OUT ? 1000 * Number(process.env.TS_PROF_LIVE) : 0;
globalThis.__PROF_NEXT = globalThis.__PROF_LIVE; globalThis.__PROF_N = 0;
`;
const open = `      if (!result) {
        const newMapper = createTypeMapper(root.outerTypeParameters, typeArguments);`;
const close = `        root.instantiations.set(id, result);
      }
      return result;`;
const i = s.indexOf(open), j = s.indexOf(close, i);
if (i < 0 || j < 0 || s.indexOf(open, i + 1) >= 0) throw new Error("getConditionalTypeInstantiation not found as expected (other TypeScript version?)");
const wrapped = `      if (!result) {
        let __n = root.node; while (__n && __n.kind !== 266 /* TypeAliasDeclaration */) __n = __n.parent;
        const __f = { name: (__n && __n.name && __n.name.escapedText) || "?", t0: performance.now(), child: 0 };
        globalThis.__PROF_STACK.push(__f);
        try {
        const newMapper = createTypeMapper(root.outerTypeParameters, typeArguments);` +
  s.slice(i + open.length, j) +
  `        root.instantiations.set(id, result);
        } finally {
          globalThis.__PROF_STACK.pop();
          const __d = performance.now() - __f.t0, __e = globalThis.__PROF.get(__f.name) || [0, 0];
          __e[0]++; __e[1] += __d - __f.child; globalThis.__PROF.set(__f.name, __e);
          const __p = globalThis.__PROF_STACK[globalThis.__PROF_STACK.length - 1];
          if (__p) __p.child += __d;
          if (globalThis.__PROF_LIVE && (++globalThis.__PROF_N & 0xfff) === 0 && performance.now() > globalThis.__PROF_NEXT) {
            globalThis.__PROF_NEXT = performance.now() + globalThis.__PROF_LIVE; globalThis.__PROF_DUMP(process.env.TS_PROF_OUT + ".live"); }
        }
      }
      return result;`;
s = header + s.slice(0, i) + wrapped + s.slice(j + close.length);
writeFileSync(join(lib, "_tsc.prof.js"), s);
console.log("wrote " + join(lib, "_tsc.prof.js"));
