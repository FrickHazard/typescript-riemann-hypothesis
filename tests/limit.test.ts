// CheckDeclAt: one environment holds a whole batch; the index limit must hide the
// declaration being checked and everything after it.
import type { Sort, Const, Pi, B } from "../src/expr";
import type { LZero } from "../src/level";
import type { Axiom, Thm, Defn } from "../src/decl";
import type { CheckDeclAt, Idx } from "../src/check";
import type { Expect, Equal } from "./util";

type Prop = Sort<LZero>;
type P = Axiom<"P", [], Prop>;
// t : P := t   (circular: must not be accepted)
type T = Thm<"t", [], Const<"P">, Const<"t">>;
// u : P := later   (forward reference to a later declaration)
type U = Thm<"u", [], Const<"P">, Const<"later">>;
type Later = Axiom<"later", [], Const<"P">>;
type V = Thm<"v", [], Const<"P">, Const<"later">>;
type Env = { P: Idx<P, 0>; t: Idx<T, 1>; u: Idx<U, 2>; later: Idx<Later, 3>; v: Idx<V, 4> };

type IsErr<R, M extends string> = R extends { err: M } ? true : false;
// Definitions may refer to earlier entries fine.
type Id = Defn<"id2", [], Pi<Prop, Prop>, Const<"P">>;

export type Tests = [
  Expect<Equal<CheckDeclAt<Env, P, 0>, true>>,
  Expect<IsErr<CheckDeclAt<Env, T, 1>, "unknown constant">>,      // self-reference
  Expect<IsErr<CheckDeclAt<Env, U, 2>, "unknown constant">>,      // forward reference
  Expect<Equal<CheckDeclAt<Env, Later, 3>, true>>,
  Expect<Equal<CheckDeclAt<Env, V, 4>, true>>,                    // later is earlier than v
  // Checked at a later position than its own entry: t would see itself.
  Expect<IsErr<CheckDeclAt<Env, T, 2>, "declaration is not the environment's entry at its position">>,
  // Not in the environment at all.
  Expect<IsErr<CheckDeclAt<Env, Thm<"w", [], Const<"P">, Const<"later">>, 5>, "declaration is not the environment's entry at its position">>,
  // Also imported under the same name (an intersection entry): a redeclaration.
  Expect<IsErr<CheckDeclAt<Env & { later: Axiom<"later", [], Prop> }, Later, 3>, "declaration is not the environment's entry at its position">>,
];

// The batch's shared state (Shareable, SFor) only for declarations whose terms name earlier
// own entries and declared universe parameters, in a module defining no kernel name; any
// other declaration is checked with its own state (limit, universe parameters), so the
// verdicts above are those of the limit.
import type { Shareable } from "../src/check";
import type { Proj } from "../src/expr";
import type { LParam } from "../src/level";
type Q = Thm<"q", [], Const<"P">, Proj<"later", 0, Const<"later">>>;        // projection naming a later structure
type Uv = Axiom<"uv", [], Sort<LParam<"u">>>;                             // undeclared universe parameter
type Uok = Axiom<"uok", ["u"], Sort<LParam<"u">>>;
type AnyErr<R> = R extends { err: string } ? true : false;
type EnvNat = Env & { Nat: Idx<Axiom<"Nat", [], Sort<LZero>>, 9> };      // the module defines a kernel name
export type SharedTests = [
  Expect<Equal<Shareable<Env, P, 0>, true>>,
  Expect<Equal<Shareable<Env, V, 4>, true>>,                            // later (3) is earlier than v (4)
  Expect<Equal<Shareable<Env, T, 1>, false>>,                           // self-reference
  Expect<Equal<Shareable<Env, U, 2>, false>>,                           // forward reference
  Expect<Equal<Shareable<Env, Q, 2>, false>>,
  Expect<Equal<Shareable<Env, Uv, 5>, false>>,
  Expect<Equal<Shareable<Env, Uok, 5>, true>>,
  Expect<Equal<Shareable<EnvNat, V, 4>, false>>,
  Expect<AnyErr<CheckDeclAt<{ P: Idx<P, 0>; q: Idx<Q, 1>; later: Idx<Later, 2> }, Q, 1>>>,      // rejected by the limit
  Expect<IsErr<CheckDeclAt<Env & { uv: Idx<Uv, 5> }, Uv, 5>, "undeclared universe parameter">>,
  Expect<Equal<CheckDeclAt<Env & { uok: Idx<Uok, 5> }, Uok, 5>, true>>,
];
