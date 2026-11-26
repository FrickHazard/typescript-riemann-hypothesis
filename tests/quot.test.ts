// Quotient primitives (src/quot.d.ts): accepted only with their builtin types, after Eq.

import type { Sort, Const, Pi, B, App, Ap } from "../src/expr";
import type { LZero, LParam } from "../src/level";
import type { QuotDecl, Axiom } from "../src/decl";
import type { CheckEnv } from "../src/check";
import type { Expect, Equal, Fails } from "./util";
import type { EqDecls } from "./inductive.test";

type u = LParam<"u">;
type v = LParam<"v">;
type Prop = Sort<LZero>;
type Rel = Pi<B<0>, Pi<B<1>, Prop>>;
type QuotC<L> = Const<"Quot", [L]>;

// As exported from Lean 4 (Init.Prelude).
type QuotT = Pi<Sort<u>, Pi<Rel, Sort<u>>>;
type MkT = Pi<Sort<u>, Pi<Rel, Pi<B<1>, Ap<QuotC<u>, [B<2>, B<1>]>>>>;
type LiftT = Pi<Sort<u>, Pi<Rel, Pi<Sort<v>, Pi<Pi<B<2>, B<1>>,
  Pi<Pi<B<3>, Pi<B<4>, Pi<Ap<B<4>, [B<1>, B<0>]>, Ap<Const<"Eq", [v]>, [B<4>, App<B<3>, B<2>>, App<B<3>, B<1>>]>>>>,
    Pi<Ap<QuotC<u>, [B<4>, B<3>]>, B<3>>>>>>>;
type IndT = Pi<Sort<u>, Pi<Rel, Pi<Pi<Ap<QuotC<u>, [B<1>, B<0>]>, Prop>,
  Pi<Pi<B<2>, App<B<1>, Ap<Const<"Quot.mk", [u]>, [B<3>, B<2>, B<0>]>>>,
    Pi<Ap<QuotC<u>, [B<3>, B<2>]>, App<B<2>, B<0>>>>>>>;

type Q = QuotDecl<"Quot", ["u"], QuotT>;
type Mk = QuotDecl<"Quot.mk", ["u"], MkT>;
type Lift = QuotDecl<"Quot.lift", ["u", "v"], LiftT>;
type Ind = QuotDecl<"Quot.ind", ["u"], IndT>;

export type QuotTests = [
  Expect<Equal<CheckEnv<[...EqDecls, Q, Mk, Lift, Ind]>, true>>,
  // without Eq
  Expect<Fails<CheckEnv<[Q]>, "quotient requires the Eq inductive (one universe parameter, one constructor)">>,
  // Quot faked as an ordinary axiom of the same type: Quot.mk then lacks its primitive
  Expect<Fails<CheckEnv<[...EqDecls, Axiom<"Quot", ["u"], QuotT>, Mk]>, "missing quotient primitive">>,
  // not one of the four
  Expect<Fails<CheckEnv<[...EqDecls, Q, QuotDecl<"Quot.bogus", ["u"], QuotT>]>, "unexpected quotient declaration">>,
  // wrong universe parameter count
  Expect<Fails<CheckEnv<[...EqDecls, Q, Mk, QuotDecl<"Quot.lift", ["u", "v", "w"], LiftT>]>, "unexpected quotient declaration">>,
  // Quot.mk with a well-typed but wrong type (into any Sort u: an inhabitant of every type)
  Expect<Fails<CheckEnv<[...EqDecls, Q, QuotDecl<"Quot.mk", ["u"], Pi<Sort<u>, Pi<Rel, Pi<B<1>, B<2>>>>>]>,
    "quotient declaration has an unexpected type">>,
  // Quot.lift without the compatibility hypothesis (would make lift unsound)
  Expect<Fails<CheckEnv<[...EqDecls, Q, Mk, QuotDecl<"Quot.lift", ["u", "v"],
    Pi<Sort<u>, Pi<Rel, Pi<Sort<v>, Pi<Pi<B<2>, B<1>>, Pi<Ap<QuotC<u>, [B<3>, B<2>]>, B<2>>>>>>>]>,
    "quotient declaration has an unexpected type">>,
];
