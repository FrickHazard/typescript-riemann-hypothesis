// Well-formedness of input (src/wf.d.ts) and exact verdicts (Verdict): inputs that are not
// built from the kernel's constructors are rejected before any checking.

import type { Sort, Const, Pi, App, Lam, B, BVar, Local, NatLit } from "../src/expr";
import type { LZero, LParam, LNum } from "../src/level";
import type { Axiom, Thm, Defn } from "../src/decl";
import type { CheckEnv, Verdict } from "../src/check";
import type { WF, WFDecl } from "../src/wf";
import type { Expect, Equal, Fails } from "./util";

type Prop = Sort<LZero>;
type P = Axiom<"P", [], Prop>;
type Q = Axiom<"Q", [], Prop>;
type Bad<R> = Fails<R, "ill-formed declaration">;

// A node lying about its loose-bvar range: (fun x : P => x) applied, but the app claims r: []
// although its argument is a loose bvar under no binder... and an app claiming h: false.
type LyingApp = { e: "app"; f: Const<"P">; a: BVar<[0]>; r: []; h: false };
type LyingH = { e: "app"; f: Const<"P">; a: Local<0, Const<"P">>; r: []; h: false };

export type WFTests = [
  // control: ordinary declarations are well formed
  Expect<Equal<WFDecl<Thm<"t", [], Pi<Const<"P">, Const<"P">>, Lam<Const<"P">, B<0>>>>, true>>,
  Expect<Equal<CheckEnv<[P, Thm<"t", [], Pi<Const<"P">, Const<"P">>, Lam<Const<"P">, B<0>>>]>, true>>,
  // a free local of type P is a proof of P: must not be accepted as input
  Expect<Bad<CheckEnv<[P, Thm<"t", [], Const<"P">, Local<0, Const<"P">>>]>>>,
  // a local hiding under a node that claims to contain none
  Expect<Bad<CheckEnv<[P, Thm<"t", [], Const<"P">, LyingH>]>>>,
  // lying loose-bvar range
  Expect<Equal<WF<LyingApp>, false>>,
  Expect<Equal<WF<App<Const<"P">, B<0>>>, true>>, // honest node (loose bvars are rejected later, by inference)
  // an extra field
  Expect<Equal<WF<{ e: "const"; n: "P"; ls: []; r: []; h: false; extra: 1 }>, false>>,
  // never, any, unions
  Expect<Bad<CheckEnv<[Axiom<"a", [], never>]>>>,
  Expect<Bad<CheckEnv<[Axiom<"a", [], any>]>>>,
  Expect<Bad<CheckEnv<[Axiom<"a", [], Prop | Sort<LNum<1>>>]>>>,
  Expect<Bad<CheckEnv<[P, Q, Thm<"t", [], Const<"P">, Const<"P"> | Const<"Q">>]>>>,
  Expect<Equal<WF<Const<"P" | "Q">>, false>>,
  Expect<Equal<WF<Const<string>>, false>>,
  Expect<Equal<WF<Const<`P${string}`>>, false>>,
  // unions of nodes are caught where their members differ, however deep
  Expect<Equal<WF<App<Const<"P">, Const<"P">> | App<Const<"P">, Const<"Q">>>, false>>,
  Expect<Equal<WF<Lam<Prop, App<Const<"P">, B<0>>> | Lam<Prop, App<Const<"P">, Const<"P">>>>, false>>,
  Expect<Equal<WF<Lam<Prop, B<0>> | Lam<Prop, B<1>>>, false>>,
  Expect<Equal<WF<B<0> | B<1>>, false>>,
  Expect<Equal<WF<Const<"P"> | Sort<LZero>>, false>>,
  Expect<Equal<WF<App<Const<"P">, Const<"P">> | Lam<Prop, B<0>>>, false>>,
  Expect<Equal<WF<Sort<LZero> | Sort<LNum<1>>>, false>>,
  // intersections of different nodes
  Expect<Equal<WF<App<Const<"P">, Const<"P">> & App<Const<"P">, Const<"Q">>>, false>>,
  Expect<Equal<WF<App<Const<"P">, Const<"P">> & { f: any }>, false>>,
  // any, never or a non-term below an honest-looking node
  Expect<Equal<WF<App<Const<"P">, any>>, false>>,
  Expect<Equal<WF<App<never, Const<"P">>>, false>>,
  Expect<Equal<WF<App<Const<"P">, "P">>, false>>,
  Expect<Equal<WF<Lam<Prop, unknown>>, false>>,
  // optional or index-signature fields
  Expect<Equal<WF<{ e: "app"; f?: Const<"P">; a: Const<"P">; r: []; h: false }>, false>>,
  Expect<Equal<WF<App<Const<"P">, Const<"P">> & { [k: string]: unknown }>, false>>,
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: any; h: false }>, false>>,
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: []; h: boolean }>, false>>,
  // the local range m (it picks fresh local ids): exactly the constructor's
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: []; h: false }>, false>>,
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: []; h: false; m: [0] }>, false>>,
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: []; h: false; m: any }>, false>>,
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: []; h: false; m: 0[] }>, false>>,
  Expect<Equal<WF<{ e: "const"; n: "P"; ls: []; r: []; h: false; m: [] | [0] }>, false>>,
  Expect<Equal<WF<{ e: "app"; f: Const<"P">; a: Const<"P">; r: []; h: false; m: [] }>, true>>,
  Expect<Equal<WF<App<App<Const<"P">, Const<"P">>, Lam<Prop, B<0>>>>, true>>,
  // a universe parameter named "" (the empty name)
  Expect<Bad<CheckEnv<[Axiom<"a", [""], Sort<LParam<"">>>]>>>,
  // Nat literals: canonical decimal only
  Expect<Equal<WF<NatLit<"12">>, true>>,
  Expect<Equal<WF<NatLit<"012">>, false>>,
  Expect<Equal<WF<NatLit<"1x">>, false>>,
  Expect<Equal<WF<NatLit<string>>, false>>,
  // de Bruijn index that is not a fixed tuple
  Expect<Equal<WF<BVar<0[]>>, false>>,
  // declaration metadata: non-literal hint, unknown field, non-literal name
  Expect<Bad<CheckEnv<[P, Defn<"d", [], Prop, Const<"P">, number>]>>>,
  Expect<Bad<CheckEnv<[P & { value: Const<"P"> }]>>>,
  Expect<Bad<CheckEnv<[Axiom<string, [], Prop>]>>>,
];

export type VerdictTests = [
  Expect<Equal<Verdict<true>, true>>,
  Expect<Equal<Verdict<never> extends true ? 1 : 0, 0>>,
  Expect<Equal<Verdict<boolean> extends true ? 1 : 0, 0>>,
  Expect<Equal<Verdict<any> extends true ? 1 : 0, 0>>,
  Expect<Equal<Verdict<false> extends true ? 1 : 0, 0>>,
];
