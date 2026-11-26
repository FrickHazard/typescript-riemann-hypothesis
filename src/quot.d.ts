// Quotient primitives, after nano-lean `checker/quot.rs` (Lean's `quot` module): the four
// builtin constants are accepted only with exactly their expected types, only once Eq is
// the expected inductive, and only after the primitives they mention. The reduction rules
// (src/whnf.d.ts, ReduceQuot) rely on exactly these shapes.
//
// The expected types are compared syntactically (Same), not up to defeq: stricter than
// Lean, and the exported types match the canonical form exactly.

import type { IsTrue } from "./wf";
import type { Pi, Sort, Const, App, B, Same } from "./expr";
import type { LParam, LZero } from "./level";
import type { Err } from "./infer";
import type { DeclOf, St } from "./whnf";

type Prop = Sort<LZero>;
type Rel = Pi<B<0>, Pi<B<1>, Prop>>; // r : α → α → Prop, directly under α
type Ap2<F, X, Y> = App<App<F, X>, Y>;
type Ap3<F, X, Y, Z> = App<App<App<F, X>, Y>, Z>;

/** Eq.{u} : {α : Sort u} → α → α → Prop, with the single ctor Eq.refl.{u} : ∀ {α} (a : α), Eq a a. */
type EqType<U extends string> = Pi<Sort<LParam<U>>, Pi<B<0>, Pi<B<1>, Prop>>>;
type ReflType<U extends string> = Pi<Sort<LParam<U>>, Pi<B<0>, Ap3<Const<"Eq", [LParam<U>]>, B<1>, B<0>, B<0>>>>;

type CheckEq<S extends St> =
  DeclOf<S, "Eq"> extends infer E ?
    E extends { kind: "induct"; lparams: [infer U extends string]; ctors: [infer K extends string]; type: infer T } ?
      (IsTrue<Same<T, EqType<U>>> extends true ?
        (DeclOf<S, K> extends infer C ?
          C extends { kind: "ctor"; induct: "Eq"; lparams: [infer V extends string]; type: infer CT } ?
            (IsTrue<Same<CT, ReflType<V>>> extends true ? true : Err<"Eq.refl has an unexpected type", CT>)
          : Err<"Eq has an unexpected shape", K>
        : never)
      : Err<"Eq has an unexpected type", T>)
    : Err<"quotient requires the Eq inductive (one universe parameter, one constructor)">
  : never;

type Expected<N, Ps> =
  N extends "Quot" ? (Ps extends [infer U extends string] ?
    Pi<Sort<LParam<U>>, Pi<Rel, Sort<LParam<U>>>> : null) :
  N extends "Quot.mk" ? (Ps extends [infer U extends string] ?
    Pi<Sort<LParam<U>>, Pi<Rel, Pi<B<1>, Ap2<Const<"Quot", [LParam<U>]>, B<2>, B<1>>>>> : null) :
  N extends "Quot.lift" ? (Ps extends [infer U extends string, infer V extends string] ?
    Pi<Sort<LParam<U>>, Pi<Rel, Pi<Sort<LParam<V>>,       // α r β
      Pi<Pi<B<2>, B<1>>,                                      // f : α → β
        Pi<Pi<B<3>, Pi<B<4>, Pi<Ap2<B<4>, B<1>, B<0>>,         // h : ∀ a b, r a b →
          Ap3<Const<"Eq", [LParam<V>]>, B<4>, App<B<3>, B<2>>, App<B<3>, B<1>>>>>>, //   f a = f b
          Pi<Ap2<Const<"Quot", [LParam<U>]>, B<4>, B<3>>, B<3>>>>>>> : null) : // Quot r → β
  N extends "Quot.ind" ? (Ps extends [infer U extends string] ?
    Pi<Sort<LParam<U>>, Pi<Rel,                                         // α r
      Pi<Pi<Ap2<Const<"Quot", [LParam<U>]>, B<1>, B<0>>, Prop>,             // β : Quot r → Prop
        Pi<Pi<B<2>, App<B<1>, Ap3<Const<"Quot.mk", [LParam<U>]>, B<3>, B<2>, B<0>>>>, // ∀ a, β (Quot.mk r a)
          Pi<Ap2<Const<"Quot", [LParam<U>]>, B<3>, B<2>>, App<B<2>, B<0>>>>>>> : null) : // ∀ q, β q
  null;

type Prereqs<N> = N extends "Quot" ? [] : N extends "Quot.mk" ? ["Quot"] : ["Quot", "Quot.mk"];

type HavePrereqs<S extends St, Ns> =
  Ns extends [infer P, ...infer Rest] ?
    (DeclOf<S, P> extends { kind: "quot" } ? HavePrereqs<S, Rest> : Err<"missing quotient primitive", P>)
  : true;

/** A `quot` declaration D: one of the four primitives, with its expected type. */
export type CheckQuot<S extends St, D extends { name: string; lparams: string[]; type: unknown }> =
  Expected<D["name"], D["lparams"]> extends infer W ?
    W extends null ? Err<"unexpected quotient declaration", D["name"]> :
    HavePrereqs<S, Prereqs<D["name"]>> extends infer P ? P extends Err ? P :
    CheckEq<S> extends infer E ? E extends Err ? E :
    IsTrue<Same<D["type"], W>> extends true ? true : Err<"quotient declaration has an unexpected type", D["name"]>
    : never : never
  : never;


// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
