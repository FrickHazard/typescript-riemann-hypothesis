// Reserved primitive names. The kernel computes on Nat literals by name (Nat.add, ...,
// src/whnf.d.ts ReduceNat), turns literals into Nat.zero / Nat.succ, answers Nat.beq /
// Nat.ble with Bool.true / Bool.false, and types literals as Nat or String. So the
// declarations behind those names must be what those rules assume: their kind, their
// exact types, and for Nat and Bool their exact constructors (as nano-lean's
// `import/primitives.rs`). Beyond Lean and nano-lean, which trust the operations' bodies
// by name: add, sub, mul, pow, beq and ble must satisfy their defining equations
// definitionally, on free variables (Nat.add x (succ y) = succ (Nat.add x y), ...), so
// computing them on literals agrees with unfolding them. These equations determine the
// functions on all naturals (by induction). The bodies of div, mod and gcd (fuel and
// well-founded recursion, whose equations do not hold definitionally) are trusted by name.
// Names are global (proof/names.d.ts), so the entry checked here is the only one.

import type { Pi, Sort, Const, App, Local } from "./expr";
import type { Defeq } from "./defeq";
import type { St } from "./whnf";
import type { LSucc, LZero } from "./level";
import type { Same } from "./expr";
import type { Err } from "./infer";
import type { IsTrue } from "./wf";

type Type = Sort<LSucc<LZero>>;
type NatC = Const<"Nat">;
type BoolC = Const<"Bool">;
type Bin = Pi<NatC, Pi<NatC, NatC>>;
type Pred2 = Pi<NatC, Pi<NatC, BoolC>>;

/** name -> [kind, type, extra fields that must match exactly] */
type Table = {
  "Nat": ["induct", Type, { numParams: 0; numIndices: 0; ctors: ["Nat.zero", "Nat.succ"] }];
  "Nat.zero": ["ctor", NatC, { induct: "Nat"; cidx: 0; numParams: 0; numFields: 0 }];
  "Nat.succ": ["ctor", Pi<NatC, NatC>, { induct: "Nat"; cidx: 1; numParams: 0; numFields: 1 }];
  "Bool": ["induct", Type, { numParams: 0; numIndices: 0; ctors: ["Bool.false", "Bool.true"] }];
  "Bool.false": ["ctor", BoolC, { induct: "Bool"; cidx: 0; numParams: 0; numFields: 0 }];
  "Bool.true": ["ctor", BoolC, { induct: "Bool"; cidx: 1; numParams: 0; numFields: 0 }];
  "String": ["induct", Type, {}];
  "Nat.add": ["defn", Bin, {}]; "Nat.sub": ["defn", Bin, {}]; "Nat.mul": ["defn", Bin, {}];
  "Nat.div": ["defn", Bin, {}]; "Nat.mod": ["defn", Bin, {}]; "Nat.pow": ["defn", Bin, {}];
  "Nat.gcd": ["defn", Bin, {}];
  "Nat.beq": ["defn", Pred2, {}]; "Nat.ble": ["defn", Pred2, {}];
};

// Defining equations, with the operation's own body V for itself (a declaration cannot see
// its own name) and the earlier operations by name. x, y: free variables.
type X = Local<0, NatC>;
type Y = Local<1, NatC>;
type Z = Const<"Nat.zero">;
type Sc<A> = App<Const<"Nat.succ">, A>;
type Ap2<F, A, B> = App<App<F, A>, B>;
type C<N extends string> = Const<N>;
type Eqns<N, V> =
  N extends "Nat.add" ? [[Ap2<V, X, Z>, X], [Ap2<V, X, Sc<Y>>, Sc<Ap2<V, X, Y>>]] :
  N extends "Nat.mul" ? [[Ap2<V, X, Z>, Z], [Ap2<V, X, Sc<Y>>, Ap2<C<"Nat.add">, Ap2<V, X, Y>, X>]] :
  N extends "Nat.pow" ? [[Ap2<V, X, Z>, Sc<Z>], [Ap2<V, X, Sc<Y>>, Ap2<C<"Nat.mul">, Ap2<V, X, Y>, X>]] :
  N extends "Nat.sub" ? [[Ap2<V, X, Z>, X], [Ap2<V, X, Sc<Y>>, App<C<"Nat.pred">, Ap2<V, X, Y>>],
                         [App<C<"Nat.pred">, Z>, Z], [App<C<"Nat.pred">, Sc<X>>, X]] :
  N extends "Nat.beq" ? [[Ap2<V, Z, Z>, C<"Bool.true">], [Ap2<V, Z, Sc<Y>>, C<"Bool.false">],
                         [Ap2<V, Sc<X>, Z>, C<"Bool.false">], [Ap2<V, Sc<X>, Sc<Y>>, Ap2<V, X, Y>]] :
  N extends "Nat.ble" ? [[Ap2<V, Z, Y>, C<"Bool.true">], [Ap2<V, Sc<X>, Z>, C<"Bool.false">], [Ap2<V, Sc<X>, Sc<Y>>, Ap2<V, X, Y>]] :
  [];

type EqnsHold<S extends St, Es> =
  Es extends [[infer L, infer R], ...infer Rest] ?
    (IsTrue<Defeq<S, [0, 0], L, R>> extends true ? EqnsHold<S, Rest> : Err<"reserved primitive does not satisfy its defining equation", L>)
  : true;

type FieldsMatch<D, X> = { [K in keyof X]: K extends keyof D ? ([D[K]] extends [X[K]] ? ([X[K]] extends [D[K]] ? true : false) : false) : false }[keyof X];

/** true for non-primitive names; for a primitive, its kind, type and metadata exactly. */
export type CheckPrim<S extends St, D extends { name: string; kind: string; lparams: string[]; type: unknown }> =
  D["name"] extends keyof Table ?
    Table[D["name"]] extends [infer K, infer T, infer X] ?
      [D["kind"]] extends [K] ?
        D["lparams"] extends [] ?
          IsTrue<Same<D["type"], T>> extends true ?
            ([keyof X] extends [never] ? true : IsTrue<FieldsMatch<D, X>>) extends true ?
              (D extends { value: infer V } ? EqnsHold<S, Eqns<D["name"], V>> : true) :
            Err<"reserved primitive has unexpected metadata", D["name"]>
          : Err<"reserved primitive has an unexpected type", D["name"]>
        : Err<"reserved primitive has universe parameters", D["name"]>
      : Err<"reserved primitive has an unexpected kind", D["name"]>
    : never
  : true;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
