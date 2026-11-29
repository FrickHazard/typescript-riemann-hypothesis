// Definitional equality, after nano-lean `checker/defeq.rs` (`def_eq_core`).

import type { Nat } from "./nat";
import type { Same, LitEq, Inst, Local, Lam, App, Proj, NatLit, BVar, G, NFor2 } from "./expr";
import type { LevelEq } from "./level";
import type { IsTrue } from "./wf";
import type { Head, Args, Drop, At, NAdd, Range } from "./util";
import type { NatCmp, NatPred } from "./natlit";
import type { St, DeclOf, WhnfCore, WhnfCoreN, Whnf, Unfold, ReduceNat, StructureLike } from "./whnf";
import type { Infer, IsProp, Err } from "./infer";

// Exactly true or false (IsTrue): a `never` from anywhere below counts as "not equal",
// never as equal (tsc would let `never extends true` hold).
export type Defeq<S extends St, N extends Nat, T, U> =
  IsTrue<Same<T, U>> extends true ? true : IsTrue<DefeqCore<S, NFor2<N, T, U>, T, U>>;

// Decisive answers for identical terms, binders, sorts and literals; null when undecided.
type Quick<S extends St, N extends Nat, T, U> =
  IsTrue<Same<T, U>> extends true ? true : QuickK<S, N, T, U, G<T, "e">, G<U, "e">>;
type QuickK<S extends St, N extends Nat, T, U, KT, KU> =
  KT extends "lam" | "pi" ? (IsTrue<LitEq<KT, KU>> extends true ? DefeqBinding<S, N, T, U> : null) :
  KT extends "sort" ? (KU extends "sort" ? LevelEq<G<T, "l">, G<U, "l">> : null) :
  KT extends "nat" | "str" ? (IsTrue<LitEq<KT, KU>> extends true ? LitEq<G<T, "v">, G<U, "v">> : null) :
  null;

type DefeqBinding<S extends St, N extends Nat, T, U> =
  IsTrue<Defeq<S, N, G<T, "t">, G<U, "t">>> extends true ?
    Local<N["length"], G<U, "t">> extends infer L ? Defeq<S, [...N, 0], Inst<G<T, "b">, L>, Inst<G<U, "b">, L>> : never
  : false;

/** Did whnf_core change either side? (WhnfCoreN reports "unchanged" as null.) */
type EitherChanged<TN, UN> = [TN] extends [null] ? ([UN] extends [null] ? false : true) : true;
type OrSelf<X, E> = [X] extends [null] ? E : X;

// The defeq loop binds its intermediate values through helper aliases' type parameters,
// not `extends infer`: every inference fix clears the instantiation caches of all active
// levels, and this loop runs on every conversion step. (A helper's arguments are evaluated
// eagerly, so each helper sits in the branch that needs its value.)
type DefeqCore<S extends St, N extends Nat, T, U> = DefeqCoreQ<S, N, T, U, Quick<S, N, T, U>>;
type DefeqCoreQ<S extends St, N extends Nat, T, U, Q> =
  [Q] extends [boolean] ? Q :
  DefeqCoreP<S, N, T, U, T extends { e: "sort" | "pi" | "nat" | "str" } ? null : ProofIrrel<S, N, T, U>>;
type DefeqCoreP<S extends St, N extends Nat, T, U, P> =
  [P] extends [boolean] ? P :
  DefeqAfterCore<S, N, WhnfCoreN<S, N, T, Cheap<S>>, WhnfCoreN<S, N, U, Cheap<S>>, T, U>;

type DefeqAfterCore<S extends St, N extends Nat, TN0, UN0, T, U> =
  DefeqAC<S, N, OrSelf<TN0, T>, OrSelf<UN0, U>, EitherChanged<TN0, UN0>>;
type DefeqAC<S extends St, N extends Nat, TN, UN, Changed> =
  Changed extends true ? DefeqQL<S, N, TN, UN, Quick<S, N, TN, UN>> : DefeqLazy<S, N, TN, UN>;
type DefeqQL<S extends St, N extends Nat, T, U, Q> = [Q] extends [boolean] ? Q : DefeqLazy<S, N, T, U>;

type DefeqLazy<S extends St, N extends Nat, T, U> = DefeqLazyR<S, N, LazyDelta<S, N, T, U>>;
type DefeqLazyR<S extends St, N extends Nat, R> =
  [R] extends [boolean] ? R : R extends [unknown, unknown] ? DefeqStuck<S, N, R[0], R[1]> : never;

// Both sides are delta-stuck.
// Same constant (levels equal), or the same projection of defeq structures.
type StuckEq<S extends St, N extends Nat, T, U, KT, KU> =
  KT extends "const" ? (KU extends "const" ? (IsTrue<LitEq<G<T, "n">, G<U, "n">>> extends true ? LevelsEq<G<T, "ls">, G<U, "ls">> : false) : false) :
  KT extends "proj" ? (KU extends "proj" ?
    (IsTrue<LitEq<G<T, "s">, G<U, "s">>> extends true ? IsTrue<LitEq<G<T, "i">, G<U, "i">>> extends true ? Defeq<S, N, G<T, "x">, G<U, "x">> : false : false) : false) :
  false;

type DefeqStuck<S extends St, N extends Nat, T, U> =
  IsTrue<StuckEq<S, N, T, U, G<T, "e">, G<U, "e">>> extends true ? true :
  WhnfCoreN<S, N, T> extends infer TN0 ? WhnfCoreN<S, N, U> extends infer UN0 ?
    EitherChanged<TN0, UN0> extends true ? DefeqCore<S, N, OrSelf<TN0, T>, OrSelf<UN0, U>> :
    IsTrue<DefeqApp<S, N, T, U>> extends true ? true :
    IsTrue<Eta<S, N, T, U>> extends true ? true :
    IsTrue<Eta<S, N, U, T>> extends true ? true :
    IsTrue<EtaStruct<S, N, T, U>> extends true ? true :
    IsTrue<EtaStruct<S, N, U, T>> extends true ? true :
    UnitLike<S, N, T, U>
  : never : never;

// ---------------------------------------------------------------------------
// Proof irrelevance

type ProofIrrel<S extends St, N extends Nat, T, U> =
  Infer<S, N, T, true> extends infer TT ?
    TT extends Err ? null :
    IsTrue<IsProp<S, N, TT>> extends true ?
      (Infer<S, N, U, true> extends infer UT ? (UT extends Err ? false : Defeq<S, N, TT, UT>) : never) :
    null
  : never;

// ---------------------------------------------------------------------------
// Lazy delta reduction: unfold the side with the greater definitional height first.

type LazyDelta<S extends St, N extends Nat, T, U> = LazyDeltaO<S, N, T, U, Offset<S, N, T, U>>;
type LazyDeltaO<S extends St, N extends Nat, T, U, O> =
  [O] extends [boolean] ? O : LazyDeltaT<S, N, T, U, ReduceNat<S, N, T>>;
type LazyDeltaT<S extends St, N extends Nat, T, U, TV> =
  [TV] extends [null] ? LazyDeltaU<S, N, T, U, ReduceNat<S, N, U>> : DefeqCore<S, N, TV, U>;
type LazyDeltaU<S extends St, N extends Nat, T, U, UV> =
  [UV] extends [null] ? LazyDeltaStep<S, N, T, U, DeltaHint<S, T>, DeltaHint<S, U>> : DefeqCore<S, N, T, UV>;

type LazyDeltaStep<S extends St, N extends Nat, T, U, HT, HU> =
  [HT] extends [null] ?
    ([HU] extends [null] ? [T, U] : Continue<S, N, T, UnfoldCore<S, N, U>>) :
  [HU] extends [null] ? Continue<S, N, UnfoldCore<S, N, T>, U> :
  UnfoldOrder<HT, HU> extends "lt" ? Continue<S, N, UnfoldCore<S, N, T>, U> :
  UnfoldOrder<HT, HU> extends "gt" ? Continue<S, N, T, UnfoldCore<S, N, U>> :
  // Same height: if both are applications of the same constant, try the arguments first.
  (G<T, "e"> extends "app" ? G<U, "e"> extends "app" ? HT extends number ?
    IsTrue<SameConstHead<T, U>> extends true ? ArgsEq<S, N, Args<T>, Args<U>> : false
  : false : false : false) extends true ? true :
  Continue<S, N, UnfoldCore<S, N, T>, UnfoldCore<S, N, U>>;

type Continue<S extends St, N extends Nat, T, U> = ContinueQ<S, N, T, U, Quick<S, N, T, U>>;
type ContinueQ<S extends St, N extends Nat, T, U, Q> = [Q] extends [boolean] ? Q : LazyDelta<S, N, T, U>;

type UnfoldCore<S extends St, N extends Nat, E> = WhnfCore<S, N, Unfold<S, E>, Cheap<S>>;
/** Lean's strategy (cheap projections in the first core step and in lazy delta steps) if S.cp. */
type Cheap<S extends St> = S["cp"] extends true ? true : false;

// (Flat: values bound by helper aliases, not nested `extends infer`; see whnf's OrSelf.)
type DeltaHint<S extends St, E> = DeltaHintH<S, Head<E>>;
type DeltaHintH<S extends St, HE> = G<HE, "e"> extends "const" ? DeltaHintD<G<HE, "ls">, DeclOf<S, G<HE, "n">>> : null;
type DeltaHintD<Ls, D> = [D] extends [null] ? null : DeltaHintP<Ls, D, G<D, "lparams">>;
type DeltaHintP<Ls, D, Ps> =
  Ls extends unknown[] ? Ps extends unknown[] ?
    (Ls["length"] extends Ps["length"] ?
      (G<D, "kind"> extends "defn" ? G<D, "hint"> : G<D, "kind"> extends "thm" ? "opaque" : null) : null)
  : null : null;

/** Which side to unfold: "lt" unfolds the left. Mirrors nano-lean `unfold_order`. */
type UnfoldOrder<HT, HU> =
  HT extends number ? (HU extends number ? HeightOrder<NatCmp<`${HU}`, `${HT}`>> : HU extends "opaque" ? "lt" : "gt") :
  [HT, HU] extends ["opaque", "opaque"] | ["abbrev", "abbrev"] ? "eq" :
  HT extends "opaque" ? "gt" : HU extends "abbrev" ? "gt" :
  "lt";

type HeightOrder<C> = C extends "lt" ? "lt" : C extends "gt" ? "gt" : "eq";

// Nat offsets: zero =?= zero, succ a =?= succ b (literals included).
type Offset<S extends St, N extends Nat, T, U> =
  IsTrue<IsNatZero<T>> extends true ? (IsTrue<IsNatZero<U>> extends true ? true : null) :
  OffsetA<S, N, U, NatPredOf<T>>;
type OffsetA<S extends St, N extends Nat, U, A> = [A] extends [null] ? null : OffsetB<S, N, A, NatPredOf<U>>;
type OffsetB<S extends St, N extends Nat, A, Bp> = [Bp] extends [null] ? null : DefeqCore<S, N, A, Bp>;

type IsNatZero<E> =
  G<E, "e"> extends "nat" ? (G<E, "v"> extends "0" ? true : false) :
  G<E, "e"> extends "const" ? (G<E, "n"> extends "Nat.zero" ? true : false) : false;

type NatPredOf<E> =
  G<E, "e"> extends "nat" ? (G<E, "v"> extends infer V extends string ? (V extends "0" ? null : NatLit<NatPred<V>>) : null) :
  G<E, "e"> extends "app" ? (G<G<E, "f">, "e"> extends "const" ? (G<G<E, "f">, "n"> extends "Nat.succ" ? G<E, "a"> : null) : null) :
  null;

// ---------------------------------------------------------------------------
// Applications, eta, structure eta, unit-like types

type SameConstHead<T, U> =
  Head<T> extends infer HT ? Head<U> extends infer HU ?
    (G<HT, "e"> extends "const" ? (G<HU, "e"> extends "const" ?
      (IsTrue<LitEq<G<HT, "n">, G<HU, "n">>> extends true ? LevelsEq<G<HT, "ls">, G<HU, "ls">> : false) : false) : false)
  : never : never;

// By index, not by `[infer A, ...infer AR]` (four inference fixes per argument, each
// clearing every active instantiation cache; and no tuple of the rest per step).
type ArgsEq<S extends St, N extends Nat, As, Bs> =
  As extends unknown[] ? Bs extends unknown[] ? (As["length"] extends Bs["length"] ? ArgsEqI<S, N, As, Bs, []> : false) : false : false;
type ArgsEqI<S extends St, N extends Nat, As extends unknown[], Bs extends unknown[], I extends Nat> =
  I["length"] extends As["length"] ? true :
  IsTrue<Defeq<S, N, As[I["length"]], Bs[I["length"]]>> extends true ? ArgsEqI<S, N, As, Bs, [...I, 0]> : false;

type DefeqApp<S extends St, N extends Nat, T, U> =
  G<T, "e"> extends "app" ? G<U, "e"> extends "app" ?
    Args<T>["length"] extends Args<U>["length"] ?
      IsTrue<Defeq<S, N, Head<T>, Head<U>>> extends true ? ArgsEq<S, N, Args<T>, Args<U>> : false
    : false
  : false : false;

// (λ x. b) =?= f  ~>  (λ x. b) =?= (λ x. f x)
type Eta<S extends St, N extends Nat, T, U> =
  T extends { e: "lam" } ? U extends { e: "lam" } ? false :
    Infer<S, N, U, true> extends infer UT ?
      UT extends Err ? false :
      Whnf<S, N, UT> extends { e: "pi"; t: infer Dom } ? Defeq<S, N, T, Lam<Dom, App<U, BVar<[]>>>> : false
    : never
  : false;

// t =?= mk a1 .. an  ~>  t.i =?= ai, for structures
type EtaStruct<S extends St, N extends Nat, T, U> =
  Head<U> extends { e: "const"; n: infer C } ?
    DeclOf<S, C> extends { kind: "ctor"; induct: infer Ind extends string; numParams: infer NP extends number; numFields: infer NF extends number } ?
      Args<U>["length"] extends NAdd<NP, NF> ?
        [StructureLike<S, Ind>] extends [null] ? false :
        Infer<S, N, T, true> extends infer TT ? Infer<S, N, U, true> extends infer UT ?
          TT extends Err ? false : UT extends Err ? false :
          IsTrue<Defeq<S, N, TT, UT>> extends true ? FieldsEq<S, N, Ind, T, Drop<Args<U>, NP>, Range<NF>> : false
        : never : never
      : false
    : false
  : false;

type FieldsEq<S extends St, N extends Nat, Ind extends string, T, Fs extends unknown[], Is> =
  Is extends [infer I extends number, ...infer R] ?
    (IsTrue<Defeq<S, N, Proj<Ind, I, T>, At<Fs, I>>> extends true ? FieldsEq<S, N, Ind, T, Fs, R> : false)
  : true;

// Any two inhabitants of a structure with no fields are equal.
type UnitLike<S extends St, N extends Nat, T, U> =
  Infer<S, N, T, true> extends infer TT ?
    TT extends Err ? false :
    Whnf<S, N, TT> extends infer TW ?
      Head<TW> extends { e: "const"; n: infer Ind } ?
        StructureLike<S, Ind> extends { numFields: 0 } ?
          (Infer<S, N, U, true> extends infer UT ? (UT extends Err ? false : DefeqCore<S, N, TW, UT>) : never)
        : false
      : false
    : never
  : never;

type LevelsEq<L1, L2> =
  L1 extends [infer A, ...infer R1] ?
    L2 extends [infer Bx, ...infer R2] ? (IsTrue<LevelEq<A, Bx>> extends true ? LevelsEq<R1, R2> : false) : false
  : L2 extends [] ? true : false;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
