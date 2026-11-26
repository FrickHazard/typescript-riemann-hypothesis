// Validation of inductive declarations, after nano-lean `checker/native_inductive.rs` and
// `native_inductive/recursor.rs` (Lean's `inductive.cpp`).
//
// An inductive type, its constructors and its recursor are exported as separate
// declarations; each is checked when it is declared:
//   induct: its type opens into numParams + numIndices binders ending in a sort.
//   ctor:   listed by its inductive at its index; its leading binders are the inductive's
//           parameters (definitionally); every field is strictly positive and, unless the
//           inductive is a proposition, lives in a universe at most the inductive's; it
//           returns the inductive applied to exactly the parameters and to indices that do
//           not mention it.
//   rec:    regenerated from the inductive and its constructors (elimination universe,
//           K, motive, minor premises with induction hypotheses, major premise) and
//           compared with the exported recursor: type, metadata and every reduction rule.
// Mutual and nested inductives are not supported yet: they are rejected (fail closed).
//
// Terms are built as nano-lean does: binders are opened as fresh locals (Local<id, type>,
// ids from the counter N), the term is built over the locals, and Bind/BindLam close it.

import type { Nat } from "./nat";
import type { Inst, Same, LvlsSame, Const, App, Pi, Lam, Let, Proj, Sort, Local, BVar } from "./expr";
import type { LZero, LParam, LevelLeq, IsZeroLevel } from "./level";
import type { Head, Args, Take, Drop, NAdd } from "./util";
// (InstLevelsOf is the identity: a constructor's universe parameters must be the
// inductive's own, checked in CheckCtor, so its type needs no level substitution.)
import type { St, DeclOf, Whnf } from "./whnf";
import type { Defeq } from "./defeq";
import type { Err, Infer } from "./infer";

// ---------------------------------------------------------------------------
// Locals, binding

type Fresh<N extends Nat, T> = Local<N["length"], T>;
type IdOf<X> = X extends { id: infer I extends number } ? I : never;
type TyOf<X> = X extends { t: infer T } ? T : never;

/** Index (unary) of Id in Rev (latest local first), or null. */
type Pos<Rev, Id, Acc extends Nat = []> =
  Rev extends [infer H, ...infer T] ? ([H] extends [Id] ? Acc : Pos<T, Id, [...Acc, 0]>) : null;

/** Replace the locals with ids Rev (latest first) by bvars: Rev[j] -> bvar D + j. */
type AbstractAll<E, Rev extends number[], D extends Nat = []> =
  Rev extends [] ? E :
  E extends { h: false } ? E :
  E extends { e: infer K } ? AbstractAllK<E, Rev, D, K> : E;

type AbstractAllK<E, Rev extends number[], D extends Nat, K> =
  K extends "local" ? (E extends { id: infer I } ? (Pos<Rev, I> extends infer P extends Nat ? BVar<[...D, ...P]> : E) : E) :
  K extends "app" ? (E extends { f: infer F; a: infer A } ? App<AbstractAll<F, Rev, D>, AbstractAll<A, Rev, D>> : E) :
  K extends "lam" ? (E extends { t: infer T; b: infer B } ? Lam<AbstractAll<T, Rev, D>, AbstractAll<B, Rev, [...D, 0]>> : E) :
  K extends "pi" ? (E extends { t: infer T; b: infer B } ? Pi<AbstractAll<T, Rev, D>, AbstractAll<B, Rev, [...D, 0]>> : E) :
  K extends "let" ? (E extends { t: infer T; v: infer V; b: infer B } ?
    Let<AbstractAll<T, Rev, D>, AbstractAll<V, Rev, D>, AbstractAll<B, Rev, [...D, 0]>> : E) :
  K extends "proj" ? (E extends { s: infer Sn extends string; i: infer I extends number; x: infer X } ? Proj<Sn, I, AbstractAll<X, Rev, D>> : E) :
  E;

type Ids<Xs> = { [K in keyof Xs]: IdOf<Xs[K]> };
type Rev<T, Acc extends unknown[] = []> = T extends [infer H, ...infer R] ? Rev<R, [H, ...Acc]> : Acc;

/** Pi (or Lam with L = true) over the locals Xs, outermost first, with body B; Pre are
 *  earlier locals (latest first) the binder types and body may mention. */
export type Bind<Xs, B, L extends boolean = false, Pre extends number[] = []> =
  Xs extends [infer X, ...infer R] ?
    (L extends true ? Lam<AbstractAll<TyOf<X>, Pre>, Bind<R, B, L, [IdOf<X>, ...Pre]>>
                    : Pi<AbstractAll<TyOf<X>, Pre>, Bind<R, B, L, [IdOf<X>, ...Pre]>>) :
  AbstractAll<B, Pre>;

type MkApps<F, As> = As extends [infer A, ...infer R] ? MkApps<App<F, A>, R> : F;

// ---------------------------------------------------------------------------
// Opening binders

/** Lean opens binders without the outParam / semiOutParam / optParam / autoParam gadgets. */
type BinderTy<T> =
  Head<T> extends { e: "const"; n: infer C } ?
    Args<T> extends infer As extends unknown[] ?
      (C extends "outParam" | "semiOutParam" ? (As extends [infer X] ? BinderTy<X> : T) :
       C extends "optParam" | "autoParam" ? (As extends [infer X, unknown] ? BinderTy<X> : T) :
       T)
    : T
  : T;

/** Open all leading Pis of T (whnf when not syntactically a Pi): { xs; rest; n }. */
type Telescope<S extends St, N extends Nat, T, Xs extends unknown[] = []> =
  T extends { e: "pi"; t: infer D; b: infer B } ?
    (Fresh<N, BinderTy<D>> extends infer X ? Telescope<S, [...N, 0], Inst<B, X>, [...Xs, X]> : never) :
  Whnf<S, N, T> extends infer W ?
    (W extends { e: "pi" } ? Telescope<S, N, W, Xs> : { xs: Xs; rest: W; n: N })
  : never;

/** Open exactly K (unary) Pis: { xs; rest; n } or an error. */
type OpenN<S extends St, N extends Nat, T, K extends Nat, Xs extends unknown[] = []> =
  K extends [0, ...infer K2 extends Nat] ?
    (T extends { e: "pi"; t: infer D; b: infer B } ?
      (Fresh<N, BinderTy<D>> extends infer X ? OpenN<S, [...N, 0], Inst<B, X>, K2, [...Xs, X]> : never) :
    Whnf<S, N, T> extends infer W ? (W extends { e: "pi" } ? OpenN<S, N, W, K, Xs> : Err<"missing inductive parameter", T>) : never) :
  { xs: Xs; rest: T; n: N };

/** Instantiate T's leading Pis with the parameter locals Ps, checking each binder type is
 *  definitionally the parameter's type. */
type ConsumeParams<S extends St, N extends Nat, T, Ps> =
  Ps extends [infer P, ...infer R] ?
    (T extends { e: "pi"; t: infer D; b: infer B } ?
      (Defeq<S, N, D, TyOf<P>> extends true ? ConsumeParams<S, N, Inst<B, P>, R> : Err<"inductive parameter type mismatch", D>) :
    Whnf<S, N, T> extends infer W ? (W extends { e: "pi" } ? ConsumeParams<S, N, W, Ps> : Err<"missing inductive parameter", T>) : never) :
  T;

type ToNatN<K extends number, Acc extends Nat = []> = Acc["length"] extends K ? Acc : ToNatN<K, [...Acc, 0]>;

// ---------------------------------------------------------------------------
// The inductive family (single inductive I with universe params Us and parameters Ps)

type Fam = { name: string; levels: unknown[]; params: unknown[]; numIndices: number };

/** Does the constant Name occur in E? */
type Occurs<E, Name> =
  E extends { e: infer K } ?
    K extends "const" ? (E extends { n: Name } ? true : false) :
    K extends "app" ? (E extends { f: infer F; a: infer A } ? (Occurs<F, Name> extends true ? true : Occurs<A, Name>) : false) :
    K extends "lam" | "pi" ? (E extends { t: infer T; b: infer B } ? (Occurs<T, Name> extends true ? true : Occurs<B, Name>) : false) :
    K extends "let" ? (E extends { t: infer T; v: infer V; b: infer B } ?
      (Occurs<T, Name> extends true ? true : Occurs<V, Name> extends true ? true : Occurs<B, Name>) : false) :
    K extends "proj" ? (E extends { x: infer X } ? Occurs<X, Name> : false) :
    K extends "local" ? (E extends { t: infer T } ? Occurs<T, Name> : false) :
    false
  : false;

type AnyOccurs<Es, Name> = Es extends [infer E, ...infer R] ? (Occurs<E, Name> extends true ? true : AnyOccurs<R, Name>) : false;

type SameList<As, Bs> =
  As extends [infer A, ...infer AR] ? (Bs extends [infer B, ...infer BR] ? (Same<A, B> extends true ? SameList<AR, BR> : false) : false) :
  Bs extends [] ? true : false;

/** E = I params indices (exactly the parameters, indices not mentioning I): the indices, or null. */
type FamApp<F extends Fam, E> =
  Head<E> extends { e: "const"; n: F["name"]; ls: infer Ls } ?
    LvlsSame<Ls, F["levels"]> extends true ?
      Args<E> extends infer As extends unknown[] ?
        As["length"] extends NAdd<F["params"]["length"], F["numIndices"]> ?
          SameList<Take<As, F["params"]["length"]>, F["params"]> extends true ?
            Drop<As, F["params"]["length"]> extends infer Is ? (AnyOccurs<Is, F["name"]> extends true ? null : Is) : never
          : null
        : null
      : never
    : null
  : null;

/** Strict positivity of a constructor field type. */
type Positive<S extends St, N extends Nat, F extends Fam, T> =
  Whnf<S, N, T> extends infer W ?
    Occurs<W, F["name"]> extends false ? true :
    W extends { e: "pi"; t: infer D; b: infer B } ?
      (Occurs<D, F["name"]> extends true ? Err<"negative inductive occurrence", F["name"]> :
        Positive<S, [...N, 0], F, Inst<B, Fresh<N, D>>>) :
    [FamApp<F, W>] extends [null] ? Err<"invalid recursive inductive occurrence", F["name"]> : true
  : never;

/** The universe level of a type (as infer-only). */
type LevelOf<S extends St, N extends Nat, T> =
  Infer<S, N, T, true> extends infer TT ? (Whnf<S, N, TT> extends { e: "sort"; l: infer L } ? L : Err<"expected a sort", T>) : never;

// ---------------------------------------------------------------------------
// The inductive's own check

type InductInfo<S extends St, D> =
  D extends { kind: "induct"; name: infer Nm extends string; lparams: infer Us extends string[]; type: infer T;
              numParams: infer NP extends number; numIndices: infer NI extends number } ?
    (D extends { all: infer All } ? (All extends [Nm] ? true : false) : true) extends true ?
      // Nested occurrences are also rejected by positivity (no auxiliary-type expansion yet).
      (D extends { numNested: infer NN } ? ([NN] extends [0] ? true : false) : true) extends true ?
        OpenN<S, [], T, ToNatN<NP>> extends infer O ?
          O extends Err ? O :
          O extends { xs: infer Ps extends unknown[]; rest: infer Rest; n: infer N1 extends Nat } ?
            Telescope<S, N1, Rest> extends { xs: infer Is extends unknown[]; rest: infer R; n: infer N2 extends Nat } ?
              Is["length"] extends NI ?
                R extends { e: "sort"; l: infer L } ?
                  { fam: { name: Nm; levels: { [K in keyof Us]: LParam<Us[K]> }; params: Ps; numIndices: NI };
                    level: L; indices: Is; n: N2; us: Us }
                : Err<"inductive type does not end in a sort", Nm>
              : Err<"incorrect inductive index count", Nm>
            : never
          : never
        : never
      : Err<"nested inductive types are not supported yet", Nm>
    : Err<"mutual inductive types are not supported yet", Nm>
  : Err<"not an inductive type", D>;

export type CheckInduct<S extends St, D> =
  InductInfo<S, D> extends infer R ? (R extends Err ? R : true) : never;

// ---------------------------------------------------------------------------
// Constructors

/** A constructor's shape: its fields (locals) and the indices it returns at. */
type Shape<S extends St, N extends Nat, F extends Fam, Lvl, C> =
  C extends { kind: "ctor"; name: infer Nm extends string; type: infer CT; numFields: infer NF extends number } ?
    ConsumeParams<S, N, InstLevelsOf<CT, C, F>, F["params"]> extends infer Rest ?
      Rest extends Err ? Rest :
      Telescope<S, N, Rest> extends { xs: infer Fs extends unknown[]; rest: infer Ret; n: infer N2 extends Nat } ?
        Fs["length"] extends NF ?
          FamApp<F, Ret> extends infer Is ?
            [Is] extends [null] ? Err<"invalid constructor return type", Nm> :
            { name: Nm; fields: Fs; indices: Is; n: N2 }
          : never
        : Err<"incorrect constructor field count", Nm>
      : never
    : never
  : Err<"missing constructor", C>;

/** The constructor's type is stated over its own universe parameters, which must equal the
 *  inductive's: nothing to substitute. */
type InstLevelsOf<CT, C, F extends Fam> = CT;

type FieldsOk<S extends St, N extends Nat, F extends Fam, Lvl, Zero extends boolean, Fs> =
  Fs extends [infer X, ...infer R] ?
    (Zero extends true ? true :
      LevelOf<S, N, TyOf<X>> extends infer L ?
        L extends Err ? L : LevelLeq<L, Lvl> extends true ? true : Err<"constructor field universe exceeds inductive universe", X>
      : never) extends infer U ?
      U extends Err ? U :
      Positive<S, N, F, TyOf<X>> extends infer P ? (P extends Err ? P : FieldsOk<S, N, F, Lvl, Zero, R>) : never
    : never :
  true;

type ListAt<Xs, I extends number> = Xs extends unknown[] ? (I extends keyof Xs ? Xs[I] : null) : null;

export type CheckCtor<S extends St, D> =
  D extends { kind: "ctor"; name: infer Nm extends string; lparams: infer Us; induct: infer IN; cidx: infer CI extends number; numParams: infer NP } ?
    DeclOf<S, IN> extends infer I ?
      I extends { kind: "induct"; ctors: infer Cs; lparams: infer IUs; numParams: infer INP } ?
        ([ListAt<Cs, CI>] extends [Nm] ? (SameStrs<Us, IUs> extends true ? ([NP] extends [INP] ? true : false) : false) : false) extends true ?
          InductInfo<S, I> extends infer II ?
            II extends Err ? II :
            II extends { fam: infer F extends Fam; level: infer Lvl; n: infer N0 extends Nat } ?
              Shape<S, N0, F, Lvl, D> extends infer Sh ?
                Sh extends Err ? Sh :
                Sh extends { fields: infer Fs; n: infer N2 extends Nat } ?
                  FieldsOk<S, N2, F, Lvl, IsZeroLevel<Lvl>, Fs>
                : never
              : never
            : never
          : never
        : Err<"incorrect constructor metadata", Nm>
      : Err<"constructor of an unknown inductive", IN>
    : never
  : Err<"not a constructor", D>;

type SameStrs<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false;

// ---------------------------------------------------------------------------
// Recursors

type Shapes<S extends St, N extends Nat, F extends Fam, Lvl, Names, Acc extends unknown[] = []> =
  Names extends [infer C, ...infer R] ?
    Shape<S, N, F, Lvl, DeclOf<S, C>> extends infer Sh ?
      Sh extends Err ? Sh :
      Sh extends { n: infer N2 extends Nat } ? Shapes<S, N2, F, Lvl, R, [...Acc, Sh]> : never
    : never :
  { shapes: Acc; n: N };

/** Recursive field: x : (ys) -> I params idx. { field; locals; indices } or null. */
type RecField<S extends St, N extends Nat, F extends Fam, X> =
  Telescope<S, N, TyOf<X>> extends { xs: infer Ys; rest: infer R; n: infer N2 extends Nat } ?
    FamApp<F, R> extends infer Is ? ([Is] extends [null] ? null : { field: X; locals: Ys; indices: Is; n: N2 }) : never
  : never;

/** Large elimination (motive into any universe), Lean's elim_only_at_universe_zero. */
type LargeElim<S extends St, N extends Nat, Lvl, Shs> =
  IsZeroLevel<Lvl> extends false ? (NeverZero<Lvl> extends true ? true : LargeIfSubsingleton<S, N, Shs>) :
  LargeIfSubsingleton<S, N, Shs>;

/** Lvl is never zero: zero after setting every universe parameter to zero? */
type NeverZero<L> = IsZeroLevel<ZeroParams<L>> extends true ? false : true;
type ZeroParams<L> =
  L extends { l: "param" } ? LZero :
  L extends { l: "succ"; a: infer A } ? { l: "succ"; a: ZeroParams<A> } :
  L extends { l: infer K extends "max" | "imax"; a: infer A; b: infer B } ? { l: K; a: ZeroParams<A>; b: ZeroParams<B> } :
  L;

type LargeIfSubsingleton<S extends St, N extends Nat, Shs> =
  Shs extends [] ? true :
  Shs extends [{ fields: infer Fs; indices: infer Is }] ? AllPropOrIndex<S, N, Fs, Is> :
  false;

type AllPropOrIndex<S extends St, N extends Nat, Fs, Is> =
  Fs extends [infer X, ...infer R] ?
    (IsZeroLevel<LevelOf<S, N, TyOf<X>>> extends true ? true : InList<X, Is>) extends true ? AllPropOrIndex<S, N, R, Is> : false :
  true;

type InList<X, Is> = Is extends [infer I, ...infer R] ? (Same<X, I> extends true ? true : InList<X, R>) : false;

type IsRecursive<F extends Fam, Shs> =
  Shs extends [{ fields: infer Fs }, ...infer R] ? (AnyFieldOccurs<Fs, F["name"]> extends true ? true : IsRecursive<F, R>) : false;
type AnyFieldOccurs<Fs, Name> = Fs extends [infer X, ...infer R] ? (Occurs<TyOf<X>, Name> extends true ? true : AnyFieldOccurs<R, Name>) : false;
type IsReflexive<F extends Fam, Shs> =
  Shs extends [{ fields: infer Fs }, ...infer R] ? (ReflexiveField<Fs, F["name"]> extends true ? true : IsReflexive<F, R>) : false;
type ReflexiveField<Fs, Name> =
  Fs extends [infer X, ...infer R] ? ((Occurs<TyOf<X>, Name> extends true ? (TyOf<X> extends { e: "pi" } ? true : false) : false) extends true ? true : ReflexiveField<R, Name>) : false;

/** Minor premise types and recursive fields, one per constructor. */
type Minors<S extends St, N extends Nat, F extends Fam, Motive, Shs, Acc extends unknown[] = []> =
  Shs extends [infer Sh, ...infer R] ?
    Sh extends { name: infer C extends string; fields: infer Fs extends unknown[]; indices: infer Is extends unknown[] } ?
      Ihs<S, N, F, Motive, Fs> extends { ihs: infer Hs extends unknown[]; recs: infer Rs; n: infer N2 extends Nat } ?
        MkApps<Motive, [...Is, MkApps<MkApps<Const<C, F["levels"]>, F["params"]>, Fs>]> extends infer Concl ?
          Fresh<N2, Bind<[...Fs, ...Hs], Concl>> extends infer M ?
            Minors<S, [...N2, 0], F, Motive, R, [...Acc, { minor: M; shape: Sh; recs: Rs }]>
          : never
        : never
      : never
    : never :
  { minors: Acc; n: N };

type Ihs<S extends St, N extends Nat, F extends Fam, Motive, Fs, Hs extends unknown[] = [], Rs extends unknown[] = []> =
  Fs extends [infer X, ...infer R] ?
    RecField<S, N, F, X> extends infer RF ?
      [RF] extends [null] ? Ihs<S, N, F, Motive, R, Hs, Rs> :
      RF extends { locals: infer Ys extends unknown[]; indices: infer Is extends unknown[]; n: infer N2 extends Nat } ?
        Fresh<N2, Bind<Ys, MkApps<Motive, [...Is, MkApps<X, Ys>]>>> extends infer H ?
          Ihs<S, [...N2, 0], F, Motive, R, [...Hs, H], [...Rs, RF]>
        : never
      : never
    : never :
  { ihs: Hs; recs: Rs; n: N };

type MinorLocals<Ms> = { [K in keyof Ms]: Ms[K] extends { minor: infer M } ? M : never };

type RulesOk<S extends St, N extends Nat, F extends Fam, RecC, Pre extends unknown[], Ms, Rules> =
  Ms extends [infer M, ...infer MR] ?
    Rules extends [infer Rule, ...infer RR] ?
      M extends { minor: infer Mn; shape: { name: infer C; fields: infer Fs extends unknown[] }; recs: infer Rs extends unknown[] } ?
        Rule extends { ctor: C; nfields: Fs["length"]; rhs: infer Rhs } ?
          Bind<[...Pre, ...Fs], MkApps<Mn, [...Fs, ...IhTerms<RecC, Pre, Rs>]>, true> extends infer Want ?
            (Same<Rhs, Want> extends true ? true : Defeq<S, N, Rhs, Want>) extends true ?
              RulesOk<S, N, F, RecC, Pre, MR, RR>
            : Err<"incorrect recursor computation rule", C>
          : never
        : Err<"incorrect recursor rule metadata", C>
      : never
    : Err<"incorrect recursor rule count", F["name"]> :
  Rules extends [] ? true : Err<"incorrect recursor rule count", F["name"]>;

type IhTerms<RecC, Pre extends unknown[], Rs extends unknown[]> = {
  [K in keyof Rs]: Rs[K] extends { field: infer X; locals: infer Ys extends unknown[]; indices: infer Is extends unknown[] } ?
    Bind<Ys, MkApps<RecC, [...Pre, ...Is, MkApps<X, Ys>]>, true> : never
};

export type CheckRec<S0 extends St, D> =
  D extends { kind: "rec"; name: infer RN extends string; lparams: infer RUs extends string[]; type: infer RT;
              numParams: infer NP; numIndices: infer NI; numMotives: infer NMo; numMinors: infer NMi; k: infer K; rules: infer Rules } ?
    // The block: `all` when exported (must be one inductive), else from the name I.rec.
    (D extends { all: infer All } ? (All extends [infer A extends string] ? A : null) :
     RN extends `${infer A}.rec` ? A : null) extends infer IN extends string ?
      DeclOf<S0, IN> extends infer I ?
        I extends { kind: "induct"; ctors: infer Cs extends unknown[]; isRec: infer IsRec; lparams: infer IUs extends string[] } ?
          InductInfo<S0, I> extends infer II ?
            II extends Err ? II :
            II extends { fam: infer F extends Fam; level: infer Lvl; indices: infer Is0 extends unknown[]; n: infer N0 extends Nat } ?
              Shapes<S0, N0, F, Lvl, Cs> extends infer SS ?
                SS extends Err ? SS :
                SS extends { shapes: infer Shs extends unknown[]; n: infer N1 extends Nat } ?
                  ([IsRec] extends [IsRecursive<F, Shs>] ?
                    (I extends { isReflexive: infer IsRefl } ? ([IsRefl] extends [IsReflexive<F, Shs>] ? true : false) : true) : false) extends false ?
                    Err<"incorrect inductive recursion metadata", IN> :
                  LargeElim<S0, N1, Lvl, Shs> extends infer Large ?
                    // Universe parameters: large elimination adds a fresh one in front.
                    (Large extends true ?
                      (RUs extends [infer U0 extends string, ...infer Rest] ?
                        (SameStrs<Rest, IUs> extends true ? (U0 extends IUs[number] ? null : LParam<U0>) : null) : null) :
                      (SameStrs<RUs, IUs> extends true ? LZero : null)) extends infer Elim ?
                      [Elim] extends [null] ? Err<"incorrect recursor universe parameters", RN> :
                      ([NP] extends [F["params"]["length"]] ? [NI] extends [Is0["length"]] ? [NMo] extends [1] ? [NMi] extends [Cs["length"]] ?
                        [K] extends [KLike<Lvl, Shs>] ? true : false : false : false : false : false) extends false ?
                        Err<"incorrect recursor metadata", RN> :
                      // The recursor's own universe scope (it may add the motive universe).
                      { env: S0["env"]; us: RUs; limit: S0["limit"] } extends infer S extends St ?
                        Fresh<N1, MkApps<MkApps<Const<IN, F["levels"]>, F["params"]>, Is0>> extends infer MotiveMajor ?
                        Fresh<[...N1, 0], Bind<[...Is0, MotiveMajor], Sort<Elim>>> extends infer Motive ?
                          Minors<S, [...N1, 0, 0], F, Motive, Shs> extends { minors: infer Ms extends unknown[]; n: infer N2 extends Nat } ?
                            [...F["params"], Motive, ...MinorLocals<Ms>] extends infer Pre extends unknown[] ?
                              Fresh<N2, MkApps<MkApps<Const<IN, F["levels"]>, F["params"]>, Is0>> extends infer Major ?
                                Bind<[...Pre, ...Is0, Major], MkApps<Motive, [...Is0, Major]>> extends infer Want ?
                                  (Same<RT, Want> extends true ? true : Defeq<S, [...N2, 0], RT, Want>) extends true ?
                                    RulesOk<S, [...N2, 0], F, Const<RN, { [J in keyof RUs]: LParam<RUs[J]> }>, Pre, Ms, Rules>
                                  : Err<"incorrect recursor type", RN>
                                : never
                              : never
                            : never
                          : never
                        : never
                        : never
                      : never
                    : never
                  : never
                : never
              : never
            : never
          : never
        : Err<"recursor of an unknown inductive", IN>
      : never
    : Err<"mutual inductive types are not supported yet", RN>
  : Err<"not a recursor", D>;

/** K: a proposition with one constructor and no fields. */
type KLike<Lvl, Shs> = IsZeroLevel<Lvl> extends true ? (Shs extends [{ fields: [] }] ? true : false) : false;
