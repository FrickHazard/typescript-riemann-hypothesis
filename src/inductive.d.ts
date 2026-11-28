// Validation of inductive declarations, after nano-lean `checker/native_inductive.rs` and
// `native_inductive/recursor.rs` (Lean's `inductive.cpp`).
//
// An inductive block (its types, constructors and recursors) is exported as separate
// declarations; each is checked when it is declared:
//   induct: its type opens into numParams + numIndices binders ending in a sort; the
//           block's types (`all`) agree on universe parameters and parameters.
//   ctor:   listed by its inductive at its index; its leading binders are the block's
//           parameters (definitionally); after expanding nested occurrences into
//           auxiliary members, every field is strictly positive and, unless the block is a
//           proposition, lives in a universe at most the block's; it returns its
//           inductive applied to exactly the parameters, with indices not mentioning the
//           family.
//   rec:    the whole block's family is rebuilt (types, then auxiliary members for nested
//           occurrences, in Lean's order) and the recursor regenerated (elimination
//           universe, K, one motive per member, minor premises with induction hypotheses,
//           major premise) and compared with the export: type, metadata and every rule.
// Mutual and nested inductives are supported as Lean expands them: a nested occurrence
// J ds (ds mentioning the family) becomes an auxiliary member standing for J ds, with J's
// constructors; it has its own motive and recursor (T.rec_1, T.rec_2, ...).
//
// Terms are built as nano-lean does: binders are opened as fresh locals (Local<id, type>,
// ids from the counter N), the term is built over the locals, and Bind closes it (with
// auxiliary locals restored to the applications they stand for).

import type { IsTrue, IsFalse } from "./wf";
import type { Nat } from "./nat";
import type { Inst, InstMany, InstLevels, Same, LvlsSame, Const, App, Pi, Lam, Let, Proj, Sort, Local, BVar, R, H } from "./expr";
import type { LZero, LParam, LevelLeq, LevelEq, IsZeroLevel } from "./level";
import type { Head, Args, Take, Drop, NAdd } from "./util";
import type { St, DeclOf, Whnf } from "./whnf";
import type { Defeq } from "./defeq";
import type { Err, Infer } from "./infer";

// ---------------------------------------------------------------------------
// Locals, binding

type Fresh<N extends Nat, T> = Local<N["length"], T>;
type IdOf<X> = X extends { id: infer I extends number } ? I : never;
type TyOf<X> = X extends { t: infer T } ? T : never;
type Rev<T, Acc extends unknown[] = []> = T extends [infer H, ...infer Rest] ? Rev<Rest, [H, ...Acc]> : Acc;
type ToNatN<K extends number, Acc extends Nat = []> = Acc["length"] extends K ? Acc : ToNatN<K, [...Acc, 0]>;

/** Index (unary) of Id in Rev (latest local first), or null. */
type Pos<Rv, Id, Acc extends Nat = []> =
  Rv extends [infer H, ...infer T] ? ([H] extends [Id] ? Acc : Pos<T, Id, [...Acc, 0]>) : null;

/** Replace the locals with ids Rv (latest first) by bvars: Rv[j] -> bvar D + j. */
type AbstractAll<E, Rv extends number[], D extends Nat = []> =
  Rv extends [] ? E :
  H<E> extends false ? E :
  E extends { e: infer K } ? AbstractAllK<E, Rv, D, K> : E;

type AbstractAllK<E, Rv extends number[], D extends Nat, K> =
  K extends "local" ? (E extends { id: infer I } ? (Pos<Rv, I> extends infer P extends Nat ? BVar<[...D, ...P]> : E) : E) :
  K extends "app" ? (E extends { f: infer F; a: infer A } ? App<AbstractAll<F, Rv, D>, AbstractAll<A, Rv, D>> : E) :
  K extends "lam" ? (E extends { t: infer T; b: infer B } ? Lam<AbstractAll<T, Rv, D>, AbstractAll<B, Rv, [...D, 0]>> : E) :
  K extends "pi" ? (E extends { t: infer T; b: infer B } ? Pi<AbstractAll<T, Rv, D>, AbstractAll<B, Rv, [...D, 0]>> : E) :
  K extends "let" ? (E extends { t: infer T; v: infer V; b: infer B } ?
    Let<AbstractAll<T, Rv, D>, AbstractAll<V, Rv, D>, AbstractAll<B, Rv, [...D, 0]>> : E) :
  K extends "proj" ? (E extends { s: infer Sn extends string; i: infer I extends number; x: infer X } ? Proj<Sn, I, AbstractAll<X, Rv, D>> : E) :
  E;

/** Replace auxiliary locals (ids Ids) by the applications they stand for (Apps). */
type Restore<E, Ids extends unknown[], Apps extends unknown[]> =
  Ids extends [] ? E :
  H<E> extends false ? E :
  E extends { e: infer K } ? RestoreK<E, Ids, Apps, K> : E;

type RestoreK<E, Ids extends unknown[], Apps extends unknown[], K> =
  K extends "local" ? (E extends { id: infer I } ? (Pos<Ids, I> extends infer P extends Nat ? Apps[P["length"]] : E) : E) :
  K extends "app" ? (E extends { f: infer F; a: infer A } ? App<Restore<F, Ids, Apps>, Restore<A, Ids, Apps>> : E) :
  K extends "lam" ? (E extends { t: infer T; b: infer B } ? Lam<Restore<T, Ids, Apps>, Restore<B, Ids, Apps>> : E) :
  K extends "pi" ? (E extends { t: infer T; b: infer B } ? Pi<Restore<T, Ids, Apps>, Restore<B, Ids, Apps>> : E) :
  K extends "let" ? (E extends { t: infer T; v: infer V; b: infer B } ? Let<Restore<T, Ids, Apps>, Restore<V, Ids, Apps>, Restore<B, Ids, Apps>> : E) :
  K extends "proj" ? (E extends { s: infer Sn extends string; i: infer I extends number; x: infer X } ? Proj<Sn, I, Restore<X, Ids, Apps>> : E) :
  E;

/** Pi (or Lam with L = true) over the locals Xs, outermost first, with body B; Pre are
 *  earlier locals (latest first) the binder types and body may mention. Auxiliary locals
 *  of the family F are restored first. */
type Bind<F extends Fam, Xs, B, L extends boolean = false, Pre extends number[] = []> =
  Xs extends [infer X, ...infer Rest] ?
    (AbstractAll<Restore<TyOf<X>, Ids<F["aux"]>, F["apps"]>, Pre> extends infer T ?
      (L extends true ? Lam<T, Bind<F, Rest, B, L, [IdOf<X>, ...Pre]>> : Pi<T, Bind<F, Rest, B, L, [IdOf<X>, ...Pre]>>) : never) :
  AbstractAll<Restore<B, Ids<F["aux"]>, F["apps"]>, Pre>;

type Ids<Xs> = { [K in keyof Xs]: IdOf<Xs[K]> };
type MkApps<F, As> = As extends [infer A, ...infer Rest] ? MkApps<App<F, A>, Rest> : F;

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
  Ps extends [infer P, ...infer Rest] ?
    (T extends { e: "pi"; t: infer D; b: infer B } ?
      (IsTrue<Defeq<S, N, D, TyOf<P>>> extends true ? ConsumeParams<S, N, Inst<B, P>, Rest> : Err<"inductive parameter type mismatch", D>) :
    Whnf<S, N, T> extends infer W ? (W extends { e: "pi" } ? ConsumeParams<S, N, W, Ps> : Err<"missing inductive parameter", T>) : never) :
  T;

/** Strip K (unary) leading Pis and substitute the closed values Ds for them. */
type InstParams<T, K extends Nat, Ds extends unknown[], Acc extends Nat = K> =
  Acc extends [0, ...infer A2 extends Nat] ?
    (T extends { e: "pi"; b: infer B } ? InstParams<B, K, Ds, A2> : Err<"missing nested inductive parameter", T>) :
  InstMany<T, Ds, K>;

// ---------------------------------------------------------------------------
// The family: the block's types (names), its universe levels and parameter locals, and
// the auxiliary members found so far (aux: locals standing for apps = J ds; their types
// are the members' index telescopes), with every member's index count.

type Fam = { names: string[]; levels: unknown[]; params: unknown[]; numIndices: number[]; aux: unknown[]; apps: unknown[];
             level: unknown; nested: unknown[] };
type Members<F extends Fam> = [...F["names"], ...F["aux"]]["length"];

/** Does E mention the family (a block type, or an auxiliary local)? Locals' own types are
 *  not looked into: an occurrence is in the term itself, as in Lean. */
type Occurs<E, F extends Fam> =
  E extends { e: infer K } ?
    K extends "const" ? (E extends { n: infer Nm } ? (Nm extends F["names"][number] ? true : false) : false) :
    K extends "local" ? (E extends { id: infer I } ? (I extends Ids<F["aux"]>[number] ? true : false) : false) :
    K extends "app" ? (E extends { f: infer Fn; a: infer A } ? (Occurs<Fn, F> extends true ? true : Occurs<A, F>) : false) :
    K extends "lam" | "pi" ? (E extends { t: infer T; b: infer B } ? (Occurs<T, F> extends true ? true : Occurs<B, F>) : false) :
    K extends "let" ? (E extends { t: infer T; v: infer V; b: infer B } ?
      (Occurs<T, F> extends true ? true : Occurs<V, F> extends true ? true : Occurs<B, F>) : false) :
    K extends "proj" ? (E extends { x: infer X } ? Occurs<X, F> : false) :
    false
  : false;

type AnyOccurs<Es, F extends Fam> = Es extends [infer E, ...infer Rest] ? (Occurs<E, F> extends true ? true : AnyOccurs<Rest, F>) : false;

type SameList<As, Bs> =
  As extends [infer A, ...infer AR] ? (Bs extends [infer B, ...infer BR] ? (IsTrue<Same<A, B>> extends true ? SameList<AR, BR> : false) : false) :
  Bs extends [] ? true : false;

type IndexIn<Xs, X, Acc extends unknown[] = []> =
  Xs extends [infer H, ...infer Rest] ? ([H] extends [X] ? Acc["length"] : IndexIn<Rest, X, [...Acc, 0]>) : null;

/** E = (member m) applied to indices (block types: with exactly the parameters first;
 *  auxiliary members: their local applied to indices), indices not mentioning the family:
 *  { m; indices } or null. */
type FamApp<F extends Fam, E> =
  Head<E> extends infer H ?
    Args<E> extends infer As extends unknown[] ?
      H extends { e: "const"; n: infer Nm; ls: infer Ls } ?
        IndexIn<F["names"], Nm> extends infer M extends number ?
          IsTrue<LvlsSame<Ls, F["levels"]>> extends true ?
            As["length"] extends NAdd<F["params"]["length"], F["numIndices"][M]> ?
              IsTrue<SameList<Take<As, F["params"]["length"]>, F["params"]>> extends true ?
                Drop<As, F["params"]["length"]> extends infer Is ? (AnyOccurs<Is, F> extends true ? null : { m: M; indices: Is }) : never
              : null
            : null
          : null
        : null :
      H extends { e: "local"; id: infer I } ?
        IndexIn<Ids<F["aux"]>, I> extends infer K extends number ?
          NAdd<F["names"]["length"], K> extends infer M extends number ?
            As["length"] extends F["numIndices"][M] ? (AnyOccurs<As, F> extends true ? null : { m: M; indices: As }) : null
          : never
        : null :
      null
    : never
  : never;

// ---------------------------------------------------------------------------
// Nested expansion (Lean's replace_all_nested): outermost applications first; a replaced
// one is not descended into. Threads the family (new auxiliary members) and the counter.

type Expand<S extends St, N extends Nat, F extends Fam, E> =
  IsFalse<Occurs<E, F>> extends true ? { e: E; fam: F; n: N } :
  E extends { e: infer K } ? ExpandK<S, N, F, E, K> : { e: E; fam: F; n: N };

type ExpandK<S extends St, N extends Nat, F extends Fam, E, K> =
  K extends "app" ?
    (Nested<S, N, F, E> extends infer X ?
      X extends Err ? X :
      [X] extends [null] ?
        (E extends { f: infer Fn; a: infer A } ?
          Expand<S, N, F, Fn> extends infer R1 ? R1 extends Err ? R1 : R1 extends { e: infer Fn2; fam: infer F1 extends Fam; n: infer N1 extends Nat } ?
            Expand<S, N1, F1, A> extends infer R2 ? R2 extends Err ? R2 : R2 extends { e: infer A2; fam: infer F2 extends Fam; n: infer N2 extends Nat } ?
              { e: App<Fn2, A2>; fam: F2; n: N2 } : never : never : never : never
        : never) :
      X
    : never) :
  K extends "pi" | "lam" ?
    (E extends { t: infer T; b: infer B } ?
      Expand<S, N, F, T> extends infer R1 ? R1 extends Err ? R1 : R1 extends { e: infer T2; fam: infer F1 extends Fam; n: infer N1 extends Nat } ?
        Expand<S, N1, F1, B> extends infer R2 ? R2 extends Err ? R2 : R2 extends { e: infer B2; fam: infer F2 extends Fam; n: infer N2 extends Nat } ?
          { e: K extends "pi" ? Pi<T2, B2> : Lam<T2, B2>; fam: F2; n: N2 } : never : never : never : never
    : never) :
  K extends "let" ?
    (E extends { t: infer T; v: infer V; b: infer B } ?
      Expand<S, N, F, T> extends infer R1 ? R1 extends Err ? R1 : R1 extends { e: infer T2; fam: infer F1 extends Fam; n: infer N1 extends Nat } ?
        Expand<S, N1, F1, V> extends infer R2 ? R2 extends Err ? R2 : R2 extends { e: infer V2; fam: infer F2 extends Fam; n: infer N2 extends Nat } ?
          Expand<S, N2, F2, B> extends infer R3 ? R3 extends Err ? R3 : R3 extends { e: infer B2; fam: infer F3 extends Fam; n: infer N3 extends Nat } ?
            { e: Let<T2, V2, B2>; fam: F3; n: N3 } : never : never : never : never : never : never
    : never) :
  K extends "proj" ?
    (E extends { s: infer Sn extends string; i: infer I extends number; x: infer X } ?
      Expand<S, N, F, X> extends infer R1 ? R1 extends Err ? R1 : R1 extends { e: infer X2; fam: infer F1 extends Fam; n: infer N1 extends Nat } ?
        { e: Proj<Sn, I, X2>; fam: F1; n: N1 } : never : never
    : never) :
  { e: E; fam: F; n: N };

/** A nested occurrence J ds args (J an inductive outside the block, ds its parameters,
 *  some mentioning the family): the auxiliary local applied to args; null if not one. */
type Nested<S extends St, N extends Nat, F extends Fam, E> =
  Head<E> extends { e: "const"; n: infer J extends string; ls: infer Ls extends unknown[] } ?
    J extends F["names"][number] ? null :
    DeclOf<S, J> extends infer JD ?
      JD extends { kind: "induct"; numParams: infer JNP extends number } ?
        Args<E> extends infer As extends unknown[] ?
          Take<As, JNP> extends infer Ds extends unknown[] ?
            Ds["length"] extends JNP ?
              IsFalse<AnyOccurs<Ds, F>> extends true ? null :
              AllClosed<Ds> extends false ? Err<"nested inductive parameters contain constructor-local variables", J> :
              MkApps<Const<J, Ls>, Ds> extends infer Key ?
                FindApp<F["apps"], Key> extends infer K0 ?
                  ([K0] extends [null] ? AddNested<S, N, F, JD, Ls, Ds> : { own: K0; fam: F; n: N }) extends infer AR ?
                    AR extends Err ? AR :
                    AR extends { own: infer Own extends number; fam: infer F2 extends Fam; n: infer N2 extends Nat } ?
                      { e: MkApps<F2["aux"][Own], Drop<As, JNP>>; fam: F2; n: N2 }
                    : never
                  : never
                : never
              : never
            : null
          : never
        : never
      : null
    : never
  : null;

type AllClosed<Ds> = Ds extends [infer D, ...infer Rest] ? (R<D> extends [] ? AllClosed<Rest> : false) : true;
type FindApp<Apps, Key, Acc extends unknown[] = []> =
  Apps extends [infer A, ...infer Rest] ? (IsTrue<Same<A, Key>> extends true ? Acc["length"] : FindApp<Rest, Key, [...Acc, 0]>) : null;

/** Every type of J's mutual family becomes an auxiliary member, in its order. */
type AddNested<S extends St, N extends Nat, F extends Fam, JD, Ls extends unknown[], Ds extends unknown[]> =
  JD extends { name: infer JN; numParams: infer JNP extends number; lparams: infer JUs extends unknown[] } ?
    Ls["length"] extends JUs["length"] ?
      AddMembers<S, N, F, BlockNames<JD>, JN, JNP, JUs, Ls, Ds, null>
    : Err<"nested inductive universe argument count mismatch", JN>
  : Err<"invalid nested inductive", JD>;

type AddMembers<S extends St, N extends Nat, F extends Fam, Names, JN, JNP extends number, JUs, Ls extends unknown[], Ds extends unknown[], Own> =
  Names extends [infer T extends string, ...infer Rest] ?
    DeclOf<S, T> extends infer TD ?
      TD extends { kind: "induct"; type: infer TT; numParams: JNP; numIndices: infer TNI extends number; lparams: JUs } ?
        InstParams<InstLevels<TT, JUs, Ls>, ToNatN<JNP>, Ds> extends infer Ty ?
          Ty extends Err ? Ty :
          Telescope<S, N, Ty> extends { xs: infer Is extends unknown[]; rest: infer Rr; n: infer N2 extends Nat } ?
            Is["length"] extends TNI ?
              Rr extends { e: "sort"; l: infer L } ?
                IsTrue<LevelEq<F["level"], L>> extends true ?
                  Fresh<N2, Ty> extends infer X ?
                    AddMembers<S, [...N2, 0],
                      { names: F["names"]; levels: F["levels"]; params: F["params"]; numIndices: [...F["numIndices"], TNI];
                        aux: [...F["aux"], X]; apps: [...F["apps"], MkApps<Const<T, Ls>, Ds>]; level: F["level"];
                        nested: [...F["nested"], { ind: TD; levels: Ls; ds: Ds; indices: Is }] },
                      Rest, JN, JNP, JUs, Ls, Ds, [T] extends [JN] ? F["aux"]["length"] : Own>
                  : never
                : Err<"nested inductive universe mismatch", T>
              : Err<"nested inductive type does not end in a sort", T>
            : Err<"incorrect nested inductive index count", T>
          : never
        : never
      : Err<"invalid nested mutual family", T>
    : never :
  [Own] extends [null] ? Err<"invalid nested mutual family", JN> : { own: Own; fam: F; n: N };

// ---------------------------------------------------------------------------
// Fields: universe bound and strict positivity

/** The universe level of a type (as infer-only). */
type LevelOf<S extends St, N extends Nat, T> =
  Infer<S, N, T, true> extends infer TT ? (Whnf<S, N, TT> extends { e: "sort"; l: infer L } ? L : Err<"expected a sort", T>) : never;

/**
 * Strict positivity. A type that does not mention the family is positive without
 * reduction: its constants were all declared before the block (constructors follow their
 * types directly), so no unfolding can produce a family member. Others are reduced, as in
 * Lean: the family may occur only as the codomain of Pis, applied as a member.
 */
type Positive<S extends St, N extends Nat, F extends Fam, T> =
  IsFalse<Occurs<T, F>> extends true ? true :
  Whnf<S, N, T> extends infer W ?
    IsFalse<Occurs<W, F>> extends true ? true :
    W extends { e: "pi"; t: infer D; b: infer B } ?
      (Occurs<D, F> extends true ? Err<"negative inductive occurrence", D> : Positive<S, [...N, 0], F, Inst<B, Fresh<N, D>>>) :
    [FamApp<F, W>] extends [null] ? Err<"invalid recursive inductive occurrence", W> : true
  : never;

type FieldsOk<S extends St, N extends Nat, F extends Fam, Zero extends boolean, Fs> =
  Fs extends [infer X, ...infer Rest] ?
    (Zero extends true ? true :
      LevelOf<S, N, TyOf<X>> extends infer L ?
        L extends Err ? L : IsTrue<LevelLeq<L, F["level"]>> extends true ? true : Err<"constructor field universe exceeds inductive universe", X>
      : never) extends infer U ?
      U extends Err ? U :
      Positive<S, N, F, TyOf<X>> extends infer P ? (P extends Err ? P : FieldsOk<S, N, F, Zero, Rest>) : never
    : never :
  true;

// ---------------------------------------------------------------------------
// Opening the block: its types (`all`), first type's parameters opened, the others'
// consumed against them, every type's indices.

type BlockNames<I> = I extends { all: infer All extends string[] } ? All : I extends { name: infer Nm extends string } ? [Nm] : never;

type OpenBlock<S extends St, I> =
  I extends { kind: "induct"; lparams: infer Us extends string[]; numParams: infer NP extends number } ?
    BlockNames<I> extends [infer T0 extends string, ...unknown[]] ?
      DeclOf<S, T0> extends { kind: "induct"; type: infer TT } ?
        OpenN<S, [], TT, ToNatN<NP>> extends infer O ?
          O extends Err ? O :
          O extends { xs: infer Ps extends unknown[]; rest: infer Rest0; n: infer N1 extends Nat } ?
            OpenTypes<S, N1, BlockNames<I>, BlockNames<I>, Us, NP, Ps, Rest0, [], [], null>
          : never
        : never
      : Err<"missing inductive", T0>
    : Err<"empty inductive block", I>
  : Err<"not an inductive type", I>;

type OpenTypes<S extends St, N extends Nat, All extends string[], Names, Us extends string[], NP extends number, Ps extends unknown[],
               First, NIs extends number[], Indices extends unknown[], Lvl> =
  Names extends [infer T extends string, ...infer Rest] ?
    DeclOf<S, T> extends infer D ?
      D extends { kind: "induct"; type: infer TT; lparams: infer DUs; numParams: NP; numIndices: infer NI extends number } ?
        ([DUs] extends [Us] ? ([Us] extends [DUs] ? (D extends { all: infer A } ? ([A] extends [All] ? true : false) : true) : false) : false) extends false ?
          Err<"inconsistent mutual inductive parameters", T> :
        (Indices extends [] ? First : ConsumeParams<S, N, TT, Ps>) extends infer RestT ?
          RestT extends Err ? RestT :
          Telescope<S, N, RestT> extends { xs: infer Is extends unknown[]; rest: infer Rr; n: infer N2 extends Nat } ?
            Is["length"] extends NI ?
              Rr extends { e: "sort"; l: infer L } ?
                ([Lvl] extends [null] ? true : LevelEq<Lvl, L>) extends true ?
                  OpenTypes<S, N2, All, Rest, Us, NP, Ps, First, [...NIs, NI], [...Indices, Is], [Lvl] extends [null] ? L : Lvl>
                : Err<"mutual inductive universe mismatch", T>
              : Err<"inductive type does not end in a sort", T>
            : Err<"incorrect inductive index count", T>
          : never
        : never
      : Err<"inconsistent mutual inductive parameters", T>
    : never :
  { fam: { names: All; levels: { [K in keyof Us]: LParam<Us[K]> }; params: Ps; numIndices: NIs; aux: []; apps: []; level: Lvl; nested: [] };
    indices: Indices; n: N; us: Us };

/** The inductive's own check (its block's other types may not be declared yet). */
export type CheckInduct<S extends St, D> =
  D extends { kind: "induct"; name: infer Nm extends string; type: infer T; numParams: infer NP extends number; numIndices: infer NI extends number } ?
    (D extends { all: infer All extends unknown[] } ? (Nm extends All[number] ? true : false) : true) extends false ? Err<"inductive not in its own block", Nm> :
    OpenN<S, [], T, ToNatN<NP>> extends infer O ?
      O extends Err ? O :
      O extends { rest: infer Rest; n: infer N1 extends Nat } ?
        Telescope<S, N1, Rest> extends { xs: infer Is extends unknown[]; rest: infer Rr } ?
          Is["length"] extends NI ? (Rr extends { e: "sort" } ? true : Err<"inductive type does not end in a sort", Nm>) : Err<"incorrect inductive index count", Nm>
        : never
      : never
    : never
  : Err<"not an inductive type", D>;

// ---------------------------------------------------------------------------
// Constructor shapes, member by member in Lean's order: the block's types, then each
// auxiliary member as its nested occurrence was found. Pick lists, per block type, the
// constructors to process (all of them for a recursor, one for a constructor's check).

type Shape = { name: string; head: unknown; fields: unknown[]; indices: unknown[]; owner: number };

type Process<S extends St, N extends Nat, F extends Fam, Pick extends unknown[], Expand extends boolean, Zero extends boolean,
             M extends unknown[] = [], Acc extends unknown[] = []> =
  M["length"] extends Members<F> ? { shapes: Acc; fam: F; n: N } :
  (M["length"] extends LessThan<M["length"], F["names"]["length"]> ?
    // a block type: its picked constructors
    OriginalCtors<S, N, F, Pick[M["length"]], M["length"], Expand, Zero, Acc> :
    // an auxiliary member: J's constructors at ds
    AuxCtors<S, N, F, M["length"], Expand, Zero, Acc>) extends infer R ?
    R extends Err ? R :
    R extends { acc: infer A2 extends unknown[]; fam: infer F2 extends Fam; n: infer N2 extends Nat } ?
      Process<S, N2, F2, Pick, Expand, Zero, [...M, 0], A2>
    : never
  : never;

/** I < Len (both small numbers)? As a union-free test usable in extends: I or never. */
type LessThan<I extends number, Len extends number> = ToNatN<Len> extends [...ToNatN<I>, 0, ...0[]] ? I : never;

// A constructor is given by name (looked up) or, for the declaration being checked (which
// cannot see itself in the environment), as the declaration itself.
type OriginalCtors<S extends St, N extends Nat, F extends Fam, Cs, Owner extends number, Expand extends boolean, Zero extends boolean, Acc extends unknown[]> =
  Cs extends [infer C0, ...infer Rest] ?
    (C0 extends string ? DeclOf<S, C0> : C0) extends infer CD ?
      CD extends { kind: "ctor"; name: infer C extends string; type: infer CT; numFields: infer NF extends number } ?
        ConsumeParams<S, N, CT, F["params"]> extends infer R0 ?
          R0 extends Err ? R0 :
          (Expand extends true ? ExpandTo<S, N, F, R0> : { e: R0; fam: F; n: N }) extends infer X ?
            X extends Err ? X :
            X extends { e: infer R1; fam: infer F1 extends Fam; n: infer N1 extends Nat } ?
              ShapeOf<S, N1, F1, R1, C, MkApps<Const<C, F1["levels"]>, F1["params"]>, Owner, NF, Zero> extends infer Sh ?
                Sh extends Err ? Sh :
                Sh extends { shape: infer Shp; n: infer N2 extends Nat } ?
                  OriginalCtors<S, N2, F1, Rest, Owner, Expand, Zero, [...Acc, Shp]>
                : never
              : never
            : never
          : never
        : never
      : Err<"missing constructor", C0>
    : never :
  { acc: Acc; fam: F; n: N };

type AuxCtors<S extends St, N extends Nat, F extends Fam, Owner extends number, Expand extends boolean, Zero extends boolean, Acc extends unknown[]> =
  NSubN<Owner, F["names"]["length"]> extends infer K extends number ?
    F["nested"][K] extends { ind: { ctors: infer Cs; numParams: infer JNP extends number }; levels: infer Ls extends unknown[]; ds: infer Ds extends unknown[] } ?
      AuxCtorList<S, N, F, Cs, JNP, Ls, Ds, Owner, Zero, Acc>
    : Err<"invalid nested member", Owner>
  : never;

type NSubN<A extends number, B extends number> = ToNatN<A> extends [...ToNatN<B>, ...infer R] ? R["length"] : never;

type AuxCtorList<S extends St, N extends Nat, F extends Fam, Cs, JNP extends number, Ls extends unknown[], Ds extends unknown[], Owner extends number, Zero extends boolean, Acc extends unknown[]> =
  Cs extends [infer C extends string, ...infer Rest] ?
    DeclOf<S, C> extends { kind: "ctor"; type: infer CT; lparams: infer CUs; numFields: infer NF extends number } ?
      InstParams<InstLevels<CT, CUs, Ls>, ToNatN<JNP>, Ds> extends infer R0 ?
        R0 extends Err ? R0 :
        ExpandTo<S, N, F, R0> extends infer X ?
          X extends Err ? X :
          X extends { e: infer R1; fam: infer F1 extends Fam; n: infer N1 extends Nat } ?
            ShapeOf<S, N1, F1, R1, C, MkApps<Const<C, Ls>, Ds>, Owner, NF, Zero> extends infer Sh ?
              Sh extends Err ? Sh :
              Sh extends { shape: infer Shp; n: infer N2 extends Nat } ? AuxCtorList<S, N2, F1, Rest, JNP, Ls, Ds, Owner, Zero, [...Acc, Shp]> : never
            : never
          : never
        : never
      : never
    : Err<"missing nested constructor", C> :
  { acc: Acc; fam: F; n: N };

type ExpandTo<S extends St, N extends Nat, F extends Fam, E> = Expand<S, N, F, E>;

/** Fields and return of a constructor's (parameter-instantiated, expanded) type, checked. */
type ShapeOf<S extends St, N extends Nat, F extends Fam, T, C, H, Owner extends number, NF extends number, Zero extends boolean> =
  Telescope<S, N, T> extends { xs: infer Fs extends unknown[]; rest: infer Ret; n: infer N2 extends Nat } ?
    Fs["length"] extends NF ?
      FieldsOk<S, N2, F, Zero, Fs> extends infer FO ?
        FO extends Err ? FO :
        FamApp<F, Ret> extends infer FA ?
          FA extends { m: Owner; indices: infer Is extends unknown[] } ?
            { shape: { name: C; head: H; fields: Fs; indices: Is; owner: Owner }; n: N2 }
          : [FA] extends [null] ? Err<"invalid constructor return type", C> : Err<"constructor returns the wrong inductive type", C>
        : never
      : never
    : Err<"incorrect constructor field count", C>
  : never;

/** Whether the block needs nested expansion (its first type's numNested > 0). */
type NeedsExpand<S extends St, F extends Fam> = DeclOf<S, F["names"][0]> extends { numNested: infer NN } ? ([NN] extends [0] ? false : true) : false;

// ---------------------------------------------------------------------------
// Constructors

export type CheckCtor<S extends St, D> =
  D extends { kind: "ctor"; name: infer Nm extends string; lparams: infer Us; induct: infer IN; cidx: infer CI extends number; numParams: infer NP } ?
    DeclOf<S, IN> extends infer I ?
      I extends { kind: "induct"; ctors: infer Cs extends unknown[]; lparams: infer IUs; numParams: infer INP } ?
        ([Cs[CI]] extends [Nm] ? ([Us] extends [IUs] ? ([IUs] extends [Us] ? ([NP] extends [INP] ? true : false) : false) : false) : false) extends false ?
          Err<"incorrect constructor metadata", Nm> :
        OpenBlock<S, I> extends infer B ?
          B extends Err ? B :
          B extends { fam: infer F extends Fam; n: infer N0 extends Nat } ?
            IndexIn<F["names"], IN> extends infer Owner extends number ?
              Process<S, N0, F, PickOne<F["names"], Owner, D>, NeedsExpand<S, F>, IsZeroLevel<F["level"]>> extends infer P ?
                P extends Err ? P : true
              : never
            : Err<"constructor of an inductive outside its block", IN>
          : never
        : never
      : Err<"constructor of an unknown inductive", IN>
    : never
  : Err<"not a constructor", D>;

/** Per block type: [C] for the owner, [] for the others. */
type PickOne<Names, Owner extends number, C> = { [K in keyof Names]: K extends `${Owner}` ? [C] : [] };
type PickAll<S extends St, Names> = { [K in keyof Names]: DeclOf<S, Names[K]> extends { ctors: infer Cs } ? Cs : [] };

// ---------------------------------------------------------------------------
// Recursors

type RecName<F extends Fam, M extends number> =
  M extends LessThan<M, F["names"]["length"]> ? `${F["names"][M]}.rec` :
  `${F["names"][0]}.rec_${NAdd<NSubN<M, F["names"]["length"]>, 1>}`;

type OwnerOf<F extends Fam, RN, M extends unknown[] = []> =
  M["length"] extends Members<F> ? null :
  [RN] extends [RecName<F, M["length"]>] ? M["length"] : OwnerOf<F, RN, [...M, 0]>;

/** Recursive field: x : (ys) -> member applied to indices. { field; locals; owner; indices; n } or null. */
type RecField<S extends St, N extends Nat, F extends Fam, X> =
  Telescope<S, N, TyOf<X>> extends { xs: infer Ys; rest: infer Rr; n: infer N2 extends Nat } ?
    FamApp<F, Rr> extends infer FA ? (FA extends { m: infer M; indices: infer Is } ? { field: X; locals: Ys; owner: M; indices: Is; n: N2 } : null) : never
  : never;

type NeverZero<L> = IsZeroLevel<ZeroParams<L>> extends true ? false : true;
type ZeroParams<L> =
  L extends { l: "param" } ? LZero :
  L extends { l: "succ"; a: infer A } ? { l: "succ"; a: ZeroParams<A> } :
  L extends { l: infer K extends "max" | "imax"; a: infer A; b: infer B } ? { l: K; a: ZeroParams<A>; b: ZeroParams<B> } :
  L;

/** Large elimination (Lean's elim_only_at_universe_zero, nano-lean forced_elimination). */
type LargeElim<S extends St, N extends Nat, F extends Fam, Shs extends unknown[]> =
  NeverZero<F["level"]> extends true ? true :
  Members<F> extends 1 ?
    (Shs extends [] ? true : Shs extends [{ fields: infer Fs; indices: infer Is }] ? AllPropOrIndex<S, N, Fs, Is> : false) :
  false;

type AllPropOrIndex<S extends St, N extends Nat, Fs, Is> =
  Fs extends [infer X, ...infer Rest] ?
    (IsTrue<IsZeroLevel<LevelOf<S, N, TyOf<X>>>> extends true ? true : InList<X, Is>) extends true ? AllPropOrIndex<S, N, Rest, Is> : false :
  true;
type InList<X, Is> = Is extends [infer I, ...infer Rest] ? (IsTrue<Same<X, I>> extends true ? true : InList<X, Rest>) : false;

/** K: a proposition, one member, one constructor without fields. */
type KLike<F extends Fam, Shs> = IsTrue<IsZeroLevel<F["level"]>> extends true ? (Members<F> extends 1 ? (Shs extends [{ fields: [] }] ? true : false) : false) : false;

type AnyFieldOccurs<F extends Fam, Shs> =
  Shs extends [{ fields: infer Fs }, ...infer Rest] ? (FieldOccurs<F, Fs> extends true ? true : AnyFieldOccurs<F, Rest>) : false;
type FieldOccurs<F extends Fam, Fs> = Fs extends [infer X, ...infer Rest] ? (Occurs<TyOf<X>, F> extends true ? true : FieldOccurs<F, Rest>) : false;
type AnyReflexive<F extends Fam, Shs> =
  Shs extends [{ fields: infer Fs }, ...infer Rest] ? (ReflexiveField<F, Fs> extends true ? true : AnyReflexive<F, Rest>) : false;
type ReflexiveField<F extends Fam, Fs> =
  Fs extends [infer X, ...infer Rest] ? ((Occurs<TyOf<X>, F> extends true ? (TyOf<X> extends { e: "pi" } ? true : false) : false) extends true ? true : ReflexiveField<F, Rest>) : false;

/** Every block type's isRec / isReflexive / (first type's) numNested agree with the shapes. */
type MetaOk<S extends St, F extends Fam, Shs, Names> =
  Names extends [infer T, ...infer Rest] ?
    DeclOf<S, T> extends infer D ?
      (D extends { isRec: infer IR } ? [IR] extends [AnyFieldOccurs<F, Shs>] ? true : false : false) extends false ? false :
      (D extends { isReflexive: infer IRf } ? [IRf] extends [AnyReflexive<F, Shs>] ? true : false : true) extends false ? false :
      MetaOk<S, F, Shs, Rest>
    : never :
  (DeclOf<S, F["names"][0]> extends { numNested: infer NN } ? ([NN] extends [F["aux"]["length"]] ? true : false) : (F["aux"] extends [] ? true : false));

/** Motive locals, one per member. */
type Motives<F extends Fam, Indices extends unknown[], Elim, N extends Nat, M extends unknown[] = [], Acc extends unknown[] = []> =
  M["length"] extends Members<F> ? { motives: Acc; n: N } :
  MemberHead<F, M["length"]> extends infer Hd ?
    MemberIndices<F, Indices, M["length"]> extends infer Is extends unknown[] ?
      Fresh<N, MkApps<Hd, Is>> extends infer Mj ?
        Fresh<[...N, 0], Bind<F, [...Is, Mj], Sort<Elim>>> extends infer Mo ?
          Motives<F, Indices, Elim, [...N, 0, 0], [...M, 0], [...Acc, Mo]>
        : never
      : never
    : never
  : never;

type MemberHead<F extends Fam, M extends number> =
  M extends LessThan<M, F["names"]["length"]> ? MkApps<Const<F["names"][M], F["levels"]>, F["params"]> :
  F["apps"][NSubN<M, F["names"]["length"]>];
type MemberIndices<F extends Fam, Indices extends unknown[], M extends number> =
  M extends LessThan<M, F["names"]["length"]> ? Indices[M] :
  F["nested"][NSubN<M, F["names"]["length"]>] extends { indices: infer Is } ? Is : never;

/** Minor premise locals, one per shape, with their recursive fields. */
type Minors<S extends St, N extends Nat, F extends Fam, Mos extends unknown[], Shs, Acc extends unknown[] = []> =
  Shs extends [infer Sh, ...infer Rest] ?
    Sh extends { head: infer Hd; fields: infer Fs extends unknown[]; indices: infer Is extends unknown[]; owner: infer O extends number } ?
      Ihs<S, N, F, Mos, Fs> extends { ihs: infer Hs extends unknown[]; recs: infer Rs; n: infer N2 extends Nat } ?
        Fresh<N2, Bind<F, [...Fs, ...Hs], MkApps<Mos[O], [...Is, MkApps<Hd, Fs>]>>> extends infer Mn ?
          Minors<S, [...N2, 0], F, Mos, Rest, [...Acc, { minor: Mn; shape: Sh; recs: Rs }]>
        : never
      : never
    : never :
  { minors: Acc; n: N };

type Ihs<S extends St, N extends Nat, F extends Fam, Mos extends unknown[], Fs, Hs extends unknown[] = [], Rs extends unknown[] = []> =
  Fs extends [infer X, ...infer Rest] ?
    RecField<S, N, F, X> extends infer RF ?
      [RF] extends [null] ? Ihs<S, N, F, Mos, Rest, Hs, Rs> :
      RF extends { locals: infer Ys extends unknown[]; owner: infer O extends number; indices: infer Is extends unknown[]; n: infer N2 extends Nat } ?
        Fresh<N2, Bind<F, Ys, MkApps<Mos[O], [...Is, MkApps<X, Ys>]>>> extends infer H ?
          Ihs<S, [...N2, 0], F, Mos, Rest, [...Hs, H], [...Rs, RF]>
        : never
      : never
    : never :
  { ihs: Hs; recs: Rs; n: N };

type LengthOf<X> = X extends unknown[] ? X["length"] : never;
type MinorLocals<Ms> = { [K in keyof Ms]: Ms[K] extends { minor: infer M } ? M : never };
type OwnedBy<Ms, O extends number> = Ms extends [infer M, ...infer Rest] ? (M extends { shape: { owner: O } } ? [M, ...OwnedBy<Rest, O>] : OwnedBy<Rest, O>) : [];

type RulesOk<S extends St, N extends Nat, F extends Fam, RUs extends string[], Pre extends unknown[], Ms, Rules, RN> =
  Ms extends [infer M, ...infer MR] ?
    Rules extends [infer Rule, ...infer RR] ?
      M extends { minor: infer Mn; shape: { name: infer C; fields: infer Fs extends unknown[] }; recs: infer Rs extends unknown[] } ?
        Rule extends { ctor: C; nfields: Fs["length"]; rhs: infer Rhs } ?
          Bind<F, [...Pre, ...Fs], MkApps<Mn, [...Fs, ...IhTerms<F, RUs, Pre, Rs>]>, true> extends infer Want ?
            (IsTrue<Same<Rhs, Want>> extends true ? true : Defeq<S, N, Rhs, Want>) extends true ?
              RulesOk<S, N, F, RUs, Pre, MR, RR, RN>
            : Err<"incorrect recursor computation rule", C>
          : never
        : Err<"incorrect recursor rule metadata", C>
      : never
    : Err<"incorrect recursor rule count", RN> :
  Rules extends [] ? true : Err<"incorrect recursor rule count", RN>;

type IhTerms<F extends Fam, RUs extends string[], Pre extends unknown[], Rs extends unknown[]> = {
  [K in keyof Rs]: Rs[K] extends { field: infer X; locals: infer Ys extends unknown[]; owner: infer O extends number; indices: infer Is extends unknown[] } ?
    Bind<F, Ys, MkApps<Const<RecName<F, O>, { [J in keyof RUs]: LParam<RUs[J]> }>, [...Pre, ...Is, MkApps<X, Ys>]>, true> : never
};

// CheckRec is split into stages (each a separate alias, a few conditionals deep): tsc
// re-derives the constraints implied by every enclosing conditional each time it resolves a
// type node in a true branch (getConditionalFlowTypeOfType, uncached), so one deeply nested
// alias costs superlinearly in its depth; as one 32-deep alias this was most of the time of
// typical modules.
export type CheckRec<S0 extends St, D> =
  D extends { kind: "rec"; name: infer RN extends string; lparams: infer RUs extends string[]; type: infer RT;
              numParams: infer NP; numIndices: infer NI; numMotives: infer NMo; numMinors: infer NMi; k: infer K; rules: infer Rules } ?
    // The block: `all` when exported, else from the name T.rec.
    (D extends { all: infer All extends string[] } ? All[0] : RN extends `${infer A}.rec` ? A : null) extends infer IN extends string ?
      DeclOf<S0, IN> extends infer I ?
        I extends { kind: "induct"; lparams: infer IUs extends string[] } ?
          CheckRecBlock<S0, D, RN, RUs, RT, [NP, NI, NMo, NMi, K], Rules, IN, I, IUs>
        : Err<"recursor of an unknown inductive", IN>
      : never
    : Err<"recursor of an unknown inductive", RN>
  : Err<"not a recursor", D>;

/** Stage 2: open the inductive block and process its constructors. Meta: [NP, NI, NMo, NMi, K]. */
type CheckRecBlock<S0 extends St, D, RN extends string, RUs extends string[], RT, Meta, Rules, IN extends string, I, IUs extends string[]> =
  OpenBlock<S0, I> extends infer B ?
    B extends Err ? B :
    B extends { fam: infer F0 extends Fam; indices: infer Indices extends unknown[]; n: infer N0 extends Nat } ?
      (D extends { all: infer All } ? ([All] extends [F0["names"]] ? true : false) : true) extends false ? Err<"incorrect recursor metadata", RN> :
      Process<S0, N0, F0, PickAll<S0, F0["names"]>, NeedsExpand<S0, F0>, IsZeroLevel<F0["level"]>> extends infer P ?
        P extends Err ? P :
        P extends { shapes: infer Shs extends unknown[]; fam: infer F extends Fam; n: infer N1 extends Nat } ?
          MetaOk<S0, F, Shs, F["names"]> extends false ? Err<"incorrect inductive recursion metadata", IN> :
          OwnerOf<F, RN> extends infer Owner ?
            [Owner] extends [null] ? Err<"missing recursor", RN> :
            Owner extends number ? CheckRecElim<S0, RN, RUs, RT, Meta, Rules, IUs, Indices, Shs, F, N1, Owner> : never
          : never
        : never
      : never
    : never
  : never;

/** Stage 3: the elimination universe and the recursor's metadata. */
type CheckRecElim<S0 extends St, RN extends string, RUs extends string[], RT, Meta, Rules, IUs extends string[],
                  Indices extends unknown[], Shs extends unknown[], F extends Fam, N1 extends Nat, Owner extends number> =
  LargeElim<S0, N1, F, Shs> extends infer Large ?
    (Large extends true ?
      (RUs extends [infer U0 extends string, ...infer Rest] ?
        ([Rest] extends [IUs] ? ([IUs] extends [Rest] ? (U0 extends IUs[number] ? null : LParam<U0>) : null) : null) : null) :
      ([RUs] extends [IUs] ? ([IUs] extends [RUs] ? LZero : null) : null)) extends infer Elim ?
      [Elim] extends [null] ? Err<"incorrect recursor universe parameters", RN> :
      (Meta extends [infer NP, infer NI, infer NMo, infer NMi, infer K] ?
        ([NP] extends [F["params"]["length"]] ? [NI] extends [LengthOf<MemberIndices<F, Indices, Owner>>] ?
          [NMo] extends [Members<F>] ? [NMi] extends [Shs["length"]] ? [K] extends [KLike<F, Shs>] ? true : false : false : false : false : false)
      : false) extends false ?
        Err<"incorrect recursor metadata", RN> :
      { env: S0["env"]; us: RUs; limit: S0["limit"]; shared: S0["shared"] } extends infer S extends St ?
        CheckRecType<S, RN, RUs, RT, Rules, Indices, Shs, F, N1, Owner, Elim>
      : never
    : never
  : never;

/** Stage 4: the recursor's type and its computation rules. */
type CheckRecType<S extends St, RN extends string, RUs extends string[], RT, Rules,
                  Indices extends unknown[], Shs extends unknown[], F extends Fam, N1 extends Nat, Owner extends number, Elim> =
  Motives<F, Indices, Elim, N1> extends { motives: infer Mos extends unknown[]; n: infer N2 extends Nat } ?
    Minors<S, N2, F, Mos, Shs> extends { minors: infer Ms extends unknown[]; n: infer N3 extends Nat } ?
      [...F["params"], ...Mos, ...MinorLocals<Ms>] extends infer Pre extends unknown[] ?
        MemberIndices<F, Indices, Owner> extends infer Is extends unknown[] ?
          Fresh<N3, MkApps<MemberHead<F, Owner>, Is>> extends infer Major ?
            Bind<F, [...Pre, ...Is, Major], MkApps<Mos[Owner], [...Is, Major]>> extends infer Want ?
              (IsTrue<Same<RT, Want>> extends true ? true : Defeq<S, [...N3, 0], RT, Want>) extends true ?
                RulesOk<S, [...N3, 0], F, RUs, Pre, OwnedBy<Ms, Owner>, Rules, RN>
              : Err<"incorrect recursor type", RN>
            : never
          : never
        : never
      : never
    : never
  : never;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
