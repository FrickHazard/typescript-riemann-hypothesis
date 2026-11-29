// Type inference, after nano-lean `checker/mod.rs` (`infer`, `infer_app`, `infer_proj`)
// and `checker/contextual.rs`. O = "infer only": skip checks, as Lean's `infer_only`.

import type { IsTrue } from "./wf";
import type { Nat } from "./nat";
import type { Inst, InstMany, Abstract, InstLevels, HasVar, Local, LetLocal, Sort, Pi, Const, Proj, G, NFor } from "./expr";
import type { LSucc, LIMax, IsZeroLevel, LevelInScope } from "./level";
import type { Head, Args, Range, Drop } from "./util";
import type { St, DeclOf, Whnf } from "./whnf";
import type { Defeq } from "./defeq";

export type Err<Msg extends string = string, Data = unknown> = { err: Msg; data: Data };

// Dispatch on the node's tag first: one small match, then literal comparisons (cheap in
// tsc), then a single structural match in the taken branch. A chain of full structural
// matches costs an inference and an assignability check per failed branch.
export type Infer<S extends St, N extends Nat, E, O extends boolean> =
  InferK<S, NFor<N, E>, E, O, G<E, "e">>;

type InferK<S extends St, N extends Nat, E, O extends boolean, K> =
  K extends "app" ? InferApp<S, N, Args<E>, Infer<S, N, Head<E>, O>, O> :
  K extends "const" ? (G<E, "ls"> extends infer Ls extends unknown[] ? InferConst<S, G<E, "n">, Ls, O> : never) :
  K extends "local" ? G<E, "t"> :
  K extends "lam" ? InferLam<S, N, G<E, "t">, G<E, "b">, O> :
  K extends "pi" ? InferPi<S, N, G<E, "t">, G<E, "b">, O> :
  K extends "sort" ?
    (G<E, "l"> extends infer L ?
      (O extends true ? Sort<LSucc<L>> :
       IsTrue<LevelInScope<S["us"], L>> extends true ? Sort<LSucc<L>> : Err<"undeclared universe parameter", L>) : never) :
  K extends "var" ? Err<"unexpected bound variable", E> :
  K extends "let" ? InferLet<S, N, G<E, "t">, G<E, "v">, G<E, "b">, O> :
  K extends "proj" ? (G<E, "s"> extends infer SN extends string ? G<E, "i"> extends infer I extends number ? InferProj<S, N, SN, I, G<E, "x">, O> : never : never) :
  K extends "nat" ? LiteralType<S, "Nat"> :
  K extends "str" ? LiteralType<S, "String"> :
  Err<"malformed expression", E>;

type InferConst<S extends St, Nm, Ls extends unknown[], O extends boolean> =
  DeclOf<S, Nm> extends infer D ?
    [D] extends [null] ? Err<"unknown constant", Nm> :
    G<D, "lparams"> extends infer Ps extends unknown[] ?
      Ls["length"] extends Ps["length"] ?
        (O extends true ? InstLevels<G<D, "type">, Ps, Ls> :
         IsTrue<AllInScope<S["us"], Ls>> extends true ? InstLevels<G<D, "type">, Ps, Ls> : Err<"undeclared universe parameter", Ls>) :
        Err<"wrong number of universe levels", Nm>
    : Err<"unknown constant", Nm>
  : never;

type AllInScope<Us extends string[], Ls> =
  Ls extends [infer L, ...infer R] ? (IsTrue<LevelInScope<Us, L>> extends true ? AllInScope<Us, R> : false) : true;

// Infer f a1 .. an from f's type FT. As Lean's infer_app: walk FT's Pi binders keeping the
// arguments pending (Acc, innermost first; bvar j of the current body means Acc[j], K is
// its length), substitute them only into each domain that must be checked and, once, into
// the result, instead of instantiating the whole remaining type after every argument.
type InferApp<S extends St, N extends Nat, As, FT, O extends boolean> =
  FT extends Err ? FT : As extends unknown[] ? InferAppP<S, N, As, FT, [], O> : never;

// As[0..K) are pending (consumed by FT's binders, not yet substituted); As[K] is next.
// Flat: each step's values are bound by helper aliases, not nested `extends infer`. tsc walks
// every enclosing conditional of a branch on each evaluation step (getConditionalFlowTypeOfType,
// getImpliedConstraint per enclosing true branch); the recursive call here, one per argument
// of every application, sat seven true branches deep (most of those walks on FibreMeasure).
type InferAppP<S extends St, N extends Nat, As extends unknown[], FT, K extends Nat, O extends boolean> =
  K["length"] extends As["length"] ? InstMany<FT, As, K> :
  G<FT, "e"> extends "pi" ? InferAppPi<S, N, As, FT, K, O, As[K["length"]]> :
  // Not syntactically a Pi: substitute what is pending, then whnf to expose one.
  K extends [] ? InferAppW<S, N, As, O, Whnf<S, N, FT>> :
  InferAppP<S, N, Drop<As, K["length"]>, InstMany<FT, As, K>, [], O>;
type InferAppPi<S extends St, N extends Nat, As extends unknown[], FT, K extends Nat, O extends boolean, A> =
  O extends true ? InferAppP<S, N, As, G<FT, "b">, [...K, 0], O> : InferAppArg<S, N, As, FT, K, O, Infer<S, N, A, false>>;
type InferAppArg<S extends St, N extends Nat, As extends unknown[], FT, K extends Nat, O extends boolean, AT> =
  AT extends Err ? AT : InferAppDom<S, N, As, FT, K, O, AT, InstMany<G<FT, "t">, As, K>>;
type InferAppDom<S extends St, N extends Nat, As extends unknown[], FT, K extends Nat, O extends boolean, AT, D> =
  IsTrue<Defeq<S, N, AT, D>> extends true ? InferAppP<S, N, As, G<FT, "b">, [...K, 0], O> :
  Err<"application type mismatch", { expected: D; got: AT }>;
type InferAppW<S extends St, N extends Nat, As extends unknown[], O extends boolean, W> =
  W extends { e: "pi" } ? InferAppP<S, N, As, W, [], O> : Err<"function expected", W>;

/** The level of a type's sort, or an error. */
export type SortLevel<S extends St, N extends Nat, TT> =
  TT extends Err ? TT :
  TT extends { e: "sort"; l: infer L } ? { level: L } :
  Whnf<S, N, TT> extends { e: "sort"; l: infer L } ? { level: L } :
  Err<"expected a sort", TT>;

export type CheckType<S extends St, N extends Nat, T> = SortLevel<S, N, Infer<S, N, T, false>>;

type InferLam<S extends St, N extends Nat, T, Bd, O extends boolean> =
  (O extends true ? null : CheckType<S, N, T>) extends infer R ?
    R extends Err ? R :
    Infer<S, [...N, 0], Inst<Bd, Local<N["length"], T>>, O> extends infer BT ?
      BT extends Err ? BT : Pi<T, Abstract<BT, N["length"]>>
    : never
  : never;

type InferPi<S extends St, N extends Nat, T, Bd, O extends boolean> =
  SortLevel<S, N, Infer<S, N, T, O>> extends infer R1 ?
    R1 extends Err ? R1 :
    SortLevel<S, [...N, 0], Infer<S, [...N, 0], Inst<Bd, Local<N["length"], T>>, O>> extends infer R2 ?
      R2 extends Err ? R2 :
      R1 extends { level: infer L1 } ? R2 extends { level: infer L2 } ? Sort<LIMax<L1, L2>> : never : never
    : never
  : never;

type InferLet<S extends St, N extends Nat, T, V, Bd, O extends boolean> =
  (O extends true ? null :
    CheckType<S, N, T> extends infer R ?
      R extends Err ? R :
      Infer<S, N, V, false> extends infer VT ?
        VT extends Err ? VT :
        IsTrue<Defeq<S, N, VT, T>> extends true ? null : Err<"let value type mismatch", { expected: T; got: VT }>
      : never
    : never) extends infer C ?
    // The body with a let-bound local for the value (Lean 4's kernel: a let-declaration in
    // the local context), then the value substituted back into the body's type only.
    C extends Err ? C :
    Infer<S, [...N, 0], Inst<Bd, LetLocal<N["length"], T, V>>, O> extends infer BT ?
      BT extends Err ? BT : Inst<Abstract<BT, N["length"]>, V>
    : never
  : never;

type LiteralType<S extends St, Nm extends string> =
  DeclOf<S, Nm> extends null ? Err<"literal type not declared", Nm> : Const<Nm>;

// ---------------------------------------------------------------------------
// Projections

type InferProj<S extends St, N extends Nat, SN extends string, I extends number, X, O extends boolean> =
  Infer<S, N, X, O> extends infer ST ?
    ST extends Err ? ST :
    Whnf<S, N, ST> extends infer STW ?
      Head<STW> extends { e: "const"; n: SN; ls: infer L } ?
        DeclOf<S, SN> extends { kind: "induct"; ctors: [infer C]; numIndices: 0; numParams: infer NP extends number } ?
          Args<STW> extends infer TA extends unknown[] ?
            TA["length"] extends NP ?
              DeclOf<S, C> extends { type: infer CT; lparams: infer CPs } ?
                ProjWalk<S, N, SN, X, IsProp<S, N, ST>, StripInst<InstLevels<CT, CPs, L>, TA>, Range<I>>
              : Err<"projection of a non-structure", SN>
            : Err<"projection of a non-structure", SN>
          : never
        : Err<"projection of a non-structure", SN>
      : Err<"projection type mismatch", SN>
    : never
  : never;

type StripInst<T, As> =
  As extends [infer A, ...infer R] ? (T extends { e: "pi"; b: infer Bd } ? StripInst<Inst<Bd, A>, R> : Err<"expected a Pi binder", T>) : T;

type ProjWalk<S extends St, N extends Nat, SN extends string, X, IP, R, Is> =
  R extends Err ? R :
  Whnf<S, N, R> extends { e: "pi"; t: infer Ty; b: infer Bd } ?
    Is extends [infer I extends number, ...infer Rest] ?
      HasVar<Bd> extends true ?
        (IP extends true ? (IsTrue<IsProp<S, N, Ty>> extends true ? true : false) : true) extends true ?
          ProjWalk<S, N, SN, X, IP, Inst<Bd, Proj<SN, I, X>>, Rest>
        : Err<"invalid projection", SN>
      : ProjWalk<S, N, SN, X, IP, Bd, Rest>
    : (IP extends true ? (IsTrue<IsProp<S, N, Ty>> extends true ? true : false) : true) extends true ? Ty : Err<"invalid projection", SN>
  : Err<"invalid projection", SN>;

// ---------------------------------------------------------------------------

/** Is T a proposition (T : Prop)? */
export type IsProp<S extends St, N extends Nat, T> =
  Infer<S, N, T, true> extends infer TT ?
    TT extends Err ? false :
    Whnf<S, N, TT> extends { e: "sort"; l: infer L } ? IsZeroLevel<L> : false
  : never;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
