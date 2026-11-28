// Weak head normalization, after nano-lean `checker/whnf.rs`.
//
// Every kernel function takes:
//   S : { env; us }  environment and the universe params in scope
//   N : Nat tuple    fresh-local counter; every local in hand has id < N["length"]

import type { IsTrue } from "./wf";
import type { Nat } from "./nat";
import type { Inst, InstMany, InstLevels, Same, Const, App, NatLit, Proj, G, NFor } from "./expr";
import type { Head, Args, MkApps, Take, Drop, At, NAdd, TakeLast, Range } from "./util";
import type { NatAdd, NatSub, NatMul, NatDiv, NatMod, NatPow, NatGcd, NatCmp, NatSucc, NatPred } from "./natlit";
import type { Infer, IsProp } from "./infer";
import type { Defeq } from "./defeq";

/**
 * cp: the conversion strategy, Lean's "cheap projections" (src/defeq.d.ts). Both settings
 * are sound (they only choose which reductions to try first); without it is faster on most
 * declarations, with it some category-theory terms that otherwise never finish check
 * quickly. Chosen per check (modcheck --cheap-proj), never affecting what is accepted.
 */
export type St = { env: any; us: string[]; limit?: number; cp?: boolean; shared?: boolean };
/**
 * The state the term functions (whnf, infer, defeq) run with. With `shared` (CheckDeclAt sets
 * it only when every constant of the declaration's terms that is the module's own comes
 * before it, every universe parameter in them is the declaration's, and the module defines
 * none of the kernel's built-in names), the same state for every declaration of a batch:
 * no limit, no universe-scope list. Every term reaching these functions then names only
 * constants the limit would show (the declaration's own terms by that check, the terms of
 * earlier declarations by theirs, unfolding by induction, built-ins imported), and its
 * universe parameters are the declaration's; so dropping them changes no answer, and tsc's
 * per-argument caches are shared across the declarations of a batch (40-64% of the hot
 * functions' calls in typical modules were repeats under another declaration's state).
 */
export type SFor<S extends St> = S["shared"] extends true ? SharedSt<S["env"], S["cp"]> : S;
type SharedSt<Env, CP> = { env: Env; us: string[]; cp: CP; shared: true };

/**
 * Look a constant up. With a `limit` (the index of the declaration being checked), a
 * declaration carrying an `idx` is visible only if it comes strictly earlier, as in
 * nano-lean's `declar` (`i < self.limit`): no self- or forward references, even when one
 * environment object holds a whole batch.
 */
export type DeclOf<S extends St, Name> =
  Name extends keyof S["env"] ?
    S["env"][Name] extends infer D ?
      // (D is a declaration: field access, not an object pattern, which tsc would build
      // anew per lookup.)
      "idx" extends keyof D ? (G<D, "idx"> extends infer I extends number ?
        S["limit"] extends number ? (IsTrue<Earlier<I, S["limit"]>> extends true ? D : null) : D
      : D) : D
    : never
  : null;

type Earlier<I extends number, L extends number> = NatCmp<`${I}`, `${L}`> extends "lt" ? true : false;

// ---------------------------------------------------------------------------
// whnf_core: beta, zeta, iota (recursors, quotients), projections. No delta.

export type WhnfCore<S extends St, N extends Nat, E, C extends boolean = false> =
  WhnfCoreN<SFor<S>, NFor<N, E>, E, C> extends infer R ? ([R] extends [null] ? E : R) : never;

/**
 * whnf_core, reporting "no change" as null. Callers that need to know whether reduction
 * did anything (defeq) test for null instead of comparing the whole term with Same.
 */
// C ("cheap projections", Lean's whnf_core cheap_proj): a projection reduces its structure
// with whnf_core only, not whnf (no delta). Conversion uses it first and in lazy delta
// steps, as Lean's kernel does, so it does not fully unfold instance structures it may
// never need; when stuck it reduces fully (DefeqStuck). Either way only sound reductions.
export type WhnfCoreN<S extends St, N extends Nat, E, C extends boolean = false> = WhnfCoreK<S, N, E, G<E, "e">, C>;
type WhnfCoreK<S extends St, N extends Nat, E, K, C extends boolean> =
  K extends "app" ? WhnfCoreAppN<S, N, Head<E>, Args<E>, C> :
  K extends "let" ? WhnfCore<S, N, Inst<G<E, "b">, G<E, "v">>, C> :
  // zeta-delta: a let-bound local unfolds to its value
  K extends "local" ? ("v" extends keyof E ? WhnfCore<S, N, G<E, "v">, C> : null) :
  K extends "proj" ?
    (G<E, "i"> extends infer I extends number ?
      (ReduceProj<S, N, I, G<E, "x">, C> extends infer R ? ([R] extends [null] ? null : WhnfCore<S, N, R, C>) : never) : null) :
  null;

type WhnfCoreAppN<S extends St, N extends Nat, F0, As extends unknown[], C extends boolean> =
  WhnfCoreN<S, N, F0, C> extends infer F1 ?
    [F1] extends [null] ?
      // Head already normal.
      (G<F0, "e"> extends "lam" ? WhnfCore<S, N, Beta<F0, As>, C> :
        ReduceRec<S, N, F0, As> extends infer R ? ([R] extends [null] ? null : WhnfCore<S, N, R, C>) : never) :
    // Head reduced to F1.
    G<F1, "e"> extends "lam" ? WhnfCore<S, N, Beta<F1, As>, C> : WhnfCore<S, N, MkApps<F1, As>, C>
  : never;

/**
 * Apply a lambda to as many arguments as it has binders: peel the binders, collecting the
 * arguments (innermost first), then substitute them all in one traversal.
 */
type Beta<F, As extends unknown[], K extends Nat = []> =
  K["length"] extends As["length"] ? InstMany<F, As, K> :
  G<F, "e"> extends "lam" ? Beta<G<F, "b">, As, [...K, 0]> :
  MkApps<InstMany<F, As, K>, Drop<As, K["length"]>>;

// ---------------------------------------------------------------------------
// whnf: whnf_core, then Nat literal folding, then delta, until stuck.

export type Whnf<S extends St, N extends Nat, E> = WhnfN<SFor<S>, NFor<N, E>, E>;
type WhnfN<S extends St, N extends Nat, E> =
  G<E, "e"> extends "sort" | "pi" | "lam" | "nat" | "str" ? E :
  G<E, "e"> extends "local" ? ("v" extends keyof E ? Whnf<S, N, G<E, "v">> : E) :
  WhnfCore<S, N, E> extends infer T1 ?
    ReduceNat<S, N, T1> extends infer V ?
      [V] extends [null] ?
        (Unfold<S, T1> extends infer U ? ([U] extends [null] ? T1 : Whnf<S, N, U>) : never) :
      V
    : never
  : never;

/** Delta: unfold the head constant (definitions and theorems, not opaques). */
export type Unfold<S extends St, E> =
  Head<E> extends infer H ? G<H, "e"> extends "const" ? G<H, "ls"> extends infer Ls extends unknown[] ?
    DeclOf<S, G<H, "n">> extends infer D ?
      [D] extends [null] ? null :
      G<D, "kind"> extends "defn" | "thm" ? G<D, "lparams"> extends infer Ps extends unknown[] ?
        Ls["length"] extends Ps["length"] ? MkApps<InstLevels<G<D, "value">, Ps, Ls>, Args<E>> : null
      : null : null
    : never
  : null : null : never;

// ---------------------------------------------------------------------------
// Projections

type ReduceProj<S extends St, N extends Nat, I extends number, X, Cheap extends boolean = false> =
  (Cheap extends true ? WhnfCore<S, N, X, true> : Whnf<S, N, X>) extends infer C ?
    Head<C> extends { e: "const"; n: infer Nm } ?
      DeclOf<S, Nm> extends infer D ? ([D] extends [null] ? null :
        G<D, "kind"> extends "ctor" ? (G<D, "numParams"> extends infer NP extends number ? At<Args<C>, NAdd<NP, I>> : null) : null)
      : never
    : null
  : never;

// ---------------------------------------------------------------------------
// Recursors (iota) and quotients

type ReduceRec<S extends St, N extends Nat, F, As extends unknown[]> =
  G<F, "e"> extends "const" ? G<F, "n"> extends infer Nm ? G<F, "ls"> extends infer Ls extends unknown[] ?
    DeclOf<S, Nm> extends infer D ?
      D extends { kind: "quot" } ?
        (Nm extends "Quot.lift" ? ReduceQuot<S, N, As, 5> : Nm extends "Quot.ind" ? ReduceQuot<S, N, As, 4> : null) :
      D extends { kind: "rec" } ? ReduceIndRec<S, N, D, Ls, As> :
      null
    : never
  : null : null : null;

// Quot.lift f h (Quot.mk r a) ~> f a ; Quot.ind likewise. The function is argument 3.
type ReduceQuot<S extends St, N extends Nat, As extends unknown[], Mk extends number> =
  At<As, Mk> extends infer Major ?
    [Major] extends [null] ? null :
    Whnf<S, N, Major> extends infer M ?
      M extends { e: "app"; a: infer A } ?
        Head<M> extends { e: "const"; n: "Quot.mk" } ?
          Args<M>["length"] extends 3 ? MkApps<App<As[3], A>, Drop<As, NAdd<Mk, 1>>> : null
        : null
      : null
    : never
  : never;

type MajorIdx<R> =
  R extends { numParams: infer A extends number; numMotives: infer B extends number; numMinors: infer C extends number; numIndices: infer D extends number } ?
    NAdd<NAdd<A, B>, NAdd<C, D>> : never;

type ReduceIndRec<S extends St, N extends Nat, R, Ls extends unknown[], As extends unknown[]> =
  MajorIdx<R> extends infer MI extends number ?
    At<As, MI> extends infer Major0 ?
      [Major0] extends [null] ? null :
      (R extends { k: true } ? ExposeK<S, N, R, Major0> : Major0) extends infer Major1 ?
        Whnf<S, N, Major1> extends infer Major2 ?
          (Major2 extends { e: "nat"; v: infer V extends string } ? NatToCtor<V> :
            RecInduct<S, R> extends infer Ind extends string ? ExposeStruct<S, N, Ind, Major2> : Major2
          ) extends infer Major ?
            ApplyRule<R, Ls, As, MI, Major>
          : never
        : never
      : never
    : never
  : never;

type ApplyRule<R, Ls extends unknown[], As extends unknown[], MI extends number, Major> =
  Head<Major> extends { e: "const"; n: infer CName } ?
    R extends { rules: infer Rules; lparams: infer Ps extends unknown[]; numParams: infer NP extends number;
                numMotives: infer NM extends number; numMinors: infer NMin extends number } ?
      FindRule<Rules, CName> extends { nfields: infer NF extends number; rhs: infer Rhs } ?
        Args<Major> extends infer MA extends unknown[] ?
          Take<MA, NF>["length"] extends NF ? // margs.len() >= nfields (Take saturates)
            Ls["length"] extends Ps["length"] ?
              MkApps<MkApps<MkApps<InstLevels<Rhs, Ps, Ls>, Take<As, NAdd<NAdd<NP, NM>, NMin>>>, TakeLast<MA, NF>>, Drop<As, NAdd<MI, 1>>>
            : null
          : null
        : never
      : null
    : never
  : null;

type FindRule<Rules, C> =
  Rules extends [infer R, ...infer Rest] ? (R extends { ctor: C } ? R : FindRule<Rest, C>) : null;

/** The inductive type a recursor eliminates (via its first rule's constructor). */
type RecInduct<S extends St, R> =
  R extends { rules: [{ ctor: infer C }, ...unknown[]] } ?
    DeclOf<S, C> extends { kind: "ctor"; induct: infer I } ? I : null
  : null;

// K-like recursors (e.g. Eq.rec): replace the major premise by the constructor
// if their types agree, so reduction does not need the major to be a constructor.
type ExposeK<S extends St, N extends Nat, R, E> =
  RecInduct<S, R> extends infer Ind extends string ?
    Whnf<S, N, Infer<S, N, E, true>> extends infer T ?
      Head<T> extends { e: "const"; n: Ind; ls: infer L extends unknown[] } ?
        R extends { numParams: infer NP extends number; rules: [{ ctor: infer C extends string }, ...unknown[]] } ?
          MkApps<Const<C, L>, Take<Args<T>, NP>> extends infer NC ?
            Infer<S, N, NC, true> extends infer NT ?
              IsTrue<Defeq<S, N, T, NT>> extends true ? NC : E
            : never
          : never
        : E
      : E
    : never
  : E;

/** Structure-like: one constructor, no indices, not recursive. Returns the constructor decl. */
export type StructureLike<S extends St, Ind> =
  DeclOf<S, Ind> extends { kind: "induct"; ctors: [infer C]; numIndices: 0; isRec: false } ?
    DeclOf<S, C> : null;

// Eta for structures: x ~> mk (x.1) ... (x.n), so recursors on structures reduce.
export type ExposeStruct<S extends St, N extends Nat, Ind extends string, E> =
  StructureLike<S, Ind> extends { name: infer CN extends string; numParams: infer NP extends number; numFields: infer NF extends number } ?
    (Head<E> extends { e: "const"; n: infer H } ? (DeclOf<S, H> extends { kind: "ctor" } ? true : false) : false) extends true ? E :
    Whnf<S, N, Infer<S, N, E, true>> extends infer T ?
      Head<T> extends { e: "const"; n: Ind; ls: infer L extends unknown[] } ?
        IsProp<S, N, T> extends true ? E :
        MkApps<MkApps<Const<CN, L>, Take<Args<T>, NP>>, Fields<Ind, E, Range<NF>>>
      : E
    : never
  : E;

type Fields<Ind extends string, E, Is extends number[]> = { [K in keyof Is]: Proj<Ind, Is[K], E> };

// ---------------------------------------------------------------------------
// Nat literal extension (trusted by name, as in Lean's kernel)

export type NatToCtor<V extends string> =
  V extends "0" ? Const<"Nat.zero"> : App<Const<"Nat.succ">, NatLit<NatPred<V>>>;

type NatVal<S extends St, N extends Nat, E> =
  Whnf<S, N, E> extends infer W ?
    W extends { e: "nat"; v: infer V } ? V :
    W extends { e: "const"; n: "Nat.zero" } ? "0" :
    null
  : never;

type BoolC<B extends boolean> = B extends true ? Const<"Bool.true"> : Const<"Bool.false">;

type BinOp<Op, X extends string, Y extends string> =
  Op extends "Nat.add" ? NatLit<NatAdd<X, Y>> :
  Op extends "Nat.sub" ? NatLit<NatSub<X, Y>> :
  Op extends "Nat.mul" ? NatLit<NatMul<X, Y>> :
  Op extends "Nat.div" ? NatLit<NatDiv<X, Y>> :
  Op extends "Nat.mod" ? NatLit<NatMod<X, Y>> :
  Op extends "Nat.pow" ? NatLit<NatPow<X, Y>> :
  Op extends "Nat.gcd" ? NatLit<NatGcd<X, Y>> :
  Op extends "Nat.beq" ? BoolC<NatCmp<X, Y> extends "eq" ? true : false> :
  Op extends "Nat.ble" ? BoolC<NatCmp<X, Y> extends "gt" ? false : true> :
  null; // land/lor/xor/shiftLeft/shiftRight/log2: not accelerated yet, fall back to delta

type BinOps = "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.mod" | "Nat.pow" | "Nat.gcd" | "Nat.beq" | "Nat.ble";

// By shape, without building the argument list: Nat.succ y, or op x y (a constant head
// applied to exactly one or two arguments). Called on every application in whnf.
export type ReduceNat<S extends St, N extends Nat, E> =
  G<E, "e"> extends "app" ? G<E, "f"> extends infer F ?
    G<F, "e"> extends "const" ?
      (G<F, "n"> extends "Nat.succ" ? (NatVal<S, N, G<E, "a">> extends infer V extends string ? NatLit<NatSucc<V>> : null) : null) :
    G<F, "e"> extends "app" ? G<F, "f"> extends infer H ?
      (G<H, "e"> extends "const" ? G<H, "n"> extends infer Op ?
        (Op extends BinOps ?
          NatVal<S, N, G<F, "a">> extends infer VX extends string ?
            NatVal<S, N, G<E, "a">> extends infer VY extends string ? BinOp<Op, VX, VY> : null
          : null
        : null) : null : null) : null :
    null : null
  : null;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
