// Weak head normalization, after nano-lean `checker/whnf.rs`.
//
// Every kernel function takes:
//   S : { env; us }  environment and the universe params in scope
//   N : Nat tuple    fresh-local counter; every local in hand has id < N["length"]

import type { IsTrue } from "./wf";
import type { Nat, ToNat } from "./nat";
import type { Inst, InstMany, InstLevels, Same, Const, App, NatLit, Proj, G, NFor, H } from "./expr";
import type { Head, Args, MkApps, MkAppsSlice, Take, Drop, At, NAdd, NSub, TakeLast, Range } from "./util";
import type { NatAdd, NatSub, NatMul, NatDiv, NatMod, NatPow, NatGcd, NatCmp, NatSucc, NatPred } from "./natlit";
import type { Infer, IsProp } from "./infer";
import type { Defeq } from "./defeq";

/**
 * cp: the conversion strategy, Lean's "cheap projections" (src/defeq.d.ts). Both settings
 * are sound (they only choose which reductions to try first); without it is faster on most
 * declarations, with it some category-theory terms that otherwise never finish check
 * quickly. Chosen per check (modcheck --cheap-proj), never affecting what is accepted.
 */
export type St = { env: any; us: string[]; limit?: number; cp?: boolean };

/**
 * Look a constant up. With a `limit` (the index of the declaration being checked), a
 * declaration carrying an `idx` is visible only if it comes strictly earlier, as in
 * nano-lean's `declar` (`i < self.limit`): no self- or forward references, even when one
 * environment object holds a whole batch.
 */
export type DeclOf<S extends St, Name> =
  [Name] extends [never] ? never :
  // Plain indexing, no `keyof` of the environment (a union of every constant's name): a
  // missing name reads as unknown, which is turned into null.
  // (Values bound by helper aliases, not `infer`: each inference fix clears every active
  // instantiation cache.)
  DeclOfD<S,
    // @ts-ignore
    S["env"][Name]>;
// (D is a declaration: field access, not an object pattern, which tsc would build anew per
// lookup.)
type DeclOfD<S extends St, D> = unknown extends D ? null : DeclOfI<S, D, G<D, "idx">>;
type DeclOfI<S extends St, D, I> =
  [I] extends [number] ? (S["limit"] extends number ? (IsTrue<Earlier<I, S["limit"]>> extends true ? D : null) : D) : D;

type Earlier<I extends number, L extends number> = NatCmp<`${I}`, `${L}`> extends "lt" ? true : false;

// ---------------------------------------------------------------------------
// whnf_core: beta, zeta, iota (recursors, quotients), projections. No delta.

export type WhnfCore<S extends St, N extends Nat, E, C extends boolean = false> =
  OrSelf<WhnfCoreN<S, NFor<N, E>, E, C>, E>;
// Results are bound by helper aliases (a type parameter), not `extends infer R`: tsc clears
// every active mapper cache each time it fixes an inferred type (clearActiveMapperCaches).
// A helper's argument is evaluated when it is instantiated, so each helper is reached only
// in the branch that needs its value.
type OrSelf<R, E> = [R] extends [null] ? E : R;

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
    ProjStep<S, N, G<E, "x">, C, G<E, "i">> :
  null;
type ProjStep<S extends St, N extends Nat, X, C extends boolean, I> =
  I extends number ? ThenCore<S, N, ReduceProj<S, N, I, X, C>, C> : null;
/** whnf_core of R, or null if R is null (no reduction). */
type ThenCore<S extends St, N extends Nat, R, C extends boolean> = [R] extends [null] ? null : WhnfCore<S, N, R, C>;

type WhnfCoreAppN<S extends St, N extends Nat, F0, As extends unknown[], C extends boolean> =
  WhnfCoreApp1<S, N, F0, As, C, WhnfCoreN<S, N, F0, C>>;
type WhnfCoreApp1<S extends St, N extends Nat, F0, As extends unknown[], C extends boolean, F1> =
  [F1] extends [null] ?
    // Head already normal.
    (G<F0, "e"> extends "lam" ? WhnfCore<S, N, Beta<F0, As>, C> : ThenCore<S, N, ReduceRec<S, N, F0, As>, C>) :
  // Head reduced to F1.
  G<F1, "e"> extends "lam" ? WhnfCore<S, N, Beta<F1, As>, C> : WhnfCore<S, N, MkApps<F1, As>, C>;

/**
 * Apply a lambda to as many arguments as it has binders: peel the binders, collecting the
 * arguments (innermost first), then substitute them all in one traversal.
 */
type Beta<F, As extends unknown[], K extends Nat = []> =
  K["length"] extends As["length"] ? InstMany<F, As, K> :
  G<F, "e"> extends "lam" ? Beta<G<F, "b">, As, [...K, 0]> :
  MkAppsSlice<InstMany<F, As, K>, As, K, As["length"]>;

// ---------------------------------------------------------------------------
// whnf: whnf_core, then Nat literal folding, then delta, until stuck.

export type Whnf<S extends St, N extends Nat, E> = WhnfN<S, NFor<N, E>, E>;
type WhnfN<S extends St, N extends Nat, E> =
  G<E, "e"> extends "sort" | "pi" | "lam" | "nat" | "str" ? E :
  G<E, "e"> extends "local" ? ("v" extends keyof E ? Whnf<S, N, G<E, "v">> : E) :
  WhnfStep<S, N, WhnfCore<S, N, E>>;
type WhnfStep<S extends St, N extends Nat, T1> = WhnfNat<S, N, T1, ReduceNat<S, N, T1>>;
type WhnfNat<S extends St, N extends Nat, T1, V> = [V] extends [null] ? WhnfDelta<S, N, T1, Unfold<S, T1>> : V;
type WhnfDelta<S extends St, N extends Nat, T1, U> = [U] extends [null] ? T1 : Whnf<S, N, U>;

/** Delta: unfold the head constant (definitions and theorems, not opaques). */
export type Unfold<S extends St, E> = UnfoldH<S, E, Head<E>>;
type UnfoldH<S extends St, E, H> = G<H, "e"> extends "const" ? UnfoldD<E, G<H, "ls">, DeclOf<S, G<H, "n">>> : null;
type UnfoldD<E, Ls, D> =
  [D] extends [null] ? null : G<D, "kind"> extends "defn" | "thm" ? UnfoldP<E, Ls, D, G<D, "lparams">> : null;
type UnfoldP<E, Ls, D, Ps> =
  Ls extends unknown[] ? Ps extends unknown[] ?
    (Ls["length"] extends Ps["length"] ? MkApps<InstLevels<G<D, "value">, Ps, Ls>, Args<E>> : null)
  : null : null;

// ---------------------------------------------------------------------------
// Projections

type ReduceProj<S extends St, N extends Nat, I extends number, X, Cheap extends boolean = false> =
  ProjC<S, I, Cheap extends true ? WhnfCore<S, N, X, true> : Whnf<S, N, X>>;
type ProjC<S extends St, I extends number, C> = ProjH<S, I, C, Head<C>>;
type ProjH<S extends St, I extends number, C, H> = G<H, "e"> extends "const" ? ProjD<I, C, DeclOf<S, G<H, "n">>> : null;
type ProjD<I extends number, C, D> =
  [D] extends [null] ? null : G<D, "kind"> extends "ctor" ? ProjNP<I, C, G<D, "numParams">> : null;
type ProjNP<I extends number, C, NP> = NP extends number ? At<Args<C>, NAdd<NP, I>> : null;

// ---------------------------------------------------------------------------
// Recursors (iota) and quotients

type ReduceRec<S extends St, N extends Nat, F, As extends unknown[]> =
  G<F, "e"> extends "const" ? ReduceRecL<S, N, G<F, "n">, G<F, "ls">, As> : null;
type ReduceRecL<S extends St, N extends Nat, Nm, Ls, As extends unknown[]> =
  Ls extends unknown[] ? ReduceRecD<S, N, Nm, Ls, As, DeclOf<S, Nm>> : null;
type ReduceRecD<S extends St, N extends Nat, Nm, Ls extends unknown[], As extends unknown[], D> =
  D extends { kind: "quot" } ?
    (Nm extends "Quot.lift" ? ReduceQuot<S, N, As, 5> : Nm extends "Quot.ind" ? ReduceQuot<S, N, As, 4> : null) :
  D extends { kind: "rec" } ? ReduceIndRec<S, N, D, Ls, As> :
  null;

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

// Flat (values bound by helper aliases, not `infer`): each `infer` clears the instantiation
// caches of every active level, and these ran once per recursor step. What depends only on
// the recursor R (its arity, levels) is an alias of R alone, computed once per recursor.
type ReduceIndRec<S extends St, N extends Nat, R, Ls extends unknown[], As extends unknown[]> =
  RIRMajor<S, N, R, Ls, As, MajorIdx<R>>;
type RIRMajor<S extends St, N extends Nat, R, Ls extends unknown[], As extends unknown[], MI> =
  MI extends number ? RIRMajor0<S, N, R, Ls, As, MI, At<As, MI>> : never;
type RIRMajor0<S extends St, N extends Nat, R, Ls extends unknown[], As extends unknown[], MI extends number, Major0> =
  [Major0] extends [null] ? null :
  RIRMajor2<S, N, R, Ls, As, MI, Whnf<S, N, R extends { k: true } ? ExposeK<S, N, R, Major0> : Major0>>;
type RIRMajor2<S extends St, N extends Nat, R, Ls extends unknown[], As extends unknown[], MI extends number, Major2> =
  ApplyRule<R, Ls, As, MI, G<Major2, "e"> extends "nat" ? NatLitCtor<G<Major2, "v">> : RIRStruct<S, N, Major2, RecInduct<S, R>>>;
type NatLitCtor<V> = V extends string ? NatToCtor<V> : never;
type RIRStruct<S extends St, N extends Nat, Major2, Ind> = Ind extends string ? ExposeStruct<S, N, Ind, Major2> : Major2;

type ApplyRule<R, Ls extends unknown[], As extends unknown[], MI extends number, Major> =
  ApplyRuleC<R, Ls, As, MI, Major, Head<Major>>;
type ApplyRuleC<R, Ls extends unknown[], As extends unknown[], MI extends number, Major, H> =
  G<H, "e"> extends "const" ? ApplyRuleF<R, Ls, As, MI, Major, FindRule<G<R, "rules">, G<H, "n">>> : null;
type ApplyRuleF<R, Ls extends unknown[], As extends unknown[], MI extends number, Major, Rule> =
  [Rule] extends [null] ? null : ApplyRuleM<R, Ls, As, MI, G<Rule, "nfields">, G<Rule, "rhs">, Args<Major>>;
type ApplyRuleM<R, Ls extends unknown[], As extends unknown[], MI extends number, NF, Rhs, MA> =
  NF extends number ? MA extends unknown[] ?
    (Take<MA, NF>["length"] extends NF ? // margs.len() >= nfields (Take saturates)
      (Ls["length"] extends RecPs<R>["length"] ?
        MkAppsSlice<MkAppsSlice<MkAppsSlice<InstLevels<Rhs, RecPs<R>, Ls>, As, [], RecPre<R>>,
          MA, ToNat<NSub<MA["length"], NF>>, MA["length"]>, As, ToNat<NAdd<MI, 1>>, As["length"]>
      : null)
    : null)
  : null : null;
/** A recursor's universe parameters, and its parameter + motive + minor count (per recursor). */
type RecPs<R> = R extends { lparams: infer Ps extends unknown[] } ? Ps : [];
type RecPre<R> =
  R extends { numParams: infer NP extends number; numMotives: infer NM extends number; numMinors: infer NMin extends number } ?
    NAdd<NAdd<NP, NM>, NMin> : 0;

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

// null at once for a term with a free variable (a local without a value; let-bound locals,
// e.g. omega's certificate polynomials, are evaluated): it cannot evaluate to a literal (short of
// a redex that discards the local, which whnf then reaches by unfolding instead), and
// evaluating it to find out recursed once per unit: a + 50000 is succ (a + 49999), whose
// value is asked for in turn (New.Spanning.Frames: hours per declaration). Sound either way:
// when the literal path fails, whnf unfolds the operation by its definition.
type NatVal<S extends St, N extends Nat, E> = H<E> extends true ? (Opaque<E> extends true ? null : NatValW<S, N, E>) : NatValW<S, N, E>;
// Does E contain a local without a value (a variable, not a let-bound local, whose value
// whnf substitutes)? Cached per node; reached only for terms with a local (H).
type Opaque<E> = H<E> extends false ? false : OpaqueK<E, G<E, "e">>;
type OpaqueK<E, K> =
  [K] extends ["local"] ? ("v" extends keyof E ? false : true) :
  [K] extends ["app"] ? (Opaque<G<E, "f">> extends true ? true : Opaque<G<E, "a">>) :
  [K] extends ["lam" | "pi"] ? (Opaque<G<E, "t">> extends true ? true : Opaque<G<E, "b">>) :
  [K] extends ["let"] ? (Opaque<G<E, "t">> extends true ? true : Opaque<G<E, "v">> extends true ? true : Opaque<G<E, "b">>) :
  [K] extends ["proj"] ? Opaque<G<E, "x">> :
  false;
type NatValW<S extends St, N extends Nat, E> =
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
export type ReduceNat<S extends St, N extends Nat, E> = G<E, "e"> extends "app" ? ReduceNatF<S, N, E, G<E, "f">> : null;
// (Flat: values bound by helper aliases; see OrSelf. ReduceNat runs on every whnf step.)
type ReduceNatF<S extends St, N extends Nat, E, F> =
  G<F, "e"> extends "const" ? (G<F, "n"> extends "Nat.succ" ? NatSuccOf<NatVal<S, N, G<E, "a">>> : null) :
  G<F, "e"> extends "app" ? ReduceNatH<S, N, E, F, G<F, "f">> : null;
type NatSuccOf<V> = V extends string ? NatLit<NatSucc<V>> : null;
type ReduceNatH<S extends St, N extends Nat, E, F, H> = G<H, "e"> extends "const" ? ReduceNatOp<S, N, E, F, G<H, "n">> : null;
// The second argument first: Nat's operations recurse on it, so when it is not a literal
// (a symbolic n) the first one is never evaluated. First-argument-first evaluated, e.g. for
// (a * 50000) + a with a symbolic, a * 50000 to whnf, which unfolds to (a * 49999) + a and
// evaluates a * 49999 in turn: 50,000 nested evaluations before failing (the exponents of
// New.Spanning.Frames, hours per declaration). Either order is sound: when this fails,
// whnf unfolds the operation by its definition instead.
type ReduceNatOp<S extends St, N extends Nat, E, F, Op> = Op extends BinOps ? ReduceNatY<S, N, F, Op, NatVal<S, N, G<E, "a">>> : null;
type ReduceNatY<S extends St, N extends Nat, F, Op extends BinOps, VY> = VY extends string ? ReduceNatX<Op, NatVal<S, N, G<F, "a">>, VY> : null;
type ReduceNatX<Op extends BinOps, VX, VY extends string> = VX extends string ? BinOp<Op, VX, VY> : null;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
