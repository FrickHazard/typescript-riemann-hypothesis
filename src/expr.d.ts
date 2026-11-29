// Expressions, following nano-lean's `term/expr.rs`:
//   - bound variables are de Bruijn indices (unary Nat tuples, we need arithmetic on them)
//   - a free variable (`local`) carries its own type, so inference needs no context
//   - substituted values are always closed (no loose bvars), so they never need lifting

import type { IsTrue } from "./wf";
import type { Nat, ToNat, Pred, Minus, Gt } from "./nat";
import type { LMap, SubstLevel } from "./level";

// Every node carries two cached facts, computed lazily by these constructors (so by the
// kernel's own types, never by the generator), as Lean's kernel caches them in `Expr.data`:
//   r: loose bound-variable range, as a unary Nat: every loose bvar index is < r
//   m: local range, as a unary Nat: every local id in the term is < m (a local's type and
//      value only mention earlier locals, so a local's own m is id + 1); the term contains
//      a free local iff m is not [] (H)
// Substitution, abstraction and occurrence checks return a subterm untouched when these
// show nothing in it can change. A node without them is treated as "anything may occur".
export type BVar<I extends Nat> = { e: "var"; i: I; r: [...I, 0]; m: [] };
export type Local<Id extends number, T> = { e: "local"; id: Id; t: T; r: []; m: [...ToNat<Id>, 0] };
/**
 * A let-bound local: a local that also carries its value, as Lean 4's kernel opens `let`
 * (a let-declaration in the local context). Weak-head reduction unfolds it (zeta-delta,
 * whnf_core's whnf_fvar); everything else treats it as the local it is, so a let body is
 * checked with the small local in place of the value instead of a copy of the value at
 * every occurrence.
 */
export type LetLocal<Id extends number, T, V> = { e: "local"; id: Id; t: T; v: V; r: []; m: [...ToNat<Id>, 0] };
export type Sort<L> = { e: "sort"; l: L; r: []; m: [] };
// ls as a fresh tuple ([...Ls], resolved before the node type gets it): a tuple literal
// written in a type alias (the generated proof files) is a deferred type reference, which
// tsc counts as possibly generic, and so every node built from it (its type arguments) and
// every term above (see SubstLevel).
export type Const<N extends string, Ls extends unknown[] = []> = [...Ls] extends infer L2 ? ConstNode<N, L2> : never;
type ConstNode<N, Ls> = { e: "const"; n: N; ls: Ls; r: []; m: [] };
export type App<F, A> = { e: "app"; f: F; a: A; r: Max<R<F>, R<A>>; m: MaxM<F, A> };
export type Lam<T, B> = { e: "lam"; t: T; b: B; r: Max<R<T>, Pred<R<B>>>; m: MaxM<T, B> };
export type Pi<T, B> = { e: "pi"; t: T; b: B; r: Max<R<T>, Pred<R<B>>>; m: MaxM<T, B> };
export type Let<T, V, B> = { e: "let"; t: T; v: V; b: B; r: Max<Max<R<T>, R<V>>, Pred<R<B>>>; m: MaxN<MaxM<T, V>, Mm<B>> };
/** Projection of field I out of X, whose type is the structure S. */
export type Proj<S extends string, I extends number, X> = { e: "proj"; s: S; i: I; x: X; r: R<X>; m: Mm<X> };
/** Nat literal, canonical decimal string. */
export type NatLit<V extends string> = { e: "nat"; v: V; r: []; m: [] };
export type StrLit<V extends string> = { e: "str"; v: V; r: []; m: [] };

/** Cached loose-bvar range of a node; unknown nodes get a range no depth reaches. */
// (A helper alias binds the field once, as `infer` would, without the inference: tsc clears
// every active mapper cache each time it fixes an inferred type, ~9% of check time.)
export type R<X> = RK<G<X, "r">>;
type RK<Q> = Q extends Nat ? Q : Unbounded;
/** Does the term contain a free local? (true when unknown) */
export type H<X> = Mm<X> extends [] ? false : true;
/**
 * The fresh-local counter a computation on E needs: its local range m (no fresh local
 * from there on can clash with a local of E, and none escapes: inference abstracts them again,
 * whnf opens no binder in its result, defeq returns a verdict). The kernel's functions are
 * types cached by all their arguments, so without this the same closed term is reduced,
 * inferred and compared anew under every counter value (35-67% of those calls on heavy
 * modules), where Lean's caches key on the term alone. A node without a known m keeps the
 * caller's counter (every local in hand is below it).
 */
export type NFor<N extends Nat, E> = NForK<N, Mm<E>>;
export type NFor2<N extends Nat, T, U> = NForK<N, MaxM<T, U>>;
type NForK<N extends Nat, M> = M extends Nat ? M : N;
/** Cached local range of a node; null when unknown (then the caller's counter is kept). */
type Mm<X> = MmK<G<X, "m">>;
type MmK<Q> = Q extends Nat ? (number extends Q["length"] ? null : Q) : null;
type MaxN<A, B> = A extends Nat ? (B extends Nat ? Max<A, B> : null) : null;
type MaxM<X, Y> = MaxN<Mm<X>, Mm<Y>>;
/**
 * Field K of node E, by indexed access. Matching an object pattern instead
 * (E extends { f: infer F }) makes tsc build a new object type per match, infer into it and
 * check assignability: most of the kernel's time (getObjectTypeInstantiation, GC).
 */
// Plain E[K], not E[K & keyof E]: keyof of every kernel-built node (a fresh object type)
// and the intersection with it were ~25% of check time (getIndexType, getIntersectionType).
// tsc rejects E[K] on an unconstrained E at the declaration (hence the ts-ignore; proof
// checks load the kernel with skipLibCheck) but evaluates it on instantiation: E's field K,
// or unknown when E has no field K (also for null), never for never. unknown fails the
// kernel's tests on fields (extends Nat, string, a tag), where the old never passed them all,
// so a missing field cannot pass for a present one. Fields that are optional (a local's let value "v") are tested
// with "v" extends keyof E first.
// @ts-ignore
export type G<E, K extends string> = E[K];
type Or<A, B> = A extends true ? true : B;
type Max<X extends Nat, Y extends Nat> = X extends [...Y, ...0[]] ? X : Y;
type Unbounded = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
/** No loose bvar >= D in E (so instantiating at depth D changes nothing). */
type ClosedAbove<E, D extends Nat> = D extends [...R<E>, ...0[]] ? true : false;

// ---------------------------------------------------------------------------
// Authoring helpers

/** Bound variable by number literal: B<0> is the innermost binder. */
export type B<I extends number> = BVar<ToNat<I>>;

/** Multi-argument application: Ap<F, [A, B]> = App<App<F, A>, B>. */
export type Ap<F, Args extends unknown[]> =
  Args extends [infer A, ...infer R] ? Ap<App<F, A>, R> : F;

// ---------------------------------------------------------------------------
// Instantiate: replace bvar D with V (closed), decrement bvars above D.

export type Inst<E, V, D extends Nat = []> =
  IsTrue<ClosedAbove<E, D>> extends true ? E : InstK<G<E, "e">, E, V, D>;
type InstK<K, E, V, D extends Nat> =
  K extends "var" ? InstVar<E, V, D, G<E, "i">> :
  K extends "app" ? App<Inst<G<E, "f">, V, D>, Inst<G<E, "a">, V, D>> :
  K extends "lam" ? Lam<Inst<G<E, "t">, V, D>, Inst<G<E, "b">, V, [...D, 0]>> :
  K extends "pi" ? Pi<Inst<G<E, "t">, V, D>, Inst<G<E, "b">, V, [...D, 0]>> :
  K extends "let" ? Let<Inst<G<E, "t">, V, D>, Inst<G<E, "v">, V, D>, Inst<G<E, "b">, V, [...D, 0]>> :
  K extends "proj" ? InstProj<E, G<E, "s">, G<E, "i">, Inst<G<E, "x">, V, D>> :
  E;
type InstVar<E, V, D extends Nat, I> = I extends D ? V : I extends [...D, 0, ...0[]] ? BVar<Pred<I>> : E;
// A projection with its field rebuilt (S, I bound by parameters, not `infer`).
type InstProj<E, S, I, X> = S extends string ? I extends number ? Proj<S, I, X> : E : E;

/**
 * Simultaneous instantiation (Lean's `instantiate_rev`): at depth D, bvar D+j becomes
 * Vs[K-1-j] for j < K (Vs in application order: the last of the K values is the innermost
 * binder), and bvars above shift down by K (unary). Vs may be longer than K; only its first
 * K elements are used. Values are closed. One traversal instead of one per value.
 */
export type InstMany<E, Vs extends unknown[], K extends Nat, D extends Nat = []> =
  IsTrue<ClosedAbove<E, D>> extends true ? E : InstManyK<E, Vs, K, D, G<E, "e">>;

type InstManyK<E, Vs extends unknown[], K extends Nat, D extends Nat, Tag> =
  Tag extends "var" ? InstManyVar<E, Vs, K, D, G<E, "i">> :
  Tag extends "app" ? App<InstMany<G<E, "f">, Vs, K, D>, InstMany<G<E, "a">, Vs, K, D>> :
  Tag extends "lam" ? Lam<InstMany<G<E, "t">, Vs, K, D>, InstMany<G<E, "b">, Vs, K, [...D, 0]>> :
  Tag extends "pi" ? Pi<InstMany<G<E, "t">, Vs, K, D>, InstMany<G<E, "b">, Vs, K, [...D, 0]>> :
  Tag extends "let" ? Let<InstMany<G<E, "t">, Vs, K, D>, InstMany<G<E, "v">, Vs, K, D>, InstMany<G<E, "b">, Vs, K, [...D, 0]>> :
  Tag extends "proj" ? InstProj<E, G<E, "s">, G<E, "i">, InstMany<G<E, "x">, Vs, K, D>> :
  E;

// A bvar (flat, in its own aliases: tsc walks every enclosing conditional per evaluation step).
// No `infer` here: the arithmetic goes through Minus/Gt, aliases of two Nats (cached per
// pair). Three `infer`s per bound variable were half of all inference fixes on MinorBasis,
// each clearing the instantiation caches of every active level (~80 deep).
type InstManyVar<E, Vs extends unknown[], K extends Nat, D extends Nat, I> =
  I extends Nat ? (Gt<D, I> extends true ? E : InstManyVarJ<Vs, K, D, Minus<I, D>>) : E;
type InstManyVarJ<Vs extends unknown[], K extends Nat, D extends Nat, J extends Nat> =
  Gt<K, J> extends true ? Vs[Minus<K, [...J, 0]>["length"]] : BVar<[...D, ...Minus<J, K>]>;

/** Abstract: replace local Id with bvar D (the inverse of Inst). */
export type Abstract<E, Id extends number, D extends Nat = []> =
  H<E> extends false ? E : AbstractK<G<E, "e">, E, Id, D>;
type AbstractK<K, E, Id extends number, D extends Nat> =
  K extends "local" ? (G<E, "id"> extends Id ? BVar<D> : E) :
  K extends "app" ? App<Abstract<G<E, "f">, Id, D>, Abstract<G<E, "a">, Id, D>> :
  K extends "lam" ? Lam<Abstract<G<E, "t">, Id, D>, Abstract<G<E, "b">, Id, [...D, 0]>> :
  K extends "pi" ? Pi<Abstract<G<E, "t">, Id, D>, Abstract<G<E, "b">, Id, [...D, 0]>> :
  K extends "let" ? Let<Abstract<G<E, "t">, Id, D>, Abstract<G<E, "v">, Id, D>, Abstract<G<E, "b">, Id, [...D, 0]>> :
  K extends "proj" ? (G<E, "s"> extends infer S extends string ? G<E, "i"> extends infer I extends number ? Proj<S, I, Abstract<G<E, "x">, Id, D>> : E : E) :
  E;

/** Does bvar D occur loose in E? */
export type HasVar<E, D extends Nat = []> =
  ClosedAbove<E, D> extends true ? false : HasVarK<G<E, "e">, E, D>;
type HasVarK<K, E, D extends Nat> =
  K extends "var" ? (G<E, "i"> extends infer I extends Nat ? (I["length"] extends D["length"] ? true : false) : true) :
  K extends "app" ? (HasVar<G<E, "f">, D> extends true ? true : HasVar<G<E, "a">, D>) :
  K extends "lam" | "pi" ? (HasVar<G<E, "t">, D> extends true ? true : HasVar<G<E, "b">, [...D, 0]>) :
  K extends "let" ? (HasVar<G<E, "t">, D> extends true ? true : HasVar<G<E, "v">, D> extends true ? true : HasVar<G<E, "b">, [...D, 0]>) :
  K extends "proj" ? HasVar<G<E, "x">, D> :
  false;

// ---------------------------------------------------------------------------
// Instantiate universe level params.

/** Instantiate universe params Ps := Ls. With no params it is the identity (no traversal). */
export type InstLevels<E, Ps, Ls> = Ps extends [] ? E : SubstLevels<E, LMap<Ps, Ls>>;

type SubstLevels<E, M> = SubstLevelsK<G<E, "e">, E, M>;
type SubstLevelsK<K, E, M> =
  K extends "sort" ? Sort<SubstLevel<G<E, "l">, M>> :
  K extends "const" ? (G<E, "n"> extends infer N extends string ? Const<N, SubstLs<G<E, "ls">, M>> : E) :
  K extends "app" ? App<SubstLevels<G<E, "f">, M>, SubstLevels<G<E, "a">, M>> :
  K extends "lam" ? Lam<SubstLevels<G<E, "t">, M>, SubstLevels<G<E, "b">, M>> :
  K extends "pi" ? Pi<SubstLevels<G<E, "t">, M>, SubstLevels<G<E, "b">, M>> :
  K extends "let" ? Let<SubstLevels<G<E, "t">, M>, SubstLevels<G<E, "v">, M>, SubstLevels<G<E, "b">, M>> :
  K extends "proj" ? (G<E, "s"> extends infer S extends string ? G<E, "i"> extends infer I extends number ? Proj<S, I, SubstLevels<G<E, "x">, M>> : E : E) :
  E;

type SubstLs<Ls, M> = Ls extends [infer L, ...infer Rest] ? [SubstLevel<L, M>, ...SubstLs<Rest, M>] : [];

// ---------------------------------------------------------------------------
// Structural equality. Never use deep `[A] extends [B]` on terms: TS's
// assignability check gives up on deeply nested types and may answer "related".

export type Same<A, B> = SameT<A, B, G<A, "e">>;
type SameT<A, B, K> = Single<K> extends true ? (LitEq<K, G<B, "e">> extends true ? SameK<K, A, B> : false) : false;
type Single<K> = [K] extends [never] ? false : [K] extends [string] ? (string extends K ? false : true) : false;

// Tags agree; compare fields (dispatch on the tag literal; fields by indexed access).
type SameK<K, A, B> =
  K extends "app" ? (IsTrue<Same<G<A, "f">, G<B, "f">>> extends true ? Same<G<A, "a">, G<B, "a">> : false) :
  K extends "var" ? NatEq<G<A, "i">, G<B, "i">> :
  K extends "const" ? (IsTrue<LitEq<G<A, "n">, G<B, "n">>> extends true ? LvlsSame<G<A, "ls">, G<B, "ls">> : false) :
  K extends "lam" | "pi" ? (IsTrue<Same<G<A, "t">, G<B, "t">>> extends true ? Same<G<A, "b">, G<B, "b">> : false) :
  K extends "sort" ? LvlSame<G<A, "l">, G<B, "l">> :
  K extends "local" ? LitEq<G<A, "id">, G<B, "id">> :
  K extends "let" ?
    (IsTrue<Same<G<A, "t">, G<B, "t">>> extends true ? (IsTrue<Same<G<A, "v">, G<B, "v">>> extends true ? Same<G<A, "b">, G<B, "b">> : false) : false) :
  K extends "proj" ?
    (IsTrue<LitEq<G<A, "s">, G<B, "s">>> extends true ? (IsTrue<LitEq<G<A, "i">, G<B, "i">>> extends true ? Same<G<A, "x">, G<B, "x">> : false) : false) :
  K extends "nat" | "str" ? LitEq<G<A, "v">, G<B, "v">> :
  false;

export type LitEq<X, Y> = [X] extends [Y] ? ([Y] extends [X] ? true : false) : false;
type NatEq<X, Y> = X extends unknown[] ? (Y extends unknown[] ? LitEq<X["length"], Y["length"]> : false) : false;

type LvlSame<A, B> =
  A extends { l: "zero" } ? (B extends { l: "zero" } ? true : false) :
  A extends { l: "param"; n: infer N } ? (B extends { l: "param"; n: infer M } ? LitEq<N, M> : false) :
  A extends { l: "succ"; a: infer X } ? (B extends { l: "succ"; a: infer Y } ? LvlSame<X, Y> : false) :
  A extends { l: infer K extends "max" | "imax"; a: infer X1; b: infer Y1 } ?
    (B extends { l: K; a: infer X2; b: infer Y2 } ? (IsTrue<LvlSame<X1, X2>> extends true ? LvlSame<Y1, Y2> : false) : false) :
  false;

export type LvlsSame<A, B> =
  A extends [infer X, ...infer R1] ? (B extends [infer Y, ...infer R2] ? (IsTrue<LvlSame<X, Y>> extends true ? LvlsSame<R1, R2> : false) : false) :
  B extends [] ? true : false;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
