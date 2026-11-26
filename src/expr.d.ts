// Expressions, following nano-lean's `term/expr.rs`:
//   - bound variables are de Bruijn indices (unary Nat tuples, we need arithmetic on them)
//   - a free variable (`local`) carries its own type, so inference needs no context
//   - substituted values are always closed (no loose bvars), so they never need lifting

import type { IsTrue } from "./wf";
import type { Nat, ToNat, Pred } from "./nat";
import type { LMap, SubstLevel } from "./level";

// Every node carries two cached facts, computed lazily by these constructors (so by the
// kernel's own types, never by the generator), as Lean's kernel caches them in `Expr.data`:
//   r: loose bound-variable range, as a unary Nat: every loose bvar index is < r
//   h: does the term contain a free local?
// Substitution, abstraction and occurrence checks return a subterm untouched when these
// show nothing in it can change. A node without them is treated as "anything may occur".
export type BVar<I extends Nat> = { e: "var"; i: I; r: [...I, 0]; h: false };
export type Local<Id extends number, T> = { e: "local"; id: Id; t: T; r: []; h: true };
export type Sort<L> = { e: "sort"; l: L; r: []; h: false };
export type Const<N extends string, Ls extends unknown[] = []> = { e: "const"; n: N; ls: Ls; r: []; h: false };
export type App<F, A> = { e: "app"; f: F; a: A; r: Max<R<F>, R<A>>; h: Or<H<F>, H<A>> };
export type Lam<T, B> = { e: "lam"; t: T; b: B; r: Max<R<T>, Pred<R<B>>>; h: Or<H<T>, H<B>> };
export type Pi<T, B> = { e: "pi"; t: T; b: B; r: Max<R<T>, Pred<R<B>>>; h: Or<H<T>, H<B>> };
export type Let<T, V, B> = { e: "let"; t: T; v: V; b: B; r: Max<Max<R<T>, R<V>>, Pred<R<B>>>; h: Or<Or<H<T>, H<V>>, H<B>> };
/** Projection of field I out of X, whose type is the structure S. */
export type Proj<S extends string, I extends number, X> = { e: "proj"; s: S; i: I; x: X; r: R<X>; h: H<X> };
/** Nat literal, canonical decimal string. */
export type NatLit<V extends string> = { e: "nat"; v: V; r: []; h: false };
export type StrLit<V extends string> = { e: "str"; v: V; r: []; h: false };

/** Cached loose-bvar range of a node; unknown nodes get a range no depth reaches. */
export type R<X> = X extends { r: infer Q extends Nat } ? Q : Unbounded;
type H<X> = X extends { h: false } ? false : true;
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
  ClosedAbove<E, D> extends true ? E :
  E extends { e: "var"; i: infer I extends Nat } ?
    I extends D ? V :
    I extends [...D, 0, ...0[]] ? BVar<Pred<I>> :
    E :
  E extends { e: "app"; f: infer F; a: infer A } ? App<Inst<F, V, D>, Inst<A, V, D>> :
  E extends { e: "lam"; t: infer T; b: infer Bd } ? Lam<Inst<T, V, D>, Inst<Bd, V, [...D, 0]>> :
  E extends { e: "pi"; t: infer T; b: infer Bd } ? Pi<Inst<T, V, D>, Inst<Bd, V, [...D, 0]>> :
  E extends { e: "let"; t: infer T; v: infer W; b: infer Bd } ? Let<Inst<T, V, D>, Inst<W, V, D>, Inst<Bd, V, [...D, 0]>> :
  E extends { e: "proj"; s: infer S extends string; i: infer I extends number; x: infer X } ? Proj<S, I, Inst<X, V, D>> :
  E;

/**
 * Simultaneous instantiation (Lean's `instantiate` with an array): at depth D, bvar D+j
 * becomes Vs[j] for j < K, and bvars above shift down by K (K is Vs's length, unary).
 * Values are closed. One traversal instead of one per value, as in multi-argument beta.
 */
export type InstMany<E, Vs extends unknown[], K extends Nat, D extends Nat = []> =
  ClosedAbove<E, D> extends true ? E :
  E extends { e: infer Tag } ? InstManyK<E, Vs, K, D, Tag> : E;

type InstManyK<E, Vs extends unknown[], K extends Nat, D extends Nat, Tag> =
  Tag extends "var" ?
    (E extends { i: infer I extends Nat } ?
      I extends [...D, ...infer J extends Nat] ?
        (J extends [...K, ...infer Rest extends Nat] ? BVar<[...D, ...Rest]> : Vs[J["length"]]) :
      E : E) :
  Tag extends "app" ? (E extends { f: infer F; a: infer A } ? App<InstMany<F, Vs, K, D>, InstMany<A, Vs, K, D>> : E) :
  Tag extends "lam" ? (E extends { t: infer T; b: infer Bd } ? Lam<InstMany<T, Vs, K, D>, InstMany<Bd, Vs, K, [...D, 0]>> : E) :
  Tag extends "pi" ? (E extends { t: infer T; b: infer Bd } ? Pi<InstMany<T, Vs, K, D>, InstMany<Bd, Vs, K, [...D, 0]>> : E) :
  Tag extends "let" ?
    (E extends { t: infer T; v: infer W; b: infer Bd } ?
      Let<InstMany<T, Vs, K, D>, InstMany<W, Vs, K, D>, InstMany<Bd, Vs, K, [...D, 0]>> : E) :
  Tag extends "proj" ?
    (E extends { s: infer S extends string; i: infer I extends number; x: infer X } ? Proj<S, I, InstMany<X, Vs, K, D>> : E) :
  E;

/** Abstract: replace local Id with bvar D (the inverse of Inst). */
export type Abstract<E, Id extends number, D extends Nat = []> =
  E extends { h: false } ? E :
  E extends { e: "local"; id: Id } ? BVar<D> :
  E extends { e: "app"; f: infer G; a: infer A } ? App<Abstract<G, Id, D>, Abstract<A, Id, D>> :
  E extends { e: "lam"; t: infer T; b: infer Bd } ? Lam<Abstract<T, Id, D>, Abstract<Bd, Id, [...D, 0]>> :
  E extends { e: "pi"; t: infer T; b: infer Bd } ? Pi<Abstract<T, Id, D>, Abstract<Bd, Id, [...D, 0]>> :
  E extends { e: "let"; t: infer T; v: infer W; b: infer Bd } ? Let<Abstract<T, Id, D>, Abstract<W, Id, D>, Abstract<Bd, Id, [...D, 0]>> :
  E extends { e: "proj"; s: infer S extends string; i: infer I extends number; x: infer X } ? Proj<S, I, Abstract<X, Id, D>> :
  E;

/** Does bvar D occur loose in E? */
export type HasVar<E, D extends Nat = []> =
  ClosedAbove<E, D> extends true ? false :
  E extends { e: "var"; i: infer I extends Nat } ? (I["length"] extends D["length"] ? true : false) :
  E extends { e: "app"; f: infer F; a: infer A } ? (HasVar<F, D> extends true ? true : HasVar<A, D>) :
  E extends { e: "lam" | "pi"; t: infer T; b: infer Bd } ? (HasVar<T, D> extends true ? true : HasVar<Bd, [...D, 0]>) :
  E extends { e: "let"; t: infer T; v: infer W; b: infer Bd } ?
    (HasVar<T, D> extends true ? true : HasVar<W, D> extends true ? true : HasVar<Bd, [...D, 0]>) :
  E extends { e: "proj"; x: infer X } ? HasVar<X, D> :
  false;

// ---------------------------------------------------------------------------
// Instantiate universe level params.

/** Instantiate universe params Ps := Ls. With no params it is the identity (no traversal). */
export type InstLevels<E, Ps, Ls> = Ps extends [] ? E : SubstLevels<E, LMap<Ps, Ls>>;

type SubstLevels<E, M> =
  E extends { e: "sort"; l: infer L } ? Sort<SubstLevel<L, M>> :
  E extends { e: "const"; n: infer N extends string; ls: infer Ls } ? Const<N, SubstLs<Ls, M>> :
  E extends { e: "app"; f: infer F; a: infer A } ? App<SubstLevels<F, M>, SubstLevels<A, M>> :
  E extends { e: "lam"; t: infer T; b: infer Bd } ? Lam<SubstLevels<T, M>, SubstLevels<Bd, M>> :
  E extends { e: "pi"; t: infer T; b: infer Bd } ? Pi<SubstLevels<T, M>, SubstLevels<Bd, M>> :
  E extends { e: "let"; t: infer T; v: infer W; b: infer Bd } ? Let<SubstLevels<T, M>, SubstLevels<W, M>, SubstLevels<Bd, M>> :
  E extends { e: "proj"; s: infer S extends string; i: infer I extends number; x: infer X } ? Proj<S, I, SubstLevels<X, M>> :
  E;

type SubstLs<Ls, M> = Ls extends [infer L, ...infer Rest] ? [SubstLevel<L, M>, ...SubstLs<Rest, M>] : [];

// ---------------------------------------------------------------------------
// Structural equality. Never use deep `[A] extends [B]` on terms: TS's
// assignability check gives up on deeply nested types and may answer "related".

export type Same<A, B> =
  A extends { e: infer K } ? (B extends { e: K } ? SameK<K, A, B> : false) : false;

// Tags agree; compare fields (dispatch on the tag literal, one structural match per side).
type SameK<K, A, B> =
  K extends "app" ?
    (A extends { f: infer F1; a: infer A1 } ? B extends { f: infer F2; a: infer A2 } ?
      (IsTrue<Same<F1, F2>> extends true ? Same<A1, A2> : false) : false : false) :
  K extends "var" ? (A extends { i: infer I } ? B extends { i: infer J } ? NatEq<I, J> : false : false) :
  K extends "const" ?
    (A extends { n: infer N1; ls: infer L1 } ? B extends { n: infer N2; ls: infer L2 } ?
      (IsTrue<LitEq<N1, N2>> extends true ? LvlsSame<L1, L2> : false) : false : false) :
  K extends "lam" | "pi" ?
    (A extends { t: infer T1; b: infer B1 } ? B extends { t: infer T2; b: infer B2 } ?
      (IsTrue<Same<T1, T2>> extends true ? Same<B1, B2> : false) : false : false) :
  K extends "sort" ? (A extends { l: infer L1 } ? B extends { l: infer L2 } ? LvlSame<L1, L2> : false : false) :
  K extends "local" ? (A extends { id: infer I } ? B extends { id: infer J } ? LitEq<I, J> : false : false) :
  K extends "let" ?
    (A extends { t: infer T1; v: infer V1; b: infer B1 } ? B extends { t: infer T2; v: infer V2; b: infer B2 } ?
      (IsTrue<Same<T1, T2>> extends true ? (IsTrue<Same<V1, V2>> extends true ? Same<B1, B2> : false) : false) : false : false) :
  K extends "proj" ?
    (A extends { s: infer S1; i: infer I1; x: infer X1 } ? B extends { s: infer S2; i: infer I2; x: infer X2 } ?
      (IsTrue<LitEq<S1, S2>> extends true ? (IsTrue<LitEq<I1, I2>> extends true ? Same<X1, X2> : false) : false) : false : false) :
  K extends "nat" | "str" ? (A extends { v: infer V1 } ? B extends { v: infer V2 } ? LitEq<V1, V2> : false : false) :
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
