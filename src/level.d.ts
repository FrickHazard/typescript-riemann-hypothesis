// Universe levels and a complete decision procedure for level (in)equality.
//
// Algorithm for `A <= B` (for all assignments of the level params):
//   1. Simplify both sides so `imax` only appears as `imax(x, param)`.
//   2. If some `imax(x, p)` remains, case-split on p = 0 and p = succ p
//      (re-using the name is sound: p ranges over all naturals). Both must hold.
//   3. Without imax, each side is a max of terms `p + k` or constants `k`.
//      `A <= B` iff every term of A is covered by a term of B:
//        - `p + k` needs some `p + j` in B with j >= k
//        - constant `k` needs any term in B with offset >= k

import type { IsTrue } from "./wf";
import type { Nat, Geq } from "./nat";

export type LZero = { l: "zero" };
export type LSucc<A> = { l: "succ"; a: A };
export type LMax<A, B> = { l: "max"; a: A; b: B };
export type LIMax<A, B> = { l: "imax"; a: A; b: B };
export type LParam<N extends string> = { l: "param"; n: N };

export type Level =
  | LZero
  | { l: "succ"; a: Level }
  | { l: "max"; a: Level; b: Level }
  | { l: "imax"; a: Level; b: Level }
  | { l: "param"; n: string };

/** Numeric level literal: L<2> = succ (succ zero). */
export type LNum<N extends number, Acc extends Nat = [], R = LZero> =
  Acc["length"] extends N ? R : LNum<N, [...Acc, 0], LSucc<R>>;

// ---------------------------------------------------------------------------
// Simplification

type Simp<L> =
  L extends { l: "succ"; a: infer A } ? { l: "succ"; a: Simp<A> } :
  L extends { l: "max"; a: infer A; b: infer B } ? { l: "max"; a: Simp<A>; b: Simp<B> } :
  L extends { l: "imax"; a: infer A; b: infer B } ? SimpIMax<Simp<A>, Simp<B>> :
  L;

// A, B already simplified.
type SimpIMax<A, B> =
  B extends { l: "zero" } ? B :
  B extends { l: "succ" } ? { l: "max"; a: A; b: B } :
  B extends { l: "max"; a: infer C; b: infer D } ? { l: "max"; a: SimpIMax<A, C>; b: SimpIMax<A, D> } :
  // B = imax(C, p) with p a param: imax(A, imax(C, p)) = imax(max(A, C), p)
  B extends { l: "imax"; a: infer C; b: infer D } ? { l: "imax"; a: { l: "max"; a: A; b: C }; b: D } :
  { l: "imax"; a: A; b: B };

// ---------------------------------------------------------------------------
// Case splitting on params under imax

type FindIMax<L> =
  L extends { l: "imax"; b: { n: infer P } } ? P :
  L extends { l: "succ"; a: infer A } ? FindIMax<A> :
  L extends { l: "max"; a: infer A; b: infer B } ? Or<FindIMax<A>, FindIMax<B>> :
  never;

type Or<X, Y> = [X] extends [never] ? Y : X;

type SubstParam<L, P, V> =
  L extends { l: "param"; n: P } ? V :
  L extends { l: "succ"; a: infer A } ? { l: "succ"; a: SubstParam<A, P, V> } :
  L extends { l: infer T extends "max" | "imax"; a: infer A; b: infer B } ?
    { l: T; a: SubstParam<A, P, V>; b: SubstParam<B, P, V> } :
  L;

// ---------------------------------------------------------------------------
// imax-free comparison

// The terms of an imax-free level, deduplicated: at most one entry per param (and one
// constant, P = null: not a string, so no param name can pose as it), carrying the largest offset. Dominated terms never matter for
// coverage (a term is covered whenever the larger one with the same param is), and
// levels are DAGs: flattening a shared max-tree without deduplication grows
// exponentially. Terms<A, K> of a shared A is evaluated once (tsc caches by arguments).
type Terms<L, K extends Nat = []> =
  L extends { l: "zero" } ? [[null, K]] :
  L extends { l: "param"; n: infer P } ? [[P, K]] :
  L extends { l: "succ"; a: infer A } ? Terms<A, [...K, 0]> :
  L extends { l: "max"; a: infer A; b: infer B } ? MergeTerms<Terms<A, K>, Terms<B, K>> :
  never;

type MergeTerms<Xs, Ys> =
  Xs extends [[infer P, infer K extends Nat], ...infer R] ? MergeTerms<R, InsTerm<Ys, P, K>> : Ys;

type InsTerm<Ts, P, K extends Nat> =
  Ts extends [[infer Q, infer J extends Nat], ...infer R] ?
    ([Q] extends [P] ? ([P] extends [Q] ? true : false) : false) extends true ?
      [[P, IsTrue<Geq<J, K>> extends true ? J : K], ...R] :
      [[Q, J], ...InsTerm<R, P, K>] :
  [[P, K]];

type Covers<T, B> =
  T extends [null, infer K extends Nat] ? (B extends [any, infer J extends Nat] ? Geq<J, K> : false) :
  T extends [infer P, infer K extends Nat] ? (B extends [P, infer J extends Nat] ? Geq<J, K> : false) :
  false;

type Covered<T, Bs> =
  T extends [null, []] ? true :
  Bs extends [infer B, ...infer Rest] ? (IsTrue<Covers<T, B>> extends true ? true : Covered<T, Rest>) :
  false;

type AllCovered<As, Bs> =
  As extends [infer T, ...infer Rest] ? (IsTrue<Covered<T, Bs>> extends true ? AllCovered<Rest, Bs> : false) :
  true;

// ---------------------------------------------------------------------------

// A, B simplified.
type LeqS<A, B> =
  Or<FindIMax<A>, FindIMax<B>> extends infer P ?
    [P] extends [never] ? AllCovered<Terms<A>, Terms<B>> :
    IsTrue<LeqS<Simp<SubstParam<A, P, LZero>>, Simp<SubstParam<B, P, LZero>>>> extends true ?
      LeqS<Simp<SubstParam<A, P, LSucc<LParam<P & string>>>>, Simp<SubstParam<B, P, LSucc<LParam<P & string>>>>> :
      false
  : never;

export type LevelLeq<A, B> = LeqS<Simp<A>, Simp<B>>;

export type LevelEq<A, B> =
  IsTrue<LevelLeq<A, B>> extends true ? LevelLeq<B, A> : false;

export type IsZeroLevel<L> = LevelLeq<L, LZero>;

// ---------------------------------------------------------------------------
// Level parameter substitution and scope checking

/** Build {name: level} from parallel tuples. */
export type LMap<Ps, Ls, M = {}> =
  Ps extends [infer P extends string, ...infer PR] ?
    Ls extends [infer L, ...infer LR] ? LMap<PR, LR, M & { [K in P]: L }> : M
  : M;

// By field access, not object patterns (L extends { l: "succ"; a: infer A }): tsc
// instantiates a pattern while inferring, and those instances (holding the unresolved infer
// variable) ended up inside substituted levels; an object type with a type variable in it
// counts as possibly generic, and so does every term containing it, which tsc then
// re-instantiates whenever it passes through a kernel function (most of the time of
// unfolding-heavy proofs). The results hold resolved sub-levels (infer), not
// SubstLevel<A, M>, for the same reason (M is an intersection with mapped types).
type LF<L, K extends string> = K extends keyof L ? L[K] : never;
export type SubstLevel<L, M> =
  "l" extends keyof L ? LF<L, "l"> extends infer T ?
    T extends "param" ? (LF<L, "n"> extends infer N ? (N extends keyof M ? M[N] : L) : never) :
    T extends "succ" ? (SubstLevel<LF<L, "a">, M> extends infer SA ? { l: "succ"; a: SA } : never) :
    T extends "max" | "imax" ?
      (SubstLevel<LF<L, "a">, M> extends infer SA ? SubstLevel<LF<L, "b">, M> extends infer SB ? { l: T; a: SA; b: SB } : never : never) :
    L
  : never : L;

/** Every param in L appears in Us. */
export type LevelInScope<Us extends string[], L> =
  L extends { l: "param"; n: infer N } ? (N extends Us[number] ? true : false) :
  L extends { l: "succ"; a: infer A } ? LevelInScope<Us, A> :
  L extends { l: "max" | "imax"; a: infer A; b: infer B } ?
    (IsTrue<LevelInScope<Us, A>> extends true ? LevelInScope<Us, B> : false) :
  true;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
