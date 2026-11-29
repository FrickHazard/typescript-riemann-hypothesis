// Tuple and application-spine helpers.

import type { ToNat } from "./nat";
import type { App, G } from "./expr";

export type Head<E> = G<E, "e"> extends "app" ? Head<G<E, "f">> : E;

/** Arguments of an application spine, in order. */
export type Args<E> =
  G<E, "e"> extends "app" ? [...Args<G<E, "f">>, G<E, "a">] : [];
// No accumulator: Args of a spine's prefix (its function part) is cached per node and
// reused, so the arguments of f a1 .. an and of f a1 .. a(n-1) share the work.

// Tuple operations in one step each, not one element per recursion step: slicing a tuple
// element by element re-creates the rest at every step (quadratic; ~7 ms for a Drop of 35
// out of 40). Application spines of structure constructors have dozens of arguments.

/** A tuple of N unknowns (cached per N): a fixed-length pattern for variadic matching. */
export type Fixed<N extends number, Acc extends unknown[] = []> = Acc["length"] extends N ? Acc : Fixed<N, [...Acc, unknown]>;

/** f a1 .. an, indexing the arguments. */
export type MkApps<F, As, I extends 0[] = []> = As extends unknown[] ? MkAppsK<F, As, I> : F;
// (The recursion one conditional deep: tsc walks every enclosing conditional per step.)
type MkAppsK<F, As extends unknown[], I extends 0[]> =
  I["length"] extends As["length"] ? F : MkAppsK<App<F, As[I["length"]]>, As, [...I, 0]>;

/** F applied to As[I..End) (or to the end of As if it is shorter), without slicing As: a Take
 * or Drop builds a new tuple per call, through an `infer` (which clears every active
 * instantiation cache). */
export type MkAppsSlice<F, As extends unknown[], I extends 0[], End extends number> =
  I["length"] extends End ? F : I["length"] extends As["length"] ? F : MkAppsSlice<App<F, As[I["length"]]>, As, [...I, 0], End>;

/** The first N elements (all of T if it is shorter). */
export type Take<T extends unknown[], N extends number> =
  NGeq<T["length"], N> extends true ? TakeK<T, Fixed<N>> : T;
type TakeK<T extends unknown[], X extends unknown[]> = { [K in keyof X]: T[K & keyof T] } extends infer R extends unknown[] ? R : never;

/** T without its first N elements ([] if it is shorter). */
export type Drop<T extends unknown[], N extends number> = T extends [...Fixed<N>, ...infer R] ? R : [];

/** Element at index N, or null if out of range. */
export type At<T extends unknown[], N extends number> = `${N}` extends keyof T ? T[N & keyof T] : null;

export type NAdd<A extends number, B extends number> = [...ToNat<A>, ...ToNat<B>]["length"] & number;

/** A - B, or 0 when A < B. */
export type NSub<A extends number, B extends number> =
  ToNat<A> extends [...ToNat<B>, ...infer R] ? R["length"] : 0;

export type NGeq<A extends number, B extends number> = ToNat<A> extends [...ToNat<B>, ...0[]] ? true : false;

export type TakeLast<T extends unknown[], N extends number> = Drop<T, NSub<T["length"], N>>;

/** [0, 1, ..., N-1] */
export type Range<N extends number, Acc extends number[] = []> =
  Acc["length"] extends N ? Acc : Range<N, [...Acc, Acc["length"]]>;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
