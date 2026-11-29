// The global lib for every check (tsconfigs set noLib and load this file instead of
// lib.esnext). The kernel needs only arrays/tuples, Exclude and Record, plus the global
// interfaces tsc requires to exist.
//
// Why: tsc resolves a tuple's members (on T["length"], T[N], T extends unknown[]) together
// with those of its base type Array<E1 | E2 | ...>, instantiated anew for every distinct
// tuple of terms (argument spines, value lists): with lib.esnext's ~50 Array members, that
// was ~30% of the live heap of a typical check (MinorBasis 50:55: 3.04 GB -> 2.12 GB after
// full GC with this file). The kernel never uses an array method, only length and indexing.
interface Array<T> { length: number; [n: number]: T; }
interface ReadonlyArray<T> { readonly length: number; readonly [n: number]: T; }
interface Boolean {}
interface Function {}
interface CallableFunction {}
interface NewableFunction {}
interface IArguments {}
interface Number {}
interface Object {}
interface RegExp {}
interface String {}
type Exclude<T, U> = T extends U ? never : T;
type Record<K extends keyof any, T> = { [P in K]: T };
