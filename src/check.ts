// Declaration checking, after nano-lean `checker/mod.rs` (`check_in`).
//
// Inductive declarations are validated in src/inductive.ts (positivity, universes, the
// recursor regenerated and compared, rules included); mutual and nested inductives are
// rejected. Quot declarations are not yet compared against their expected shapes
// (`checker/quot.rs`).

import type { Decl } from "./decl";
import type { Err, Infer, CheckType, IsProp } from "./infer";
import type { Defeq } from "./defeq";
import type { CheckInduct, CheckCtor, CheckRec } from "./inductive";

type Distinct<Ps> =
  Ps extends [infer P, ...infer R] ? (P extends R[number] ? false : Distinct<R>) : true;

export type CheckDecl<Env, D extends Decl> =
  D["name"] extends keyof Env ? Err<"already declared", D["name"]> :
  Distinct<D["lparams"]> extends false ? Err<"duplicate universe parameter", D["lparams"]> :
  { env: Env; us: D["lparams"] } extends infer S extends { env: Env; us: string[] } ?
    CheckType<S, [], D["type"]> extends infer R ?
      R extends Err ? R :
      D extends { kind: "axiom" | "quot" } ? true :
      D extends { kind: "induct" } ? CheckInduct<S, D> :
      D extends { kind: "ctor" } ? CheckCtor<S, D> :
      D extends { kind: "rec" } ? CheckRec<S, D> :
      D extends { kind: "defn" | "opaque"; value: infer V } ? CheckValue<S, V, D["type"]> :
      D extends { kind: "thm"; value: infer V } ?
        (IsProp<S, [], D["type"]> extends true ? CheckValue<S, V, D["type"]> :
          Err<"theorem type is not a proposition", D["name"]>) :
      Err<"unknown declaration kind", D["kind"]>
    : never
  : never;

type CheckValue<S extends { env: any; us: string[]; limit?: number }, V, T> =
  Infer<S, [], V, false> extends infer VT ?
    VT extends Err ? VT :
    Defeq<S, [], VT, T> extends true ? true :
    Err<"declaration type mismatch", { expected: T; got: VT }>
  : never;

/** Check declarations in order; each may only refer to earlier ones. */
export type CheckEnv<Ds extends Decl[], Env = {}> =
  Ds extends [infer D extends Decl, ...infer Rest extends Decl[]] ?
    CheckDecl<Env, D> extends infer R ?
      R extends true ? CheckEnv<Rest, Env & { [K in D["name"]]: D }> :
      { failedAt: D["name"]; error: R }
    : never
  : true;

/** The environment built from already-checked declarations (for tests / reuse). */
export type EnvOf<Ds extends Decl[], Env = {}> =
  Ds extends [infer D extends Decl, ...infer Rest extends Decl[]] ? EnvOf<Rest, Env & { [K in D["name"]]: D }> : Env;

/** Assert a declaration checked: `Verified<CheckDecl<Env, D>>` errors with the kernel's message otherwise. */
export type Verified<R extends true> = R;

/** One object type with the same properties: property lookup without scanning an intersection. */
export type Flat<E> = { [K in keyof E]: E[K] };

/** A declaration tagged with its global position, for `CheckDeclAt` environments. */
export type Idx<D, I extends number> = D & { idx: I };

/**
 * Check declaration D (at global position I) against an environment that may also hold
 * D itself and later declarations: lookups only see entries with a smaller `idx`.
 * The environment is built by the batch generator from distinct names.
 */
export type CheckDeclAt<Env, D extends Decl, I extends number> =
  Distinct<D["lparams"]> extends false ? Err<"duplicate universe parameter", D["lparams"]> :
  { env: Env; us: D["lparams"]; limit: I } extends infer S extends { env: Env; us: string[]; limit: I } ?
    CheckType<S, [], D["type"]> extends infer R ?
      R extends Err ? R :
      D extends { kind: "axiom" | "quot" } ? true :
      D extends { kind: "induct" } ? CheckInduct<S, D> :
      D extends { kind: "ctor" } ? CheckCtor<S, D> :
      D extends { kind: "rec" } ? CheckRec<S, D> :
      D extends { kind: "defn" | "opaque"; value: infer V } ? CheckValue<S, V, D["type"]> :
      D extends { kind: "thm"; value: infer V } ?
        (IsProp<S, [], D["type"]> extends true ? CheckValue<S, V, D["type"]> :
          Err<"theorem type is not a proposition", D["name"]>) :
      Err<"unknown declaration kind", D["kind"]>
    : never
  : never;
