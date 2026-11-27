// Declaration checking, after nano-lean `checker/mod.rs` (`check_in`).
//
// Inductive declarations are validated in src/inductive.d.ts (positivity, universes, the
// recursor regenerated and compared, rules included), including mutual and nested blocks.
// Quot declarations must have exactly their builtin types (src/quot.d.ts); reserved
// primitives (Nat, Bool, String, the accelerated Nat operations) their kinds, types and
// constructors (src/prim.d.ts).

import type { Decl, AsAxiom } from "./decl";
import type { Err, Infer, CheckType, IsProp } from "./infer";
import type { Defeq } from "./defeq";
import type { CheckInduct, CheckCtor, CheckRec } from "./inductive";
import type { CheckQuot } from "./quot";
import type { Same } from "./expr";
import type { CheckPrim } from "./prim";
import type { WFDecl, Ident, IsTrue } from "./wf";


/**
 * The result of a check, exactly: `true` only if the kernel computed exactly true. A
 * `never` (which tsc would let satisfy any constraint), `any` or a union is a failure.
 */
export type Verdict<R> =
  IsTrue<R> extends true ? true :
  [R] extends [never] ? Err<"kernel computed never"> :
  0 extends 1 & R ? Err<"kernel computed any"> :
  R extends Err ? R : Err<"not exactly true", R>;

// Input that is not built from the kernel's constructors (src/wf.d.ts) is rejected first,
// in a conditional's branch, so the checks below never even run on it (a type argument
// would be evaluated eagerly).
export type CheckDecl<Env, D extends Decl> = Verdict<
  WFDecl<D> extends infer W ? IsTrue<W> extends false ? Err<"ill-formed declaration", W> :
  D["name"] extends keyof Env ? Err<"already declared", D["name"]> :
  { env: Env; us: D["lparams"] } extends infer S extends { env: Env; us: string[] } ? CheckBody<S, D> : never
  : never>;

// The declaration's type is a type, then the kind's own checks.
type CheckBody<S extends { env: any; us: string[]; limit?: number }, D extends Decl> =
  CheckType<S, [], D["type"]> extends infer R ?
    R extends Err ? R :
    CheckPrim<S, D> extends infer PR ? PR extends Err ? PR :
    D extends { kind: "axiom" } ? true :
    D extends { kind: "quot" } ? CheckQuot<S, D> :
    D extends { kind: "induct" } ? CheckInduct<S, D> :
    D extends { kind: "ctor" } ? CheckCtor<S, D> :
    D extends { kind: "rec" } ? CheckRec<S, D> :
    D extends { kind: "defn" | "opaque"; value: infer V } ? CheckValue<S, V, D["type"]> :
    D extends { kind: "thm"; value: infer V } ?
      (IsTrue<IsProp<S, [], D["type"]>> extends true ? CheckValue<S, V, D["type"]> :
        Err<"theorem type is not a proposition", D["name"]>) :
    Err<"unknown declaration kind", D["kind"]>
    : never
  : never;

type CheckValue<S extends { env: any; us: string[]; limit?: number }, V, T> =
  Infer<S, [], V, false> extends infer VT ?
    VT extends Err ? VT :
    IsTrue<Defeq<S, [], VT, T>> extends true ? true :
    Err<"declaration type mismatch", { expected: T; got: VT }>
  : never;

/** Check declarations in order; each may only refer to earlier ones. */
export type CheckEnv<Ds extends Decl[], Env = {}> =
  Ds extends [infer D extends Decl, ...infer Rest extends Decl[]] ?
    CheckDecl<Env, D> extends infer R ?
      IsTrue<R> extends true ? CheckEnv<Rest, Env & { [K in D["name"]]: D }> :
      { failedAt: D["name"]; error: R }
    : never
  : true;

/** The environment built from already-checked declarations (for tests / reuse). */
export type EnvOf<Ds extends Decl[], Env = {}> =
  Ds extends [infer D extends Decl, ...infer Rest extends Decl[]] ? EnvOf<Rest, Env & { [K in D["name"]]: D }> : Env;

/** Assert a declaration checked: `Verified<CheckDecl<Env, D>>` errors with the kernel's message otherwise. */
export type Verified<R extends true> = R;


/**
 * The interface (X.api.ts) entry of a declaration is exactly what importers may assume:
 * the declaration itself, or for a theorem the axiom with its statement (AsAxiom).
 * Checked in the module's own check, so importers trust no generator for it.
 */
export type ApiMatches<A, D> =
  IsTrue<WFDecl<A>> extends true ?
    (IsTrue<DeclSame<A, AsAxiom<D>>> extends true ? true : { err: "interface entry differs from the declaration"; data: D extends { name: infer N } ? N : D })
  : { err: "interface entry is not well formed"; data: D extends { name: infer N } ? N : D };

// Field by field: terms (type, value, recursor rule right-hand sides) with the kernel's
// structural Same (tsc's own identity check recurses through the whole term, and overflows
// on deep ones: the interface and module files declare their nodes separately), everything
// else (literals, tuples of literals) with type identity. A is well formed (WFDecl), so its
// cached facts are the constructors' own and Same need not compare them.
type DeclSame<A, D> =
  IsTrue<Ident<keyof A, keyof D>> extends true ?
    IsTrue<{ [K in keyof D]: K extends keyof A ? FieldSame<K, A[K], D[K]> : false }[keyof D]> : false;
type FieldSame<K, X, Y> =
  K extends "type" | "value" ? Same<X, Y> :
  K extends "rules" ? RulesSame<X, Y> :
  Ident<X, Y>;
type RulesSame<X, Y> =
  X extends [infer RX, ...infer TX] ? Y extends [infer RY, ...infer TY] ?
    (RX extends { ctor: infer C1; nfields: infer F1; rhs: infer H1 } ? RY extends { ctor: infer C2; nfields: infer F2; rhs: infer H2 } ?
      (IsTrue<Ident<[C1, F1], [C2, F2]>> extends true ? (IsTrue<Same<H1, H2>> extends true ? RulesSame<TX, TY> : false) : false)
    : false : false)
  : false : (Y extends [] ? true : false);
/** The interface declares exactly the module's declarations. */
export type ApiNames<Api, Own> =
  IsTrue<Ident<keyof Api, keyof Own>> extends true ? true : { err: "interface names differ from the module's"; data: Exclude<keyof Api, keyof Own> | Exclude<keyof Own, keyof Api> };

/**
 * Every declaration of module M is M's in the global name table (proof/names.d.ts, which tsc
 * checks free of duplicates): no other module declares the same name.
 */
export type OwnedBy<Names, Own, M extends string> =
  // Names is assignable to { n: M } for each own n: looks up only the module's own names.
  [Names] extends [{ [K in keyof Own]: M }] ? true :
  { err: "declaration names not owned by this module"; data: M };

/** One object type with the same properties: property lookup without scanning an intersection. */
export type Flat<E> = { [K in keyof E]: E[K] };

/** A declaration tagged with its global position, for `CheckDeclAt` environments. */
export type Idx<D, I extends number> = D & { idx: I };

/**
 * Check declaration D (at global position I) against an environment that may also hold
 * D itself and later declarations: lookups only see entries with a smaller `idx`.
 * The environment is built by the batch generator from distinct names.
 */
export type CheckDeclAt<Env, D extends Decl, I extends number, CP extends boolean = false> = Verdict<
  WFDecl<D> extends infer W ? IsTrue<W> extends false ? Err<"ill-formed declaration", W> :
  // D is the environment's entry for its name, at position I: not also an imported
  // declaration of the same name (the intersection would differ), and not checked at a
  // later position than its own (which would let it see itself).
  (D["name"] extends keyof Env ? Ident<Env[D["name"]], Idx<D, I>> : false) extends infer Own ?
    IsTrue<Own> extends false ? Err<"declaration is not the environment's entry at its position", D["name"]> :
    { env: Env; us: D["lparams"]; limit: I; cp: CP } extends infer S extends { env: Env; us: string[]; limit: I; cp: CP } ? CheckBody<S, D> : never
  : never
  : never>;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
