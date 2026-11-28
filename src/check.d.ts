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
import type { Same, G } from "./expr";
import type { NatCmp } from "./natlit";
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
    { env: Env; us: D["lparams"]; limit: I; cp: CP; shared: IsTrue<Shareable<Env, D, I>> } extends
      infer S extends { env: Env; us: string[]; limit: I; cp: CP; shared: boolean } ? CheckBody<S, D> : never
  : never
  : never>;

/**
 * May D's term computations run with the batch's shared state (SFor, src/whnf.d.ts)? Only
 * when every constant D's terms name that is the module's own (an entry with an idx) comes
 * before D, every universe parameter in them is one of D's, and the module defines none of
 * the names the kernel itself refers to (all imported: earlier modules). Otherwise D is
 * checked with its own state (limit, universe parameters), as before: the same verdict and
 * errors. Top-level lookups of a declaration check (an inductive's block, a constructor's
 * inductive) always use the limit.
 */
export type Shareable<Env, D extends Decl, I extends number> =
  [OwnIn<Env, KernelNames>] extends [never] ? (RInfoAll<DeclTerms<D>, Env> extends [infer M, infer P] ?
    (M extends null ? true : M extends number ? (NatCmp<`${M}`, `${I}`> extends "lt" ? true : false) : false) extends true ?
      ([P] extends [D["lparams"][number]] ? true : false)
    : false
  : false) : false;
type KernelNames = "Nat" | "Nat.zero" | "Nat.succ" | "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.div" | "Nat.mod" |
  "Nat.pow" | "Nat.gcd" | "Nat.beq" | "Nat.ble" | "String" | "Bool" | "Bool.true" | "Bool.false" |
  "Quot" | "Quot.mk" | "Quot.lift" | "Quot.ind" | "Eq";
type OwnIn<Env, Ks> = Ks extends keyof Env ? ("idx" extends keyof Env[Ks] ? Ks : never) : never;

/** The terms of a declaration: its type, value, recursor rules' right-hand sides. */
type DeclTerms<D> = [G<D, "type">, ...("value" extends keyof D ? [G<D, "value">] : []), ...("rules" extends keyof D ? RuleRhs<G<D, "rules">> : [])];
type RuleRhs<Rs> = Rs extends [infer R, ...infer T] ? [G<R, "rhs">, ...RuleRhs<T>] : [];

// What a term refers to, independent of the declaration (so cached per node and shared by
// the declarations of a batch): [the largest idx of an own constant it names, or null; the
// universe parameter names in it]. Struct names of projections are names too.
type RInfoAll<Ts, Env, Acc = [null, never]> = Ts extends [infer T, ...infer R] ? RInfoAll<R, Env, Comb<Acc, RInfo<T, Env>>> : Acc;
type RInfo<E, Env> = RInfoK<G<E, "e">, E, Env>;
type RInfoK<K, E, Env> =
  K extends "app" ? Comb<RInfo<G<E, "f">, Env>, RInfo<G<E, "a">, Env>> :
  K extends "const" ? [IdxOf<Env, G<E, "n">>, LsParams<G<E, "ls">>] :
  K extends "lam" | "pi" ? Comb<RInfo<G<E, "t">, Env>, RInfo<G<E, "b">, Env>> :
  K extends "let" ? Comb<Comb<RInfo<G<E, "t">, Env>, RInfo<G<E, "v">, Env>>, RInfo<G<E, "b">, Env>> :
  K extends "sort" ? [null, LParams<G<E, "l">>] :
  K extends "proj" ? Comb<[IdxOf<Env, G<E, "s">>, never], RInfo<G<E, "x">, Env>> :
  K extends "var" | "nat" | "str" ? [null, never] :
  [-1, never]; // not a term: never shareable (-1 is no index)
type Comb<X, Y> = X extends [infer M1, infer P1] ? Y extends [infer M2, infer P2] ? [MaxIdx<M1, M2>, P1 | P2] : [-1, never] : [-1, never];
type MaxIdx<A, B> =
  A extends null ? B : B extends null ? A : A extends -1 ? -1 : B extends -1 ? -1 :
  A extends number ? B extends number ? (A extends B ? A : NatCmp<`${A}`, `${B}`> extends "lt" ? B : A) : -1 : -1;
type IdxOf<Env, Nm> = Nm extends keyof Env ? (Env[Nm] extends { idx: infer J extends number } ? J : null) : null;
type LParams<L> = L extends { l: "param"; n: infer N } ? N : L extends { l: "succ"; a: infer A } ? LParams<A> :
  L extends { l: "max" | "imax"; a: infer A; b: infer B } ? LParams<A> | LParams<B> : never;
type LsParams<Ls> = Ls extends [infer L, ...infer R] ? LParams<L> | LsParams<R> : never;

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
