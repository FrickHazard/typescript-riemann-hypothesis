// Well-formedness of input declarations: the kernel's types only mean what they say on
// terms built by the kernel's own constructors (src/expr.d.ts, src/level.d.ts, src/decl.d.ts).
// A declaration is checked only if every node of it is exactly such a constructor
// instance, so input cannot:
//   - lie about a node's cached facts (r: loose bvar range, m: local range), which
//     substitution and abstraction trust to skip subterms;
//   - contain a free local (`local` carries its own type: a local of type False would be a
//     proof of False); locals are made only by the kernel, when it opens a binder;
//   - be `never`, `any`, a union, or carry non-literal names or numbers: tsc's conditional
//     types treat `never` as assignable to everything (so `never extends true` holds) and
//     distribute over unions, so such inputs would not be terms at all;
//   - name a universe parameter with something that is not a non-empty literal string;
//   - write a Nat literal other than in canonical decimal.
// Each check is memoized by tsc per node and compares only small types, so this is linear
// in the size of the term DAG.

import type { BVar, Sort, Const, App, Lam, Pi, Let, Proj, NatLit, StrLit, G } from "./expr";
import type { LZero, LSucc, LMax, LIMax, LParam } from "./level";
import type { NatNorm } from "./natlit";

/** Type identity, as tsc decides it (identical instantiations are the same type). */
export type Ident<X, Y> = (<T>() => T extends X ? 1 : 2) extends (<T>() => T extends Y ? 1 : 2) ? true : false;

/** Not never, not any, not a union. */
export type Single<X> =
  [X] extends [never] ? false :
  0 extends 1 & X ? false :
  [NotUnion<X>] extends [true] ? true : false;
type NotUnion<X, C = X> = X extends unknown ? ([C] extends [X] ? true : false) : never;

/** One literal string (not string, not a template pattern, not a union). */
export type LitStr<S> =
  IsTrue<Single<S>> extends true ? (S extends string ? ({} extends Record<S, 1> ? false : true) : false) : false;
/** One non-negative integer literal. */
export type LitNat<N> =
  IsTrue<Single<N>> extends true ? (N extends number ? (number extends N ? false : `${N}` extends NatNorm<`${N}`> ? true : false) : false) : false;
export type LitBool<B> = IsTrue<Single<B>> extends true ? (B extends boolean ? true : false) : false;

/** Exactly true: never, boolean and any are not (decide with this, never with `X extends true`). */
export type IsTrue<X> = [X] extends [true] ? ([X] extends [never] ? false : 0 extends 1 & X ? false : true) : false;
/** Exactly false (never, boolean and any are not): for decisions that accept on false. */
export type IsFalse<X> = [X] extends [false] ? ([X] extends [never] ? false : 0 extends 1 & X ? false : true) : false;
type And<A, B> = IsTrue<A> extends true ? IsTrue<B> : false;

// ---------------------------------------------------------------------------
// Levels

export type WFLevel<L> =
  IsTrue<Single<L>> extends true ?
    L extends { l: infer K } ?
      K extends "zero" ? Ident<L, LZero> :
      K extends "succ" ? (L extends { a: infer A } ? And<Ident<L, LSucc<A>>, WFLevel<A>> : false) :
      K extends "max" ? (L extends { a: infer A; b: infer B } ? And<Ident<L, LMax<A, B>>, And<WFLevel<A>, WFLevel<B>>> : false) :
      K extends "imax" ? (L extends { a: infer A; b: infer B } ? And<Ident<L, LIMax<A, B>>, And<WFLevel<A>, WFLevel<B>>> : false) :
      K extends "param" ? (L extends { n: infer N extends string } ? And<Ident<L, LParam<N>>, ParamName<N>> : false) :
      false
    : false
  : false;

type ParamName<N> = IsTrue<LitStr<N>> extends true ? (N extends "" ? false : true) : false;

export type WFLevels<Ls> =
  IsTrue<Single<Ls>> extends true ?
    Ls extends [] ? true :
    Ls extends [infer L, ...infer R] ? And<WFLevel<L>, WFLevels<R>> : false
  : false;

// ---------------------------------------------------------------------------
// Terms

// Field by field, never comparing a whole term: tsc's identity and assignability checks
// walk a term's whole sub-DAG on each call, so comparing every node with its constructor
// instance (or testing it for a union) was quadratic in the term size. A node E of kind K
// is the constructor instance C built from E's own fields when E has exactly C's keys and
// C's cached facts r and h (small types: a unary Nat and a boolean). Its other fields are
// C's by construction. A `never` or `any` node has no literal kind. A union of nodes is
// rejected where its members first differ: at a literal leaf (a kind, name, index, value
// or universe level), where the union is not Single; members that never differ are the
// same term.
// Field values are bound by helper aliases' parameters, not `infer` (each inference fix
// clears every active instantiation cache; WF runs once per input node). The helpers test
// with [X] extends [T], never a naked X: that would distribute over a union input and
// could accept it member by member.
export type WF<E> = WFL<E, G<E, "e">>;
type WFL<E, K> = IsTrue<LitStr<K>> extends true ? WFK<K, E> : false;

// One identity check of the node against its constructor instance: on kernel-built input
// they are the same tsc type (the constructor's instantiation is cached by its fields), so
// tsc decides it without walking (identical types relate at once); a node that differs in
// any way (keys, optionality, r, m) is not identical. Three checks (keys, r, m) cost 3x.
type NodeIs<E, C> = Ident<E, C>;

type WFK<K, E> =
  K extends "app" ? And<NodeIs<E, App<G<E, "f">, G<E, "a">>>, And<WF<G<E, "f">>, WF<G<E, "a">>>> :
  K extends "var" ? WFVar<E, G<E, "i">> :
  K extends "const" ? WFConst<E, G<E, "n">, G<E, "ls">> :
  K extends "lam" ? And<NodeIs<E, Lam<G<E, "t">, G<E, "b">>>, And<WF<G<E, "t">>, WF<G<E, "b">>>> :
  K extends "pi" ? And<NodeIs<E, Pi<G<E, "t">, G<E, "b">>>, And<WF<G<E, "t">>, WF<G<E, "b">>>> :
  K extends "sort" ? And<NodeIs<E, Sort<G<E, "l">>>, WFLevel<G<E, "l">>> :
  K extends "let" ?
    And<NodeIs<E, Let<G<E, "t">, G<E, "v">, G<E, "b">>>, And<WF<G<E, "t">>, And<WF<G<E, "v">>, WF<G<E, "b">>>>> :
  K extends "proj" ? WFProj<E, G<E, "s">, G<E, "i">> :
  K extends "nat" ? WFNat<E, G<E, "v">> :
  K extends "str" ? WFStr<E, G<E, "v">> :
  // "local" and anything else: not an input term
  false;
type WFVar<E, I> =
  [I] extends [0[]] ? (IsTrue<Single<I>> extends true ? (number extends I["length"] ? false : NodeIs<E, BVar<I>>) : false) : false;
type WFConst<E, N, Ls> =
  [N] extends [string] ? [Ls] extends [unknown[]] ? And<NodeIs<E, Const<N, Ls>>, And<LitStr<N>, WFLevels<Ls>>> : false : false;
type WFProj<E, S, I> =
  [S] extends [string] ? [I] extends [number] ? And<NodeIs<E, Proj<S, I, G<E, "x">>>, And<LitStr<S>, And<LitNat<I>, WF<G<E, "x">>>>> : false : false;
type WFNat<E, V> = [V] extends [string] ? And<NodeIs<E, NatLit<V>>, And<LitStr<V>, (V extends NatNorm<V> ? true : false)>> : false;
type WFStr<E, V> = [V] extends [string] ? And<NodeIs<E, StrLit<V>>, LitStr<V>> : false;

// ---------------------------------------------------------------------------
// Declarations

type Common = "kind" | "name" | "lparams" | "type";
type Fields = {
  axiom: Common; quot: Common;
  defn: Common | "value" | "hint"; thm: Common | "value"; opaque: Common | "value";
  induct: Common | "numParams" | "numIndices" | "ctors" | "isRec" | "isReflexive" | "numNested" | "all";
  ctor: Common | "induct" | "cidx" | "numParams" | "numFields";
  rec: Common | "numParams" | "numIndices" | "numMotives" | "numMinors" | "rules" | "k" | "all";
};

type Distinct<Ps> = Ps extends [infer P, ...infer R] ? (P extends R[number] ? false : Distinct<R>) : true;

type LitStrs<Xs> =
  IsTrue<Single<Xs>> extends true ? (Xs extends [] ? true : Xs extends [infer X, ...infer R] ? And<LitStr<X>, LitStrs<R>> : false) : false;
type ParamNames<Ps> =
  IsTrue<Single<Ps>> extends true ? (Ps extends [] ? true : Ps extends [infer P, ...infer R] ? And<ParamName<P>, ParamNames<R>> : false) : false;

type Opt<D, F extends string, Ok> = F extends keyof D ? Ok : true;

type Rules<Rs> =
  IsTrue<Single<Rs>> extends true ?
    Rs extends [] ? true :
    Rs extends [infer R, ...infer Rest] ?
      (IsTrue<Single<R>> extends true ? R extends { ctor: infer C; nfields: infer NF; rhs: infer Rhs } ?
        And<[Exclude<keyof R, "ctor" | "nfields" | "rhs">] extends [never] ? true : false,
          And<LitStr<C>, And<LitNat<NF>, And<WF<Rhs>, Rules<Rest>>>>> : false : false)
    : false
  : false;

type KindOk<K, D> =
  K extends "defn" ? (D extends { value: infer V; hint: infer H } ?
    And<WF<V>, IsTrue<Single<H>> extends true ? (H extends "opaque" | "abbrev" ? true : LitNat<H>) : false> : false) :
  K extends "thm" | "opaque" ? (D extends { value: infer V } ? WF<V> : false) :
  K extends "axiom" | "quot" ? true :
  K extends "induct" ?
    (D extends { numParams: infer NP; numIndices: infer NI; ctors: infer Cs; isRec: infer IR } ?
      And<LitNat<NP>, And<LitNat<NI>, And<LitStrs<Cs>, And<LitBool<IR>,
        And<Opt<D, "isReflexive", D extends { isReflexive: infer X } ? LitBool<X> : false>,
        And<Opt<D, "numNested", D extends { numNested: infer X } ? LitNat<X> : false>,
            Opt<D, "all", D extends { all: infer X } ? LitStrs<X> : false>>>>>>> : false) :
  K extends "ctor" ?
    (D extends { induct: infer I; cidx: infer C; numParams: infer NP; numFields: infer NF } ?
      And<LitStr<I>, And<LitNat<C>, And<LitNat<NP>, LitNat<NF>>>> : false) :
  K extends "rec" ?
    (D extends { numParams: infer NP; numIndices: infer NI; numMotives: infer NM; numMinors: infer NMi; rules: infer Rs; k: infer KK } ?
      And<LitNat<NP>, And<LitNat<NI>, And<LitNat<NM>, And<LitNat<NMi>, And<LitBool<KK>, And<Rules<Rs>,
        Opt<D, "all", D extends { all: infer X } ? LitStrs<X> : false>>>>>>> : false) :
  false;

/** Is D a well-formed input declaration? true, or the reason it is not. */
export type WFDecl<D> =
  IsTrue<Single<D>> extends false ? "not a single declaration type" :
  D extends { kind: infer K; name: infer N; lparams: infer Ps; type: infer T } ?
    IsTrue<Single<K>> extends false ? "kind" :
    K extends keyof Fields ?
      [Exclude<keyof D, Fields[K]>] extends [never] ?
        IsTrue<LitStr<N>> extends false ? "name" :
        IsTrue<ParamNames<Ps>> extends false ? "universe parameter names" :
        IsTrue<Distinct<Ps>> extends false ? "duplicate universe parameter" :
        IsTrue<WF<T>> extends false ? "type is not a well-formed term" :
        IsTrue<KindOk<K, D>> extends false ? "value or metadata is not well formed" :
        true
      : "unexpected field"
    : "unknown declaration kind"
  : "missing declaration fields";

// Only the declarations marked export are exported (a .d.ts module exports all otherwise).
export {};
