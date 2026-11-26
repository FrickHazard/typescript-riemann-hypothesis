// Reserved primitives (src/prim.d.ts): the declarations behind the names the kernel
// computes with must have exactly the expected kind, type and constructors.

import type { Sort, Const, Pi, Lam, B } from "../src/expr";
import type { LZero, LNum } from "../src/level";
import type { Axiom, Defn, Induct, Ctor } from "../src/decl";
import type { CheckEnv } from "../src/check";
import type { Expect, Equal, Fails } from "./util";

type Type = Sort<LNum<1>>;
type Nat = Const<"Nat">;
type NatInd = Induct<"Nat", [], Type, { numParams: 0; numIndices: 0; ctors: ["Nat.zero", "Nat.succ"]; isRec: true }>;
type Zero = Ctor<"Nat.zero", [], Nat, { induct: "Nat"; cidx: 0; numParams: 0; numFields: 0 }>;
type Succ = Ctor<"Nat.succ", [], Pi<Nat, Nat>, { induct: "Nat"; cidx: 1; numParams: 0; numFields: 1 }>;

export type PrimTests = [
  // control: a primitive without equations (Nat.div's body is trusted by name, as in Lean)
  Expect<Equal<CheckEnv<[NatInd, Zero, Succ, Defn<"Nat.div", [], Pi<Nat, Pi<Nat, Nat>>, Lam<Nat, Lam<Nat, B<1>>>>]>, true>>,
  // Nat.add with the wrong type
  Expect<Fails<CheckEnv<[NatInd, Zero, Succ, Defn<"Nat.add", [], Pi<Nat, Nat>, Lam<Nat, B<0>>>]>, "reserved primitive has an unexpected type">>,
  // Nat.add as an axiom (no definition behind the computation)
  Expect<Fails<CheckEnv<[NatInd, Zero, Succ, Axiom<"Nat.add", [], Pi<Nat, Pi<Nat, Nat>>>]>, "reserved primitive has an unexpected kind">>,
  // Nat with a third constructor (literals would miss it)
  Expect<Fails<CheckEnv<[Induct<"Nat", [], Type, { numParams: 0; numIndices: 0; ctors: ["Nat.zero", "Nat.succ", "Nat.inf"]; isRec: true }>]>,
    "reserved primitive has unexpected metadata">>,
  // Nat in Prop
  Expect<Fails<CheckEnv<[Induct<"Nat", [], Sort<LZero>, { numParams: 0; numIndices: 0; ctors: ["Nat.zero", "Nat.succ"]; isRec: true }>]>,
    "reserved primitive has an unexpected type">>,
  // Bool with its constructors swapped (Nat.beq would answer the opposite)
  Expect<Fails<CheckEnv<[Induct<"Bool", [], Type, { numParams: 0; numIndices: 0; ctors: ["Bool.true", "Bool.false"]; isRec: false }>]>,
    "reserved primitive has unexpected metadata">>,
  // Nat.succ declared as a non-constructor
  Expect<Fails<CheckEnv<[NatInd, Zero, Axiom<"Nat.succ", [], Pi<Nat, Nat>>]>, "reserved primitive has an unexpected kind">>,
];

// A Nat.add that is not addition (returns its first argument): fails add x (succ y) = succ (add x y).
export type PrimEqnTests = [
  Expect<Fails<CheckEnv<[NatInd, Zero, Succ, Defn<"Nat.add", [], Pi<Nat, Pi<Nat, Nat>>, Lam<Nat, Lam<Nat, B<1>>>>]>,
    "reserved primitive does not satisfy its defining equation">>,
];
