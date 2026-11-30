import Lib.GaloisRep.Main.QuadraticStep

/-!
Replacement proofs for `tools/split-targets.tsv` (`THM=THM._split_alt`): the same statement,
proved in a way that is cheap for the TypeScript kernel. The re-export (tools/SplitExport.lean)
makes THM's proof this theorem; the kernel checks both against THM's unchanged statement.
-/

/-- `exists_place_above_ne._proof_1_13` (`decide` over `ZMod 80`: `IsUnit` there searches all
80 inverses of each element, 6,400 ring multiplications through `ZMod`'s instances; over 12 GB
in the TypeScript kernel) by a `decide` over `Nat` instead: 80 cases of literal `gcd`, `pow`
and `mod`, then `ZMod.isUnit_iff_coprime`. -/
theorem New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne._proof_1_13._split_alt :
    ∀ (x : ZMod 80), IsUnit x → x ^ ((4 : ℕ+) : ℕ) = 1 := by
  have key : ∀ n < 80, Nat.Coprime n 80 → n ^ 4 % 80 = 1 := by decide
  intro x hx
  have hc : Nat.Coprime x.val 80 := (ZMod.isUnit_iff_coprime x.val 80).mp (by simpa using hx)
  have h2 : ((x.val ^ 4 : ℕ) : ZMod 80) = ((1 : ℕ) : ZMod 80) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simpa using key x.val (ZMod.val_lt x) hc
  simpa using h2
