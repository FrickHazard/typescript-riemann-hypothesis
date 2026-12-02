import New.Congruences.FitTwistsExist

/-!
Replacement proof for `tools/split-targets.tsv` (`THM=THM._split_alt`), see `QuadraticStep.lean`.
-/

open New Selmer Data Finset Real

/-- `isNegligible_padicValNat_oddClassBound` (its `ring` step after `push_cast` expands
`(N + t + 3) ^ 27` into the full multinomial: 2 million nodes, over 12 GB in the TypeScript
kernel) with the casts moved by `Nat.cast_*` rewrites instead, so the power stays one term. -/
theorem New.Selmer.isNegligible_padicValNat_oddClassBound._split_alt {P : Parameters} (D : Data P) :
    D.IsNegligible 2000 fun l : ℕ ↦ padicValNat l (oddClassBound D) := by
  refine ⟨fun l ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l
      ≤ log (2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E : ℕ) :=
        sum_padicValNat_mul_log_le T hT (oddClassBound_le D)
    _ = 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + log (NumberField.classNumber D.E) := by
        rw [Nat.cast_mul, log_mul (by positivity) (mod_cast NumberField.classNumber_ne_zero D.E),
          Nat.cast_pow, log_pow]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30 := by
      grw [D.log_classNumber_le]
    _ ≤ D.x ^ 2000 := D.le_of_hasLogBound
