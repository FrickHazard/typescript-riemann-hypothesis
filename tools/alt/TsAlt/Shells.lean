import New.Spanning.Frames.Shells

/-!
Replacement proof for `tools/split-targets.tsv` (`THM=THM._split_alt`), see `QuadraticStep.lean`.
-/

/-- `IsShell.setLIntegral_le._proof_1_3` (a `grind` certificate: the kernel evaluates its ring
normalisation by reflection, over an hour in the TypeScript kernel) from `x ^ 2 ≤ x ^ 3` and
`1 ≤ x ^ 3` for `x = ϱ + 1`, then linear arithmetic. -/
theorem New.Floors.Gauge.IsShell.setLIntegral_le._proof_1_3._split_alt {𝔰 : New.Shape} :
    1500000 * (𝔰.ϱ + 1) ^ 3 + 25000 * (𝔰.ϱ + 1) ^ 2 + 1 + 1 ≤ 2 * 10 ^ 6 * (𝔰.ϱ + 1) ^ 3 := by
  have hx : 1 ≤ 𝔰.ϱ + 1 := Nat.le_add_left 1 _
  have h2 : (𝔰.ϱ + 1) ^ 2 ≤ (𝔰.ϱ + 1) ^ 3 := Nat.pow_le_pow_right hx (Nat.le_succ 2)
  have h3 : 1 ≤ (𝔰.ϱ + 1) ^ 3 := Nat.one_le_pow _ _ hx
  have h6 : 2 * 10 ^ 6 = 2000000 := rfl
  rw [h6]
  omega
