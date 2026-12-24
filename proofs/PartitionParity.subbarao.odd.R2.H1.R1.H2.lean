import OMAReductions.R_PartitionParity_subbarao_odd_R2_H1_R1

/-! Odd partition numbers are unbounded by Euler’s pentagonal number theorem. -/

open PowerSeries PowerSeries.WithPiTopology Finset

-- The generating-function identity and gap method are adapted from
-- @LordMike's merged proof of PartitionParity.kolberg on Left to Solve.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/PartitionParity.kolberg.lean
theorem OMA.solution : OMA.R_PartitionParity_subbarao_odd_R2_H1_R1.H2 := by
  intro t
  by_contra! h
  let P : (ZMod 2)⟦X⟧ := .mk fun n => (Nat.partitionNumber n : ZMod 2)
  have hP : P * pentagonalSeries (ZMod 2) = 1 := by
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    have hprod := (Nat.Partition.hasProd_powerSeriesMk_card_restricted (ZMod 2) fun _ => True).mul
      (hasProd_one_sub_X_pow _)
    simp [pow_mul, tsum_pow_mul_one_sub_of_constantCoeff_eq_zero] at hprod
    simpa [P, Nat.Partition.restricted, Nat.partitionNumber] using hprod.unique hasProd_one
  have htail : ∀ i ≥ t, coeff i P = 0 := by
    intro i hi
    simp [P, ZMod.natCast_eq_zero_iff_even, ← Nat.not_odd_iff_even, h i hi]
  let k : ℤ := t + 1
  let a := pentagonal (k + 1)
  have hk : 1 ≤ k := by omega
  have ha : 2 * (a : ℤ) = (k + 1) * (3 * (k + 1) - 1) := two_mul_natCast_pentagonal _
  have h0 : coeff a (P * pentagonalSeries (ZMod 2)) = 0 := by
    rw [hP, coeff_one, if_neg (by zify; nlinarith)]
  rw [coeff_mul, sum_eq_single (0, a)] at h0
  · simp [P, a, Nat.partitionNumber_zero, Int.coe_negOnePow] at h0
  · rintro ⟨i, j⟩ hij hne
    simp at hij
    by_cases hi : t ≤ i
    · rw [htail i hi, zero_mul]
    · rw [coeff_pentagonalSeries_eq_zero, mul_zero]
      rintro ⟨m, hm⟩
      have hm' := two_mul_natCast_pentagonal m
      have : (1 : ℤ) ≤ i ∧ (i : ℤ) ≤ k ∧ (i : ℤ) + j = a := by grind
      rcases le_or_gt m (-k - 1) with _ | _ <;>
        [nlinarith; rcases le_or_gt m k with _ | _ <;> nlinarith]
  · simp
