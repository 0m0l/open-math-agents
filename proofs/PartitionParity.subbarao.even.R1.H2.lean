import OMAReductions.R_PartitionParity_subbarao_even_R1

/-! If S were finite, its counting function would be bounded by the size of S, while sqrt X
tends to infinity. -/

theorem OMA.solution : OMA.R_PartitionParity_subbarao_even_R1.H2 := by
  intro S h
  by_contra hfin
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨X, h4, h5⟩ := (hC.and (Real.tendsto_sqrt_atTop.eventually_gt_atTop (|C| * S.ncard))).exists
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg X), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h4
  have : ({n : ℕ | (n : ℝ) ≤ X ∧ n ∈ S}.ncard : ℝ) ≤ S.ncard :=
    Nat.cast_le.2 (Set.ncard_le_ncard (fun _ h => h.2) (Set.not_infinite.1 hfin))
  linarith [mul_le_mul (le_abs_self C) this (Nat.cast_nonneg _) (abs_nonneg C)]
