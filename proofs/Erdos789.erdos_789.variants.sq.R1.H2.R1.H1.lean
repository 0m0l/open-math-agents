import OMAReductions.R_Erdos789_erdos_789_variants_sq_R1_H2_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos789_erdos_789_variants_sq_R1_H2_R1.H1 := by
  rintro ⟨C, N, hC1, hbound⟩
  rw [isBigO_iff]
  refine ⟨Real.sqrt (C : ℝ), eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hR : (n : ℝ) ≤ (C : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) ^ 2 := by
    exact_mod_cast hbound n hn
  have hsq := Real.sqrt_le_sqrt hR
  rwa [Real.sqrt_mul (Nat.cast_nonneg C), Real.sqrt_sq (Nat.cast_nonneg _)] at hsq
