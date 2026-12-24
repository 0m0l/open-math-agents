import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

/-- Sparse-regime contradiction from the square-density hypothesis and the exponential bound. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H4 := by
  refine ⟨4, 1, 1, le_refl 4, le_refl 1, zero_lt_one, ?_⟩
  intro N S hN _ _ hSpos hSsq _ _ hExp _ _ _ _ _ _ _
  exfalso
  have hSsqR : (S.card : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast hSsq
  have hxpos : 0 < ((4 : ℕ) : ℝ) * (N : ℝ) / (S.card : ℝ) := by positivity
  rw [Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log hxpos, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (S.card : ℝ) ^ 4)] at hExp
  have hS4_lt_N2 : (S.card : ℝ) ^ 4 < (N : ℝ) ^ 2 := by nlinarith
  have hNposNat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hmul : (N : ℝ) * (S.card : ℝ) ^ 4 < (N : ℝ) ^ 3 := by
    calc
      (N : ℝ) * (S.card : ℝ) ^ 4 < (N : ℝ) * (N : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_left hS4_lt_N2 hNpos
      _ = (N : ℝ) ^ 3 := by ring
  have hlt : ((4 : ℝ) * (N : ℝ)) ^ 4 < (N : ℝ) ^ 3 := lt_of_le_of_lt hExp hmul
  have hlt2 : 256 * (N : ℝ) ^ 4 < (N : ℝ) ^ 3 := by
    calc
      256 * (N : ℝ) ^ 4 = ((4 : ℝ) * (N : ℝ)) ^ 4 := by ring
      _ < (N : ℝ) ^ 3 := hlt
  have hdiff : 256 * (N : ℝ) ^ 4 - (N : ℝ) ^ 3 < 0 := sub_neg.mpr hlt2
  have hfactor : 256 * (N : ℝ) ^ 4 - (N : ℝ) ^ 3 =
      (N : ℝ) ^ 3 * (256 * (N : ℝ) - 1) := by ring
  rw [hfactor] at hdiff
  have hcoef : (0 : ℝ) < 256 * (N : ℝ) - 1 := by nlinarith
  have hpos : (0 : ℝ) < (N : ℝ) ^ 3 * (256 * (N : ℝ) - 1) :=
    mul_pos (pow_pos hNpos 3) hcoef
  linarith
