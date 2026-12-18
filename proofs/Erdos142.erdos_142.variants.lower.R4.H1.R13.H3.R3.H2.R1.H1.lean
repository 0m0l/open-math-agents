import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1.H1 := by
  intro f ε C hε hf hev
  have hs : Summable (fun m : ℕ => C * ((2 : ℝ) ^ (-ε)) ^ m) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hev] with m hm
  have hA : 0 < (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (hf m))]
  calc (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * f m
      ≤ (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * (C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hm hA.le
    _ = C * ((2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))) := by ring
    _ = C * ((2 : ℝ) ^ (-ε)) ^ m := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        ring_nf
