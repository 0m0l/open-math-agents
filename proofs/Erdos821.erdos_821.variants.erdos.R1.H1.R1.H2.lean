import OMAReductions.R_Erdos821_erdos_821_variants_erdos_R1_H1_R1

/-! A positive power dominates the logarithmic loss. -/

open Filter

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_erdos_R1_H1_R1.H2 := by
  intro C
  have growth : Tendsto (fun t : ℕ => (t : ℝ) ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_rpow_atTop C
    (show 0 < (1 / 12 : ℝ) by norm_num)).comp_tendsto growth).bound
      (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (2 : ℕ)] with t ht ht2
  have ht0 : 0 ≤ (t : ℝ) := by positivity
  have hp : (1 : ℝ) < (t : ℝ) ^ 6 := by
    apply one_lt_pow₀ _ (by decide)
    exact_mod_cast (show 1 < t by omega)
  have hs : (((t : ℝ) ^ 6) ^ (1 / 12 : ℝ)) = Real.sqrt (t : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0, Real.sqrt_eq_rpow]
    norm_num
  have hlog_le : Real.log ((t : ℝ) ^ 6) ^ C ≤ Real.sqrt (t : ℝ) := by
    simpa only [Function.comp_apply, hs, one_mul, Real.norm_of_nonneg
      (Real.rpow_nonneg (Real.log_pos hp).le _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      using ht
  have hsq : (t.sqrt : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le' t
  have hreal : (t.sqrt : ℝ) ≤ Real.sqrt (t : ℝ) := by
    nlinarith [Real.sq_sqrt ht0, Real.sqrt_nonneg (t : ℝ)]
  have hmul : (t.sqrt : ℝ) * Real.log ((t : ℝ) ^ 6) ^ C ≤ (t : ℝ) := by
    calc
      _ ≤ Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) :=
        mul_le_mul hreal hlog_le (Real.rpow_nonneg (Real.log_pos hp).le _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt ht0
  push_cast
  rw [mul_assoc, show (t : ℝ)^6 = (t : ℝ)^5 * t by ring]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)
