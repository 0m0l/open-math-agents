import OMAReductions.R_oeis_a077510_R2

theorem OMA.solution : OMA.R_oeis_a077510_R2.H1 := by
  intro k hk
  have hkr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have hlogk : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge k
  have hl2 := Real.log_two_gt_d9
  have hc0 : (0.3598:ℝ) ≤ Real.log 2 - 1 / 3 := by norm_num at hl2 ⊢; linarith
  have hck : 0 ≤ (Real.log 2 - 1 / 3) * (k:ℝ) := by
    apply mul_nonneg _ (by positivity)
    linarith
  have hexp : (k:ℝ) + 1 ≤ Real.exp ((Real.log 2 - 1 / 3) * k) := by
    have h := Real.quadratic_le_exp_of_nonneg hck
    have h1 : (0.3598:ℝ) * k ≤ (Real.log 2 - 1 / 3) * k :=
      mul_le_mul_of_nonneg_right hc0 (by positivity)
    have h2 : ((0.3598:ℝ) * k) ^ 2 ≤ ((Real.log 2 - 1 / 3) * k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (17:ℝ) * k ≤ k * k := mul_le_mul_of_nonneg_right hkr (by positivity)
    norm_num at h1 h2 ⊢
    nlinarith
  have hlog : Real.log ((k:ℝ) + 1) ≤ (Real.log 2 - 1 / 3) * k :=
    calc Real.log ((k:ℝ) + 1) ≤ Real.log (Real.exp ((Real.log 2 - 1 / 3) * k)) :=
          Real.log_le_log (by positivity) hexp
      _ = (Real.log 2 - 1 / 3) * k := Real.log_exp _
  have key : (k:ℝ) / 3 ≤ k * Real.log 2 - Real.log ((k:ℝ) + 1) := by linarith
  calc (k:ℝ) / (3 * Real.log k) = ((k:ℝ) / 3) / Real.log k := by rw [div_div]
    _ ≤ (k * Real.log 2 - Real.log ((k:ℝ) + 1)) / Real.log k :=
        div_le_div_of_nonneg_right key hlogk.le
    _ ≤ _ := hpi
