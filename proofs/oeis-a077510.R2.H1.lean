import OMAReductions.R_oeis_a077510_R2
open Real

theorem OMA.solution : OMA.R_oeis_a077510_R2.H1 := by
  intro k hk
  have hkr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have hlogk : 0 < log (k:ℝ) := log_pos (by linarith)
  have hpi := Chebyshev.pi_ge k
  have hl2 := log_two_gt_d9
  have hc0 : (0.3598:ℝ) ≤ log 2 - 1 / 3 := by norm_num at hl2 ⊢; linarith
  have hck : 0 ≤ (log 2 - 1 / 3) * (k:ℝ) := by
    apply mul_nonneg _ (by positivity)
    linarith
  have hexp : (k:ℝ) + 1 ≤ exp ((log 2 - 1 / 3) * k) := by
    have h := quadratic_le_exp_of_nonneg hck
    have h1 : (0.3598:ℝ) * k ≤ (log 2 - 1 / 3) * k :=
      mul_le_mul_of_nonneg_right hc0 (by positivity)
    have h2 : ((0.3598:ℝ) * k) ^ 2 ≤ ((log 2 - 1 / 3) * k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (17:ℝ) * k ≤ k * k := mul_le_mul_of_nonneg_right hkr (by positivity)
    norm_num at h1 h2 ⊢
    nlinarith
  have hlog : log ((k:ℝ) + 1) ≤ (log 2 - 1 / 3) * k :=
    calc log ((k:ℝ) + 1) ≤ log (exp ((log 2 - 1 / 3) * k)) :=
          log_le_log (by positivity) hexp
      _ = (log 2 - 1 / 3) * k := log_exp _
  have key : (k:ℝ) / 3 ≤ k * log 2 - log ((k:ℝ) + 1) := by linarith
  calc (k:ℝ) / (3 * log k) = ((k:ℝ) / 3) / log k := by rw [div_div]
    _ ≤ (k * log 2 - log ((k:ℝ) + 1)) / log k :=
        div_le_div_of_nonneg_right key hlogk.le
    _ ≤ _ := hpi
