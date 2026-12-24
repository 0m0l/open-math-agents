import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1
open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1.H2 := by
  intro A c ε hA hc hε
  let K := 1 + |log A|
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(log K - log c - 2 * log (ε / 2)) / ε, ?_⟩
  intro x y hx hy hbound
  have hx' : 0 < x := by linarith
  have hlx : 0 < log x := log_pos (by linarith)
  let m := max 2 (log (2 * x / y))
  have hm : 2 ≤ m := le_max_left _ _
  have hm' : 0 < m := by linarith
  have hlog := log_le_log hy hbound
  rw [log_mul (by positivity) (by positivity), log_exp,
    log_mul hA.ne' hx'.ne'] at hlog
  have hr : log (2 * x / y) ≤ m := le_max_right _ _
  rw [log_div (by positivity) hy.ne', log_mul (by norm_num) hx'.ne'] at hr
  have hp : c * (log x) ^ ε ≤ K * m := by
    dsimp [K]
    nlinarith [le_abs_self (log A), abs_nonneg (log A),
      log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
      mul_nonneg (abs_nonneg (log A)) (show 0 ≤ m - 1 by linarith)]
  have hp' := log_le_log (by positivity) hp
  rw [log_mul hc.ne' (by positivity), log_rpow hlx,
    log_mul hK.ne' hm'.ne'] at hp'
  let s := m ^ (1 / 2 : ℝ)
  have hs : 0 < s := rpow_pos_of_pos hm' _
  have ht := log_le_sub_one_of_pos (mul_pos (half_pos hε) hs)
  rw [log_mul (half_pos hε).ne' hs.ne'] at ht
  dsimp [s] at ht
  rw [log_rpow hm'] at ht
  change log (log x) < m ^ (1 / 2 : ℝ) + _
  apply (sub_lt_iff_lt_add').mp
  apply (lt_div_iff₀ hε).2
  nlinarith only [ht, hp']
