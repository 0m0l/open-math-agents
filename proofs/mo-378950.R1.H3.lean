import OMAReductions.R_mo_378950_R1
import Mathlib

-- Credit: @mjkang-estrella

open Filter Real OMA.S_mo_378950
open scoped Topology

private noncomputable def width (n : ℕ) : ℝ :=
  (n : ℝ) / √(logb 2 (max 3 (n : ℝ)))

-- After squaring, monotonicity is just that log x / x² decreases on [3,∞).
private theorem width_mono : Monotone width := by
  apply monotone_nat_of_le_succ
  intro n
  unfold width
  have h2 : (1 : ℝ) < 2 := by norm_num
  by_cases hn : n < 3
  · rw [max_eq_left (by exact_mod_cast hn.le : (n : ℝ) ≤ 3),
        max_eq_left (by exact_mod_cast hn : ((n+1 : ℕ) : ℝ) ≤ 3)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast n.le_succ) (sqrt_nonneg _)
  have hx : (3 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
  have hxy : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast n.le_succ
  have hy := hx.trans hxy
  rw [max_eq_right hx, max_eq_right hy]
  have hX := logb_pos h2 (show (1 : ℝ) < n by linarith)
  have hY := logb_pos h2 (show (1 : ℝ) < ((n+1 : ℕ) : ℝ) by linarith)
  have hb : exp (2:ℝ)⁻¹ ≤ 3 :=
    (exp_le_exp.mpr (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
      (exp_one_lt_d9.le.trans (by norm_num))
  have h := log_div_self_rpow_antitoneOn (by norm_num : (0:ℝ) < 2)
     (Set.mem_Ici.mpr (hb.trans hx)) (Set.mem_Ici.mpr (hb.trans hy)) hxy
  simp only [rpow_two] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [div_le_div_iff₀ (sqrt_pos.2 hX) (sqrt_pos.2 hY)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hX.le, sq_sqrt hY.le, logb, logb,
      ← mul_div_assoc, ← mul_div_assoc, mul_comm, mul_comm _ (log _)]
  exact div_le_div_of_nonneg_right h (log_pos h2).le

private theorem width_top : Tendsto width atTop atTop := by
  have hsmall : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hsmall.eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ)<2))),
    eventually_ge_atTop 3] with n h hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hle : logb 2 n ≤ (n:ℝ) := by
    rw [logb, div_le_iff₀ (log_pos (by norm_num)), mul_comm]
    exact ((div_lt_iff₀ hn0).mp h).le
  unfold width
  rw [max_eq_right hn3, le_div_iff₀ (sqrt_pos.2 (logb_pos (by norm_num) (by linarith)))]
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt hn0.le)

theorem OMA.solution : OMA.R_mo_378950_R1.H3 := by
  change Monotone scale ∧ Tendsto (fun n => (scale n : ℝ) / width n) atTop (𝓝 1) ∧
    Tendsto (fun n => width n / n) atTop (𝓝 0)
  refine ⟨fun _ _ h => max_le_max le_rfl (Nat.floor_mono (width_mono h)), ?_, ?_⟩
  · apply (tendsto_nat_floor_div_atTop.comp width_top).congr'
    filter_upwards [width_top.eventually (eventually_ge_atTop 1)] with n hn
    have hc : 1 ≤ ⌊width n⌋₊ := Nat.le_floor (by simpa using hn)
    change (⌊width n⌋₊ : ℝ) / width n = (max 1 ⌊width n⌋₊ : ℕ) / width n
    rw [max_eq_right hc]
  · have hl := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (tendsto_sqrt_atTop.comp hl).inv_tendsto_atTop.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hx0 : (n:ℝ) ≠ 0 := by linarith
    simp only [width, max_eq_right hx, Pi.inv_apply, Function.comp_apply, div_right_comm (n : ℝ)
      (√(logb 2 (n:ℝ))) (n:ℝ), div_self hx0, one_div]
