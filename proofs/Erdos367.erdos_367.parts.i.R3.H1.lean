-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos367_erdos_367_parts_i_R3
import Mathlib
/-! Integer power bounds control the logarithmic exponent error. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3.H1 := by
  intro h k hk
  let P (n : ℕ) := ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m
  let e (n : ℕ) := if n ≤ 1 then 0 else max 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
  refine ⟨e, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc
    obtain ⟨N, hN⟩ := h k hk j
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn₂
    obtain ⟨hp, hb⟩ := hN n hn
    change 1 ≤ P n at hp
    have hpos : 0 < (P n : ℝ) := by exact_mod_cast (by omega : 0 < P n)
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn₂
    have hl := Real.log_pos hn'
    have hb' : (P n : ℝ) ^ (j + 1) ≤ (n : ℝ) ^ (2 * (j + 1) + 1) := by exact_mod_cast hb
    have hh := Real.log_le_log (pow_pos hpos _) hb'
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at hh
    have hex : Real.log (P n : ℝ) / Real.log (n : ℝ) - 2 ≤ 1 / ((j : ℝ) + 1) := by
      apply (le_div_iff₀ (by positivity)).2
      rw [sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hl]
      nlinarith
    simpa [e, show ¬ n ≤ 1 by omega, Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)] using
      (max_le hc.le (hex.trans hj.le))
  · obtain ⟨N, hN⟩ := h k hk 0
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn₂
    have hp : 1 ≤ P n := (hN n hn).1
    have hpos : 0 < (P n : ℝ) := by exact_mod_cast (by omega : 0 < P n)
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn₂
    have hh := le_max_right 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
    have hl : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + e n := by
      simp only [e, if_neg (show ¬ n ≤ 1 by omega)]
      linarith
    change (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n)
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hn'), ← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    simpa [mul_comm] using (div_le_iff₀ (Real.log_pos hn')).mp hl
