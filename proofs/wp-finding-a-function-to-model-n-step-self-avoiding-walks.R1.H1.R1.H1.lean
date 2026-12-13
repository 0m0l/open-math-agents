import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1
import Mathlib

/-! Taking logarithms of `n^(11m-32) e^(32 m n μ) ≤ W^(32 m)` and dividing by `32 m log n`
gives `11/32 - 1/m ≤ (log W - n μ) / log n`; choose `m ≥ 1/ε`. -/

namespace SAWBridge

lemma key (m n : ℕ) (W μ ε : ℝ) (hm : 3 ≤ m) (hmε : 1 ≤ (m : ℝ) * ε) (hn : 2 ≤ n)
    (hW : 0 ≤ W) (h : (n : ℝ) ^ (11 * m - 32) * Real.exp μ ^ (32 * m * n) ≤ W ^ (32 * m)) :
    (11 / 32 : ℝ) - ε ≤ (Real.log W - (n : ℝ) * μ) / Real.log (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hpos : 0 < (n : ℝ) ^ (11 * m - 32) * Real.exp μ ^ (32 * m * n) := by positivity
  have hWp : 0 < W := by
    rcases hW.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_pow (by omega)] at h; linarith
  have hl := Real.log_le_log hpos h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_exp, Nat.cast_sub (by omega)] at hl
  push_cast at hl
  rw [le_div_iff₀ hL]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h3 : 32 * (m : ℝ) * ((11 / 32 - ε) * Real.log n) ≤
      32 * (m : ℝ) * (Real.log W - n * μ) := by
    nlinarith [mul_le_mul_of_nonneg_right hmε hL.le]
  exact le_of_mul_le_mul_left h3 (by positivity)

end SAWBridge

theorem OMA.solution :
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H1 := by
  intro h ε hε
  have hm3 : 3 ≤ max 3 ⌈1 / ε⌉₊ := le_max_left _ _
  have hmε : 1 ≤ ((max 3 ⌈1 / ε⌉₊ : ℕ) : ℝ) * ε := by
    have : 1 / ε ≤ ((max 3 ⌈1 / ε⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨N, hN⟩ := h _ hm3
  rw [Filter.eventually_atTop]
  exact ⟨max N 2, fun n hn => SAWBridge.key _ n _ _ ε hm3 hmε (le_of_max_le_right hn)
    (by positivity) (hN n (le_of_max_le_left hn))⟩
