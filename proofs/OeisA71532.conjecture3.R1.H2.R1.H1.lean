import OMAReductions.R_OeisA71532_conjecture3_R1_H2_R1
import Mathlib

-- Step OeisA71532.conjecture3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA71532.conjecture3.R1.H2.R1

/-!
# OeisA71532.conjecture3.R1.H2.R1.H1

Bridge: `log n ≤ Nat.log 2 n + 1`, so `(log n) ^ 2 ≤ (Nat.log 2 n + 1) ^ 2 ≤ k * a n` and
`a n / (log n) ^ 2 ≥ 1 / k` for `n ≥ 2`.
-/

namespace A71532Bridge

theorem log_le_log2 (n : ℕ) : Real.log n ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log hnpos (by exact_mod_cast h2)
  have h4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end A71532Bridge

open Filter OeisA71532 in
theorem OMA.solution : OMA.R_OeisA71532_conjecture3_R1_H2_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hl := A71532Bridge.log_le_log2 n
  have hlpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hI := h n (le_of_max_le_left hn)
  have hR : (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) * (a n : ℝ) := by exact_mod_cast hI
  have hsq : Real.log n ^ 2 ≤ (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
    have := pow_le_pow_left₀ hlpos.le hl 2
    push_cast at this ⊢
    linarith
  rw [div_le_div_iff₀ hkpos (by positivity)]
  nlinarith
