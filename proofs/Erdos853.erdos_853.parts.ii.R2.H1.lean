import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos853_erdos_853_parts_ii_R2.H1
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hc : ((n : ℝ) ^ ⌈b⌉₊) ≤ (2 : ℝ) ^ (Erdos853.r n) := by
    exact_mod_cast hN n (le_of_max_le_left hn)
  have := Real.log_le_log (pow_pos (Nat.cast_pos.2 (by omega)) _) hc
  rw [Real.log_pow, Real.log_pow] at this
  rw [le_div_iff₀ hlogpos]
  nlinarith [mul_le_mul_of_nonneg_right (Nat.le_ceil b) hlogpos.le,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (Erdos853.r n)),
    Real.log_two_lt_d9]
