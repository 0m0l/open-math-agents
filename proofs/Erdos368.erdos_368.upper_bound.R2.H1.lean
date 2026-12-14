import OMAReductions.R_Erdos368_erdos_368_upper_bound_R2
import Mathlib
open Filter Real in
theorem OMA.solution : OMA.R_Erdos368_erdos_368_upper_bound_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine frequently_atTop.2 fun a => ?_
  obtain ⟨n, hn, hF⟩ := h (j + 1) (by omega) (max a 3)
  refine ⟨n, by omega, ?_⟩
  have l3 : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).2 (by linarith [exp_one_lt_d9])
  have L := log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 3 (by omega) : (3:ℝ) ^ Nat.log 3 n ≤ n)
  rw [log_pow] at L
  have l1 := log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3:ℝ) ≤ n)
  have e : (0:ℝ) ≤ Nat.log 3 n := by positivity
  calc (Erdos368.F n : ℝ) < (Nat.log 3 n : ℝ) ^ ((2:ℝ) + 1 / (j + 1 : ℕ)) := by
        refine lt_of_pow_lt_pow_left₀ (j + 1) (by positivity) ?_
        have := (by exact_mod_cast hF : (Erdos368.F n : ℝ) ^ (j + 1) < (Nat.log 3 n : ℝ) ^ (2 * (j + 1) + 1))
        rw [← rpow_natCast ((Nat.log 3 n : ℝ) ^ _), ← rpow_mul e]
        rw [← rpow_natCast (Nat.log 3 n : ℝ)] at this
        rwa [show (2 + 1 / ((j + 1 : ℕ) : ℝ)) * (j + 1 : ℕ) = ((2 * (j + 1) + 1 : ℕ) : ℝ) by push_cast; field_simp]
    _ ≤ log n ^ ((2:ℝ) + 1 / (j + 1 : ℕ)) := rpow_le_rpow e (by nlinarith) (by positivity)
    _ ≤ log n ^ (2 + ε) := rpow_le_rpow_of_exponent_le (by linarith) (by push_cast at hj ⊢; linarith)
