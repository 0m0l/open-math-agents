import OMAStatements.S_oeis_a396724
import Mathlib

open OMA.S_oeis_a396724 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a396724.main := by
  have h (k : ℕ) : (C (k + 1 : ℚ)⁻¹ * (C (k + 1 + 1 : ℚ) - X)).degree = 1 := by
    rw [degree_C_mul (by positivity), ← degree_neg, neg_sub, degree_X_sub_C]
  have pe (n : ℕ) : 1 - ∏ k ∈ range n, C (k + 1 : ℚ)⁻¹ * (C (k + 1 + 1 : ℚ) - X) = p n := by
    apply Lagrange.eq_interpolate_of_eval_eq
    · simp [Set.InjOn]
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_) <;> simp only [degree_prod, h, degree_one] <;> simp <;> exact_mod_cast by omega
    · rintro (_ | _ | i) hi <;> simp_all [eval_prod, prod_eq_zero_iff, sub_eq_zero, Nat.cast_add_one_ne_zero]
  rintro (_ | _ | m) hn
  · omega
  · omega
  simp [a, ← pe, eval_prod, prod_range_succ]
  field_simp
  ring
