import OMAStatements.S_mo_237552

/-! Functional equation from Mathlib Poisson summation (Real.tsum_exp_neg_mul_int_sq); the half-sum
from tsum_int_eq_zero_add_two_mul_tsum_pnat for the even summand. -/

open OMA.S_mo_237552 Real

theorem OMA.solution : type_of% @OMA.S_mo_237552.main := fun t ht => ⟨by
  simp only [Theta, mul_right_comm (-π), tsum_exp_neg_mul_int_sq ht, sqrt_eq_rpow]; field_simp, by
  rw [Theta, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n => by simp) ((summable_pow_mul_jacobiTheta₂_term_bound 0 ht 0).congr fun n => by ring_nf), tsum_pnat_eq_tsum_succ (f := fun n : ℕ => exp (-π * (n:ℤ)^2 * t))]; simp⟩
