import OMAStatements.S_mo_479301

open Polynomial OMA.S_mo_479301

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479301.main) := by
  intro h
  have bad := h 11 (by decide) 3 (by decide) 2
  simp only [S, C_mul_X_pow_eq_monomial] at bad
  norm_num [coeff_sub, pow_two, coeff_mul, finsetSum_coeff, Finset.Nat.antidiagonal_succ,
    Finset.sum_range_succ, coeff_monomial, coeff_one, Nat.choose_two_right] at bad
