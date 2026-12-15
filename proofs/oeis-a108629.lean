import OMAStatements.S_oeis_a108629
import Mathlib

open PowerSeries OMA.S_oeis_a108629 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108629.main := by
  have hs : HasSubst radicandTail := .of_constantCoeff_zero' (by simp [radicandTail])
  have c : 2*rootSeries^2*d⁄dX ℚ rootSeries = d⁄dX ℚ (rootSeries^2)*rootSeries := by
    simp
    ring
  rw [show rootSeries^2 = 1 - 2*X - 3*X^2 - 4*X^3 by
      rw [rootSeries, ← coe_substAlgHom hs, ← map_pow, sq, ← binomialSeries_add, add_halves, ← Nat.cast_one, binomialSeries_nat]
      simp [substAlgHom_X, radicandTail]
      ring,
    show rootSeries = 1 + X - 2*((1+X+X^2)*series) by
      rw [series]
      linear_combination (1+X-rootSeries)*PowerSeries.mul_inv_cancel (2*(1+X+X^2) : ℚ⟦X⟧) (by simp [← map_ofNat C])] at c
  intro
  | m+6, _ =>
    apply_fun coeff (m+5) at c
    simp [← map_ofNat C, a, Derivation.leibniz, mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢
    linear_combination -c/4
