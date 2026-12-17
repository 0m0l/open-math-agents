import OMAStatements.S_oeis_a100098
import Mathlib

open OMA.S_oeis_a100098 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a100098.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S^2 = 1 - 4*X^2 := by
    have hu : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
    rw [S, ← subst_pow hu, sq, ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom hu, substAlgHom_X]; unfold R
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (24 - 60*X - 96*X^2 + 240*X^3)*(X*d⁄dX ℚ G) + (-12*X - 120*X^2 + 240*X^3)*G = 12*X := mul_left_cancel₀ (fun h => by simpa using congrArg constantCoeff h : (1 + 2*X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination X*(6*(1-4*X^2)*h2 + 24*X*hG + 9*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+3)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/12
