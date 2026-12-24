import OMAStatements.S_oeis_a098660
import Mathlib

open OMA.S_oeis_a098660 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a098660.main) := by
  intro h
  have h4 := h 3 le_rfl
  have hS : S^2 = 1 - 8*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a] at h4
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G at h4
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  simp [← map_ofNat C, Derivation.leibniz] at h1
  simp only [map_ofNat] at h1
  have u : 2*d⁄dX ℚ S - 16*(X^2*d⁄dX ℚ S) = -16*(X*S) := by
    linear_combination S*h1 - 2*d⁄dX ℚ S*hS
  have v : 4*G - 32*(X^2*G) = -1 + 8*X^2 + S + 4*(X*S) := by
    linear_combination hG
  have z := congrArg constantCoeff hS
  have c : ∀ i ∈ Finset.range 4, _ := fun i _ => congrArg (coeff i) u
  have e : ∀ i ∈ Finset.range 5, _ := fun i _ => congrArg (coeff i) v
  simp [← map_ofNat C, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', coeff_X_pow, Finset.range_add_one] at z c e h4
  norm_num at c e h4
  rcases z with z | z <;> linarith
