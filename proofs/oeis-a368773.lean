import OMAStatements.S_oeis_a368773
import Mathlib

open PowerSeries OMA.S_oeis_a368773 in
theorem OMA.solution : type_of% @OMA.S_oeis_a368773.main := by
  have s : HasSubst (-10 * X ^ 2 + 9 * X ^ 4 : ℚ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have q : radical ^ 2 = 1 - 10 * X ^ 2 + 9 * X ^ 4 := by
    rw [radical, ← subst_pow s, sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one,
      ← coe_substAlgHom s, map_add, map_one, coe_substAlgHom s, subst_X s]
    ring
  have d := congrArg (derivative ℚ) q
  have E : derivative ℚ B * (2 - 20 * X ^ 2 + 18 * X ^ 4) -
      B * (6 - 2 * X - 6 * X ^ 2 + 18 * X ^ 3) = 0 := by
    simp [B, Derivation.leibniz, ← map_ofNat C] at d ⊢
    simp only [map_ofNat] at d ⊢
    linear_combination (1 - 3 * X)⁻¹ * (radical * d - 2 * derivative ℚ radical * q) -
      radical * (1 - 3 * X)⁻¹ * (-20 * X + 36 * X ^ 3 - (6 - 2 * X - 6 * X ^ 2 + 18 * X ^ 3)) *
        PowerSeries.mul_inv_cancel (1 - 3 * X : ℚ⟦X⟧) (by simp)
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k + 4)) E
  rcases k with _ | k <;> simp [a, mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, coeff_mul_X_pow',
    mul_comm _ (C _), coeff_derivative, coeff_X, coeff_one] at h ⊢ <;> linear_combination h / 8
