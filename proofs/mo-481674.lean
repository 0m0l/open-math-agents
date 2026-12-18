import OMAStatements.S_mo_481674
import Mathlib.Tactic.Ring

namespace OMA.S_mo_481674

open PowerSeries

private def row (n : ℕ) : PowerSeries ℚ := mk fun q => (R n q : ℚ)

private noncomputable def G (n : ℕ) := (1 + X) * row n

private lemma initial : (1 - X) * G 0 = 1 + X := by
  have h : (1 - X) * row 0 = 1 := by
    rw [sub_mul, one_mul]
    ext q
    cases q <;> simp [row, R, coeff_succ_X_mul, coeff_one]
  rw [G, ← mul_left_comm, h, mul_one]

private lemma step (n : ℕ) : (1 - X) * G (n+1) = (1 + X) * derivative (R := ℚ) (G n) := by
  have h : (1 - X) * row (n+1) = row n + (1 + X) * derivative (R := ℚ) (row n) := by
    rw [sub_mul, one_mul, add_mul, one_mul]
    ext q
    cases q with
    | zero =>
      simp only [map_sub, map_add, coeff_zero_X_mul, sub_zero, add_zero,
        coeff_derivative, row, coeff_mk]
      rw [R, Nat.cast_add]
      norm_num
    | succ q =>
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_derivative, row, coeff_mk]
      rw [R]
      push_cast
      ring
  unfold G
  rw [← mul_left_comm, h, Derivation.leibniz, map_add, derivative_one, derivative_X]
  simp only [zero_add, smul_eq_mul]
  ring

end OMA.S_mo_481674

open PowerSeries OMA.S_mo_481674 in
theorem OMA.solution : type_of% @OMA.S_mo_481674.main := by
  intro B hB hDiff n
  have hs := HasSubst.of_constantCoeff_zero' hB
  let σ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hs
  have hn : 1 - B ≠ 0 := by
    intro hz
    simpa [hB] using congrArg (constantCoeff (R := ℚ)) hz
  have iter (k : ℕ) :
      ((derivative (R := ℚ) : PowerSeries ℚ → PowerSeries ℚ)^[k+1]) B = σ (G k) := by
    induction k with
    | zero =>
      apply mul_right_cancel₀ hn
      rw [Function.iterate_one, hDiff]
      simpa only [σ, map_mul, map_one, map_sub, map_add, substAlgHom_X, mul_comm] using (congrArg σ initial).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change derivative (R := ℚ) (substAlgHom hs (G k)) = _
      rw [coe_substAlgHom hs, derivative_subst hs, ← coe_substAlgHom hs]
      apply mul_right_cancel₀ hn
      rw [mul_assoc, hDiff]
      simpa only [σ, map_mul, map_one, map_sub, map_add, substAlgHom_X, mul_comm] using (congrArg σ (step k)).symm
  rw [← constantCoeff_iterate_derivative, iter]
  change _ = constantCoeff (substAlgHom hs (G n))
  rw [coe_substAlgHom hs, constantCoeff_eq, constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply, G, row]
  intro d hd
  rw [map_pow, show MvPowerSeries.constantCoeff B = 0 from hB, zero_pow hd, smul_zero]
