import OMAStatements.S_mo_381282
import Mathlib

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  set z : ℂ := x / π with hz
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzx : (π : ℂ) * z = x := by rw [hz]; field_simp
  have hsin : Complex.sin (π * z) ≠ 0 := by rwa [hzx]
  have hnz : ∀ m : ℕ, z ≠ -m := by
    intro m h
    apply hsin
    rw [Complex.sin_eq_zero_iff]
    exact ⟨-(m : ℤ), by rw [h]; push_cast; ring⟩
  have hnz1 : ∀ m : ℕ, 1 - z ≠ -m := by
    intro m h
    apply hsin
    rw [Complex.sin_eq_zero_iff]
    refine ⟨(1 + m : ℤ), ?_⟩
    have : z = 1 + m := by linear_combination -h
    rw [this]; push_cast; ring
  have hG1 := Complex.differentiableAt_Gamma z hnz
  have hG2 := Complex.differentiableAt_Gamma (1 - z) hnz1
  have hd1 : HasDerivAt (fun w => Complex.Gamma w * Complex.Gamma (1 - w))
      (deriv Complex.Gamma z * Complex.Gamma (1 - z) +
        Complex.Gamma z * (-deriv Complex.Gamma (1 - z))) z :=
    hG1.hasDerivAt.mul (hG2.hasDerivAt.comp_const_sub 1 z)
  have hs1 : HasDerivAt (fun w => Complex.sin (π * w)) (Complex.cos (π * z) * π) z := by
    have := ((hasDerivAt_id z).const_mul (π : ℂ)).csin
    simpa using this
  have hd2 : HasDerivAt (fun w => (π : ℂ) / Complex.sin (π * w))
      ((0 * Complex.sin (π * z) - π * (Complex.cos (π * z) * π)) / Complex.sin (π * z) ^ 2) z :=
    (hasDerivAt_const z (π : ℂ)).div hs1 hsin
  have hfun : (fun w => Complex.Gamma w * Complex.Gamma (1 - w)) =
      fun w => (π : ℂ) / Complex.sin (π * w) := funext Complex.Gamma_mul_Gamma_one_sub
  rw [hfun] at hd1
  have key := hd1.unique hd2
  have hP := Complex.Gamma_mul_Gamma_one_sub z
  have hab : Complex.Gamma z * Complex.Gamma (1 - z) ≠ 0 := by
    rw [hP]; exact div_ne_zero hπ hsin
  have ha : Complex.Gamma z ≠ 0 := left_ne_zero_of_mul hab
  have hb : Complex.Gamma (1 - z) ≠ 0 := right_ne_zero_of_mul hab
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, Complex.cot_eq_cos_div_sin, ← hzx]
  have e1 : Complex.Gamma z * deriv Complex.Gamma (1 - z) - deriv Complex.Gamma z * Complex.Gamma (1 - z)
      = π ^ 2 * Complex.cos (π * z) / Complex.sin (π * z) ^ 2 := by
    linear_combination -key
  have e2 : 1 / (π : ℂ) * (deriv Complex.Gamma (1 - z) / Complex.Gamma (1 - z)) -
      1 / (π : ℂ) * (deriv Complex.Gamma z / Complex.Gamma z) =
      (Complex.Gamma z * deriv Complex.Gamma (1 - z) - deriv Complex.Gamma z * Complex.Gamma (1 - z)) /
        (π * (Complex.Gamma z * Complex.Gamma (1 - z))) := by
    field_simp
  rw [e2, e1, hP]
  field_simp
