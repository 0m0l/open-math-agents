import OMAStatements.S_mo_381282
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set z : ℂ := x / π with hz
  have hpz : (π : ℂ) * z = x := by rw [hz]; field_simp
  have hprod : Complex.Gamma z * Complex.Gamma (1 - z) ≠ 0 := by
    rw [Complex.Gamma_mul_Gamma_one_sub, hpz]; exact div_ne_zero hpi hx
  have hg1 : Complex.Gamma z ≠ 0 := left_ne_zero_of_mul hprod
  have hg2 : Complex.Gamma (1 - z) ≠ 0 := right_ne_zero_of_mul hprod
  have hnp : ∀ s : ℂ, Complex.Gamma s ≠ 0 → ∀ m : ℕ, s ≠ -m := by
    intro s hs m hm
    rw [hm, Complex.Gamma_neg_nat_eq_zero] at hs
    exact hs rfl
  have hd1 := (Complex.differentiableAt_Gamma z (hnp z hg1)).hasDerivAt
  have hd2 := (Complex.differentiableAt_Gamma (1 - z) (hnp _ hg2)).hasDerivAt
  have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hL : HasDerivAt (fun w => Complex.Gamma w * Complex.Gamma (1 - w))
      (deriv Complex.Gamma z * Complex.Gamma (1 - z) +
        Complex.Gamma z * (deriv Complex.Gamma (1 - z) * (-1))) z :=
    hd1.mul (hd2.comp z hsub)
  have hmul : HasDerivAt (fun w : ℂ => (π : ℂ) * w) (π : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (π : ℂ)
  have hsin : HasDerivAt (fun w : ℂ => Complex.sin ((π : ℂ) * w))
      (Complex.cos ((π : ℂ) * z) * π) z := (Complex.hasDerivAt_sin _).comp z hmul
  have hsx : Complex.sin ((π : ℂ) * z) ≠ 0 := by rw [hpz]; exact hx
  have hR : HasDerivAt (fun w : ℂ => (π : ℂ) / Complex.sin ((π : ℂ) * w))
      ((0 * Complex.sin ((π : ℂ) * z) - π * (Complex.cos ((π : ℂ) * z) * π)) /
        Complex.sin ((π : ℂ) * z) ^ 2) z :=
    (hasDerivAt_const z (π : ℂ)).div hsin hsx
  have hfun : (fun w => Complex.Gamma w * Complex.Gamma (1 - w)) =
      fun w : ℂ => (π : ℂ) / Complex.sin ((π : ℂ) * w) := funext Complex.Gamma_mul_Gamma_one_sub
  rw [hfun] at hL
  have heq := hL.unique hR
  have hval : Complex.Gamma z * Complex.Gamma (1 - z) = π / Complex.sin x := by
    rw [Complex.Gamma_mul_Gamma_one_sub, hpz]
  rw [hpz] at heq
  have hA : deriv Complex.Gamma z * Complex.Gamma (1 - z) -
      Complex.Gamma z * deriv Complex.Gamma (1 - z) =
      -(π : ℂ) ^ 2 * Complex.cos x / Complex.sin x ^ 2 := by
    linear_combination heq
  have hsplit : deriv Complex.Gamma (1 - z) / Complex.Gamma (1 - z) -
      deriv Complex.Gamma z / Complex.Gamma z =
      -(deriv Complex.Gamma z * Complex.Gamma (1 - z) -
        Complex.Gamma z * deriv Complex.Gamma (1 - z)) /
        (Complex.Gamma z * Complex.Gamma (1 - z)) := by
    field_simp
    ring_nf
  have key : deriv Complex.Gamma (1 - z) / Complex.Gamma (1 - z) -
      deriv Complex.Gamma z / Complex.Gamma z = π * (Complex.cos x / Complex.sin x) := by
    rw [hsplit, hA, hval]
    field_simp
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, Complex.cot_eq_cos_div_sin]
  rw [← mul_sub, key]
  field_simp
