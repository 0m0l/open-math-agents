import OMAStatements.S_mo_312885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312885.main := by
  refine ⟨fun R a hR ha => ?_, fun R hR => ?_⟩
  · intro f area rim
    have hRne : R ≠ 0 := hR.ne'
    have hint : ∫ r in (0:ℝ)..a, f r = R ^ 2 * (Real.cosh (a / R) - 1) := by
      have hd : ∀ x ∈ Set.uIcc (0:ℝ) a, HasDerivAt (fun r => R ^ 2 * Real.cosh (r / R)) (f x) x := by
        intro x _
        have := ((hasDerivAt_id' x).div_const R).cosh.const_mul (R ^ 2)
        refine this.congr_deriv ?_
        show R ^ 2 * (Real.sinh (x / R) * (1 / R)) = R * Real.sinh (x / R)
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · simp; ring
      · apply Continuous.intervalIntegrable
        simp only [f]; fun_prop
    have hderiv : deriv f a = Real.cosh (a / R) := by
      have := ((hasDerivAt_id a).div_const R).sinh.const_mul R
      rw [show f = fun r => R * Real.sinh (id r / R) from rfl, this.deriv]
      field_simp
      rfl
    have hsinh : 0 < Real.sinh (a / R) := Real.sinh_pos_iff.mpr (by positivity)
    have hfa : f a = R * Real.sinh (a / R) := rfl
    have e1 : (-1 / R ^ 2) * area = 2 * Real.pi * (1 - Real.cosh (a / R)) := by
      simp only [area, hint]; field_simp; ring
    have e2 : (deriv f a / f a) * rim = 2 * Real.pi * Real.cosh (a / R) := by
      simp only [rim, hderiv, hfa]; field_simp
    refine ⟨e1, e2, ?_⟩
    rw [e1, e2]; ring
  · refine ⟨R * Real.log 2, by positivity, ?_, ?_⟩
    · have : Real.cosh (R * Real.log 2 / R) = 5 / 4 := by
        rw [mul_div_cancel_left₀ _ hR.ne', Real.cosh_eq, Real.exp_log (by norm_num), Real.exp_neg,
          Real.exp_log (by norm_num)]
        norm_num
      rw [this]; ring
    · have : Real.cosh (R * Real.log 2 / R) = 5 / 4 := by
        rw [mul_div_cancel_left₀ _ hR.ne', Real.cosh_eq, Real.exp_log (by norm_num), Real.exp_neg,
          Real.exp_log (by norm_num)]
        norm_num
      rw [this]; ring
