import OMAStatements.S_mo_340080
import Mathlib

open OMA.S_mo_340080 in
theorem OMA.solution : type_of% @OMA.S_mo_340080.main := by
  intro F hF
  refine ⟨fun z => F z + Complex.sin ((Real.pi : ℂ) * z) ^ 2, ?_, ?_, ?_, ?_⟩
  · first
      | exact hF.add (((differentiable_const _).mul differentiable_id).csin.pow 2)
      | fun_prop
  · intro h
    have h1 : F (1 / 2) + Complex.sin ((Real.pi : ℂ) * (1 / 2)) ^ 2 = F (1 / 2) := congrFun h (1 / 2)
    have h2 : Complex.sin ((Real.pi : ℂ) * (1 / 2)) = 1 := by
      rw [show (Real.pi : ℂ) * (1 / 2) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
    rw [h2] at h1
    simp at h1
  · intro n
    show F (n : ℂ) + Complex.sin ((Real.pi : ℂ) * (n : ℂ)) ^ 2 = F (n : ℂ)
    have h2 : Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
      rw [mul_comm]
      exact Complex.sin_int_mul_pi n
    rw [h2]
    ring
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    have h2 : Complex.sin ((Real.pi : ℂ) * (-(x : ℂ) * Complex.I))
        = -Complex.sin ((Real.pi : ℂ) * ((x : ℂ) * Complex.I)) := by
      rw [show (Real.pi : ℂ) * (-(x : ℂ) * Complex.I) = -((Real.pi : ℂ) * ((x : ℂ) * Complex.I)) by ring,
        Complex.sin_neg]
    rw [h2]
    ring
