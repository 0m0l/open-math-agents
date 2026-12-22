import OMAStatements.S_mo_483610
import Mathlib

open OMA.S_mo_483610

theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  intro C c₁ c₂ c₃ f hf
  constructor
  · rw [hf 0]
    ring
  · intro x
    have hfun : f = fun y : ℝ => c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + C := funext hf
    have hderiv : deriv f = fun y : ℝ => 3 * c₃ * y ^ 2 + 2 * c₂ * y + c₁ := by
      rw [hfun]
      funext y
      repeat rw [deriv_fun_add]
      · simp
        ring
      all_goals fun_prop
    rw [hf x, hf (x / 2), hderiv]
    ring
