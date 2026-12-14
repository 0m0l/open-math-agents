import OMAStatements.S_mo_52143
import Mathlib

/-!
Direct computation: the partial derivatives of c (x^2 + y^2 - 1) / (2 S) with S = d₁ + d₂ > 0
come from the power rule, the linear map t ↦ c t / S has derivative c / S, and on the unit
circle the numerator vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2
  dsimp only
  have hS : d₁ + d₂ ≠ 0 := by positivity
  have hS2 : 2 * (d₁ + d₂) ≠ 0 := by positivity
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y h => ?_⟩
  · refine (((((hasDerivAt_pow 2 x).add_const (y ^ 2)).sub_const 1).const_mul c).div_const
      (2 * (d₁ + d₂))).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, div_eq_div_iff hS2 hS]
    push_cast
    ring
  · refine (((((hasDerivAt_pow 2 y).const_add (x ^ 2)).sub_const 1).const_mul c).div_const
      (2 * (d₁ + d₂))).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, div_eq_div_iff hS2 hS]
    push_cast
    ring
  · rw [← add_mul, mul_div_cancel₀ c hS]
  · have := ((hasDerivAt_id' x).const_mul c).div_const (d₁ + d₂)
    rwa [mul_one] at this
  · have := ((hasDerivAt_id' y).const_mul c).div_const (d₁ + d₂)
    rwa [mul_one] at this
  · rw [h]
    simp
