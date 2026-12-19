import OMAStatements.S_mo_14189
import Mathlib

/-!
Both sides of the rescaled equation are the corresponding sides of the original equation
multiplied by the nonzero constant `c₁ ^ n₁ * c₂ ^ n₂ * c₃ ^ n₃`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_14189.main := by
  intro f g₁ g₂ g₃ n₁ n₂ n₃ c₁ c₂ c₃ h1 h2 h3
  have hc : c₁ ^ n₁ * c₂ ^ n₂ * c₃ ^ n₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
  constructor
  · intro h s
    have h4 := h s
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow] at h4
    apply mul_left_cancel₀ hc
    linear_combination h4
  · intro h s
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    linear_combination (c₁ ^ n₁ * c₂ ^ n₂ * c₃ ^ n₃) * h s
