import OMAStatements.S_mo_466305
import Mathlib

/-!
The difference of the two sides is A t^2 - B t + C, where A, B, C are the
differences of the three coefficient equations. Evaluating at t = 0, 1, -1
recovers C, A - B + C and A + B + C; conversely the three equations make the
difference vanish identically.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h1 + h2) / 2 - h0
    · linear_combination (h2 - h1) / 2
    · linear_combination h0
  · rintro ⟨e1, e2, e3⟩ t
    linear_combination t ^ 2 * e1 - t * e2 + e3
