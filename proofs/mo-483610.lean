import OMAStatements.S_mo_483610
import Mathlib

/-!
The cubic `f x = c₃ x³ + c₂ x² + c₁ x + C` has `f 0 = C` and derivative
`3 c₃ x² + 2 c₂ x + c₁`. Substituting into the left side of the equation, the coefficients of
`c₃ x³`, `c₂ x²`, `c₁ x` and `C` are `3 + 3/2 + 1/2 - 5`, `2 + 2 + 1 - 5`, `1 + 2 + 2 - 5` and
`1 + 4 - 5`, all zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  intro C c₁ c₂ c₃ f hf
  have hfun : f = fun x => c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + C := funext hf
  have hd : ∀ x : ℝ, deriv f x = 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
    intro x
    have h : HasDerivAt (fun y : ℝ => c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + C)
        (c₃ * (3 * x ^ 2) + c₂ * (2 * x ^ 1) + c₁ * 1) x :=
      ((((hasDerivAt_pow 3 x).const_mul c₃).add ((hasDerivAt_pow 2 x).const_mul c₂)).add
        ((hasDerivAt_id' x).const_mul c₁)).add_const C
    rw [hfun, h.deriv]
    ring
  refine ⟨?_, fun x => ?_⟩
  · rw [hf]
    ring
  · simp only [hd, hf]
    ring
