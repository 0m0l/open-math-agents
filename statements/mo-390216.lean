import Mathlib

/-!
Source: https://mathoverflow.net/questions/390216
Credit: @Kay0k1

Ambient extension for two ordered moving points in the real line (the zero-sphere). Continuous endpoint paths starting at zero and one give a jointly continuous family of affine bijections.
-/

namespace OMA.S_mo_390216

theorem main :
  ∀ a b : ℝ → ℝ, Continuous a → Continuous b → a 0 = 0 → b 0 = 1 →
    (∀ t, a t < b t) → ∃ F : ℝ × ℝ → ℝ, Continuous F ∧
    (∀ x, F (0,x) = x) ∧ (∀ t, F (t,0) = a t ∧ F (t,1) = b t ∧
    Function.Bijective (fun x => F (t,x))) := by
  sorry

end OMA.S_mo_390216
