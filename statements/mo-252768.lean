import Mathlib

/-! # What makes a geometric construction more or less stable?
https://mathoverflow.net/questions/252768

A precise local model of construction stability: the upper intersection of two
unit circles, together with the elementary fact that Lipschitz errors multiply
under successive construction steps.
-/
namespace OMA.S_mo_252768

noncomputable def height (d : ℝ) : ℝ := Real.sqrt (1 - d^2 / 4)

theorem main :
    (∀ d : ℝ, 0 < d → d ≤ 2 → ∀ x y : ℝ,
      (x^2 + y^2 = 1 ∧ (x-d)^2 + y^2 = 1 ∧ 0 ≤ y) ↔
        (x = d/2 ∧ y = height d)) ∧
    (∀ d : ℝ, 0 < d → d < 2 → ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ a b : ℝ, 0 < a → a ≤ 2 → 0 < b → b ≤ 2 →
        |a-d| < r → |b-d| < r → |height a - height b| ≤ C * |a-b|) ∧
    (∀ r C : ℝ, 0 < r → 0 ≤ C → ∃ a : ℝ, 0 < a ∧ a < 2 ∧
      |a-2| < r ∧ C * |a-2| < |height a - height 2|) ∧
    (∀ (f g : ℝ → ℝ) (A B : ℝ),
      (0 ≤ A ∧ 0 ≤ B) →
      (∀ x y, |f x - f y| ≤ A * |x-y|) →
      (∀ x y, |g x - g y| ≤ B * |x-y|) →
      ∀ x y, |g (f x) - g (f y)| ≤ (B*A) * |x-y|) := by sorry

end OMA.S_mo_252768
