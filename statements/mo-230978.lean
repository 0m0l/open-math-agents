import Mathlib

/-!
Source: https://mathoverflow.net/questions/230978
Credit: @Kay0k1

Four-point obstruction for the rank-two apartment model: any distance containing arbitrarily large l1 squares fails every uniform four-point hyperbolicity bound. Applies to product-tree flats, not a classification of higher rank groups.
-/

namespace OMA.S_mo_230978

theorem main :
  ∀ (X : Type) (d : X → X → ℝ),
    (∀ r : ℝ, 0 < r → ∃ a b c e : X, d a c = 2*r ∧ d b e = 2*r ∧
      d a b = r ∧ d c e = r ∧ d a e = r ∧ d b c = r) →
    ¬ ∃ δ : ℝ, 0 ≤ δ ∧ ∀ a b c e, d a c + d b e ≤
      max (d a b + d c e) (d a e + d b c) + 2*δ := by
  sorry

end OMA.S_mo_230978
