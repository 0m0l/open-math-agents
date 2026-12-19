import Mathlib

/-! Source: https://mathoverflow.net/questions/372406 -/

namespace OMA.S_mo_372406

abbrev Circle := AddCircle (1 : ℝ)

/-- The twofold circle covering is a local isometry when the domain has
twice the usual length scale. In dimension one its horizontal directions
are all tangent directions, so a horizontal lift is the covering path lift.
A once-around loop has distinct endpoints in every lift. -/
theorem main : ∃ f : Circle → Circle,
    IsCoveringMap f ∧
    (∀ a b : ℝ, |a - b| ≤ 1 / 4 →
      dist (f (a : Circle)) (f (b : Circle)) =
        2 * dist (a : Circle) (b : Circle)) ∧
    ∀ (x : Circle) (γ : unitInterval → Circle), Continuous γ →
      (∀ t, f (γ t) = x + ((t : ℝ) : Circle)) → γ 0 ≠ γ 1 := by sorry

end OMA.S_mo_372406
