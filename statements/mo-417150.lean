import Mathlib

/-!
# A one-step root finder of order at least five

Source: https://mathoverflow.net/questions/417150

The update uses three Newton corrections within a single iteration. It depends on the
current iterate, with no history of previous iterates. For a twice continuously
differentiable real function and a simple root, the local error bound has order eight.
-/

namespace OMA.S_mo_417150

noncomputable def correction (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / deriv f x

noncomputable def update (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  correction f (correction f (correction f x))

theorem main : ∀ (f : ℝ → ℝ) (r : ℝ),
    ContDiff ℝ 2 f → f r = 0 → deriv f r ≠ 0 →
    ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, |x - r| < δ →
      |update f x - r| ≤ C * |x - r| ^ 8 ∧
      |update f x - r| ≤ |x - r| / 2 := by
  sorry

end OMA.S_mo_417150
