import Mathlib

/-!
# Left-invariant Riemannian metric on the $\text{SL}_3(\mathbb{R})$ under right-translation

Source: https://mathoverflow.net/questions/294677
Credit: @marcusbuffett
-/

namespace OMA.S_mo_294677

open scoped BigOperators

abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) ℝ

/-- The obstruction works for every compatible left-invariant Riemannian
distance, using only continuity, separation, and left invariance. Even
arbitrarily small displacements can have a fixed positive size after
right translation. -/
theorem main : ∀ d : SL3 → SL3 → ℝ,
    Continuous (fun x => d x 1) →
    (∀ x y, 0 ≤ d x y) →
    (∀ x y, d x y = 0 ↔ x = y) →
    (∀ x y a, d (a * x) (a * y) = d x y) →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∃ x y : SL3, d x 1 < ε ∧ d (x * y) y = c := by
  sorry

end OMA.S_mo_294677
