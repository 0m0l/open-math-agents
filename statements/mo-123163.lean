import Mathlib

/-!
Source: https://mathoverflow.net/questions/123163
Credit: @Kay0k1

Centered rectangles with side lengths a,b. The boundary integral of squared normal speed gives a positive metric and its perimeter gradient is (4/b,4/a). No general polytope space.
-/

namespace OMA.S_mo_123163

theorem main :
  ∀ a b : ℝ, 0 < a → 0 < b →
    let g := fun x y u v : ℝ => (b*x*u+a*y*v)/2
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < g x y x y) ∧
    (∀ u v, g (4/b) (4/a) u v = 2*(u+v)) := by
  sorry

end OMA.S_mo_123163
