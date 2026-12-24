import Mathlib

/-!
# Integral of a quadratic on a polygon (variations of discrete surfaces)

Source: https://mathoverflow.net/questions/88799
Credit: @marcusbuffett
-/

namespace OMA.S_mo_88799

open scoped BigOperators

open MeasureTheory

/-- Choose three noncollinear edge midpoints of the polygon as an affine
basis. Integrating once the products of the three barycentric coordinate
functions gives the coefficients of the formula for every pair of affine
functions on that polygon. Any admissible choice of edges yields the same
answer. -/
theorem main : ∀ (P : Set (ℝ × ℝ)), IsCompact P →
    ∀ (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) (f g : (ℝ × ℝ) →ᵃ[ℝ] ℝ),
      (∫ x in P, f x * g x) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (f (b i) * g (b j)) * (∫ x in P, b.coord i x * b.coord j x) := by sorry

end OMA.S_mo_88799
