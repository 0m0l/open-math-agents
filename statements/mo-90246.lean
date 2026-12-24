import Mathlib

/-!
# Theorems equivalent to the parallel postulate: angle sum of a triangle

Source: https://mathoverflow.net/questions/90246
Credit: @TeranUpchurch

The source (James Propp) asks for a good survey article listing all
theorems of Euclidean geometry equivalent to the parallel postulate.
The sole answer points to Theorem 23.7 of George E. Martin, The
Foundations of Geometry and the Non-Euclidean Plane (a list of such
theorems; see also the Wikipedia article on the parallel postulate,
logically equivalent properties).

Reading choice: this statement formalizes one canonical item of that
list in Mathlib's Euclidean model: the sum of the angles of a
(non-collinear) triangle equals `Real.pi`.  In absolute (neutral)
geometry, this property for all triangles is equivalent to the
parallel postulate (Legendre).  Here it is asserted in Euclidean
affine spaces over a real inner product space, where it is a theorem;
the equivalence proof in neutral geometry and the full survey list
are not encoded.  The points are points of a Euclidean affine space
`P` over the inner product space `V`, angles are Mathlib's
angle-at-point `∠`, and the triangle is assumed non-collinear, as in
the classical statement.  The extra hypothesis `p₂ ≠ p₁` matches the
form of the corresponding Mathlib lemma and is implied by
non-collinearity.
-/

open scoped EuclideanGeometry

namespace OMA.S_mo_90246

theorem main : ∀ (V P : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {p₁ p₂ : P}, p₂ ≠ p₁ → ∀ p₃ : P,
    ¬Collinear ℝ ({p₁, p₂, p₃} : Set P) →
    ∠ p₁ p₂ p₃ + ∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂ = Real.pi := by
  sorry

end OMA.S_mo_90246
