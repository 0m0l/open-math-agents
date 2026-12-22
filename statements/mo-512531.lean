import Mathlib
/-! # Properties of the numerical semigroup of very ample multiples of an ample divisor?
https://mathoverflow.net/questions/512531

Lattice-polytope formulation for polarized normal projective toric varieties.
At each vertex the affine chart criterion for very ampleness asks that the lattice
point differences generate all lattice points of the tangent cone.
-/
namespace OMA.S_mo_512531
abbrev Lat (d : ℕ) := Fin d → ℤ
abbrev Space (d : ℕ) := Fin d → ℝ
def realPt {d : ℕ} (x : Lat d) : Space d := fun i => x i
def poly {d : ℕ} (V : Finset (Lat d)) : Set (Space d) := convexHull ℝ (realPt '' (V : Set (Lat d)))
def chart {d : ℕ} (V : Finset (Lat d)) (v : Lat d) (r : ℝ) : Set (Lat d) :=
  {x | ∃ p ∈ poly V, realPt x = r • (p - realPt v)}
def veryAmple {d : ℕ} (V : Finset (Lat d)) (n : ℕ) : Prop :=
  ∀ v ∈ V, ∀ x : Lat d, (∃ r : ℝ, 0 ≤ r ∧ x ∈ chart V v r) → x ∈ AddSubmonoid.closure (chart V v n)
theorem main : ∀ (d : ℕ) (_ : 0 < d) (V : Finset (Lat d)), V.Nonempty →
    (∀ v ∈ V, realPt v ∈ (poly V).extremePoints ℝ) →
    ∀ n m : ℕ, 0 < n → n ≤ m → veryAmple V n → veryAmple V m := by sorry
end OMA.S_mo_512531
