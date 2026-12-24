import Mathlib

/-!
# Irreducible vertex-transitive simplicial polytopes

Source: https://mathoverflow.net/questions/386403

The final question asks whether there are any irreducible examples aside from regular
polytopes. We formalize an affirmative answer in the Euclidean plane: there exists a
full-dimensional convex polygon whose Euclidean symmetry group acts transitively on
its vertices and irreducibly on the plane, and which is geometrically nonregular.
The example has unequal edge lengths, so it is not even edge-transitive.

We use Cartesian coordinates and the squared Euclidean distance. The linear isometries
that preserve the vertex set already witness both transitivity and irreducibility.
The simplicial condition is witnessed by the absence of three distinct collinear vertices.
-/

namespace OMA.S_mo_386403

abbrev Plane := ℝ × ℝ

/-- The square of the Euclidean distance in Cartesian coordinates. -/
def sqDist (p q : Plane) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- A linear Euclidean symmetry of the vertex set. -/
def Symmetry (V : Set Plane) (g : Plane ≃ₗ[ℝ] Plane) : Prop :=
  (∀ p q, sqDist (g p) (g q) = sqDist p q) ∧ g '' V = V

/-- Adjacent vertices are the two vertices on a supporting line. -/
def Edge (V : Set Plane) (p q : Plane) : Prop :=
  p ∈ V ∧ q ∈ V ∧ p ≠ q ∧
    ∃ f : Plane →ₗ[ℝ] ℝ, ∃ a : ℝ, f ≠ 0 ∧
      (∀ z ∈ V, f z ≤ a) ∧ {z ∈ V | f z = a} = {p, q}

theorem main :
    ∃ V : Set Plane, V.Finite ∧
      (convexHull ℝ V).extremePoints ℝ = V ∧
      affineSpan ℝ V = ⊤ ∧
      (∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p, q, r} : Set Plane)) ∧
      (∀ p ∈ V, ∀ q ∈ V, ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g ∧ g p = q) ∧
      (∀ W : Submodule ℝ Plane,
        (∀ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g → ∀ x ∈ W, g x ∈ W) →
          W = ⊥ ∨ W = ⊤) ∧
      (∃ p q r s, Edge V p q ∧ Edge V r s ∧ sqDist p q ≠ sqDist r s) := by
  sorry

end OMA.S_mo_386403
