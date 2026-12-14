import Mathlib

/-!
# Visibility from an even interior lattice point of a smooth polygon

Rémi Cr., MathOverflow question 244635, originally posted July 2016.
https://mathoverflow.net/questions/244635/a-question-about-smooth-convex-lattice-polygons

The author gives Christian Haase's counterexample to the initial question
and then asks about the additional divisibility conditions on the interior
polygon and on the point. The origin is the chosen corner after translation.

Lean statement by @masmt555 using Codex (gpt-6.2-astra).
-/

namespace OMA.S_mo_244635

abbrev Lattice := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def embed (u : Lattice) : Plane := ((u.1 : ℝ), (u.2 : ℝ))

def det (u v : Lattice) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The primitive lattice vector pointing in the direction of a nonzero vector. -/
def primitive (u : Lattice) : Lattice :=
  (u.1 / (Int.gcd u.1 u.2 : ℤ), u.2 / (Int.gcd u.1 u.2 : ℤ))

/-- The vertices are listed cyclically counterclockwise. Each supporting line
has every vertex other than its endpoints strictly to the left. Consecutive
primitive edge vectors have determinant of absolute value one. -/
def SmoothConvexVertices {m : ℕ} (v : Fin (m + 3) → Lattice) : Prop :=
  let edge := fun i => v (i + 1) - v i
  Function.Injective v ∧
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det (edge i) (v j - v i)) ∧
    ∀ i, (det (primitive (edge i)) (primitive (edge (i + 1)))).natAbs = 1

/-- The convex hull of the lattice points in the Euclidean interior of a polygon. -/
noncomputable def interiorPolygon (P : Set Plane) : Set Plane :=
  convexHull ℝ (embed '' (embed ⁻¹' interior P))

/-- Does every even interior point admit a primitive vector to a boundary
lattice point when the interior polygon is twice a lattice polygon about zero? -/
theorem main : ∀ (m : ℕ) (v : Fin (m + 3) → Lattice), SmoothConvexVertices v →
    let P := convexHull ℝ (Set.range (fun i => embed (v i)))
    let Q := interiorPolygon P
    (interior Q).Nonempty →
    (0 : Plane) ∈ Q.extremePoints ℝ →
    (∃ W : Finset Lattice, Q = convexHull ℝ ((fun w => (2 : ℝ) • embed w) '' (W : Set Lattice))) →
    ∀ M : Lattice, embed M ∈ interior P → Even M.1 → Even M.2 →
      ∃ B : Lattice, embed B ∈ frontier P ∧ Int.gcd (B.1 - M.1) (B.2 - M.2) = 1 := by
  sorry

end OMA.S_mo_244635
