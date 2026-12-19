import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# A one-cusped Coxeter polytope in dimension greater than four

Source: https://mathoverflow.net/questions/460867
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the higher-dimensional existence question. In the Klein ball, the projective closure
of a finite-volume hyperbolic polytope is a Euclidean polytope with all vertices in the closed ball.
A facet is unbounded exactly when it contains the ideal vertex. Minkowski inner products of
unit outward normals encode the dihedral angles of facets that meet in hyperbolic space.
-/

namespace OMA.S_mo_460867

open scoped RealInnerProductSpace
open Set

abbrev Klein (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The section of the polytope by the affine hyperplane with normal a and offset b. -/
def face {n : ℕ} (P : Set (Klein n)) (a : Klein n) (b : ℝ) : Set (Klein n) :=
  {x ∈ P | ⟪a, x⟫ = b}

/-- A supporting hyperplane defining a facet, normalized in the Lorentz form. -/
def IsFacet {n : ℕ} (P : Set (Klein n)) (a : Klein n) (b : ℝ) : Prop :=
  ‖a‖ ^ 2 - b ^ 2 = 1 ∧
  (∀ x ∈ P, ⟪a, x⟫ ≤ b) ∧
  Module.finrank ℝ (vectorSpan ℝ (face P a b)) + 1 = n

/-- Coxeter angles, with an even denominator at bounded–unbounded facet intersections. -/
def IsCoxeter {n : ℕ} (P : Set (Klein n)) (v : Klein n) : Prop :=
  ∀ (a a' : Klein n) (b b' : ℝ),
    IsFacet P a b → IsFacet P a' b' → (a, b) ≠ (a', b') →
    (∃ x ∈ face P a b ∩ face P a' b', ‖x‖ < 1) →
    ∃ m : ℕ, 2 ≤ m ∧
      ⟪a, a'⟫ - b * b' = -Real.cos (Real.pi / m) ∧
      (¬ (v ∈ face P a b ↔ v ∈ face P a' b') → Even m)

theorem main : ∃ n : ℕ, 4 < n ∧ ∃ (V : Finset (Klein n)) (v : Klein n),
    let P := convexHull ℝ (V : Set (Klein n))
    (interior P).Nonempty ∧ P ⊆ Metric.closedBall 0 1 ∧
      P ∩ Metric.sphere 0 1 = {v} ∧ IsCoxeter P v := by
  sorry

end OMA.S_mo_460867
