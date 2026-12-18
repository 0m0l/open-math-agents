import Mathlib

/-!
# Additive images of lattices: can many points of a ball share one circle?

Source: https://mathoverflow.net/questions/511552

Let k >= 2 and let pi be a linear map from R^k to the Euclidean plane which is injective on
the integer lattice Z^k. Let f be a norm on R^k. For a large radius S, look at the lattice
points v with f v <= S and count, for each r, how many of them satisfy the Euclidean norm of
pi v equal to r; let M(S) be the largest of these counts, that is, the maximal multiplicity
of a circle of radius r around the origin for the images of the lattice points in the ball.
The post asks: is it possible that limsup_{S to infinity} log M(S) / log S > 0? Such a
configuration would give lower bounds of the form n^(1+c) for the Erdos unit distance
problem. The limsup is expected to be independent of the choice of the norm, since all norms
on a fixed R^k are equivalent.

This file states the question as the existence of k, pi and a norm with a positive limsup.
-/

namespace OMA.S_mo_511552

/-- `IsNorm f` says that the function `f` is a norm on the vector space `Fin k → ℝ`. -/
def IsNorm {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x = 0) ∧
    (∀ x y, f (x + y) ≤ f x + f y) ∧
    (∀ (a : ℝ) (x : Fin k → ℝ), f (a • x) = |a| * f x)

/-- The maximal multiplicity of a radius among the images under `pi` of the lattice points
`v` with `f v ≤ S`: the supremum over all radii `r` of the number of such `v` whose image
has Euclidean norm `r`. -/
noncomputable def M {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (pi : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (S : ℕ) : ENNReal :=
  ⨆ r : ℝ, (Nat.card {v : Fin k → ℤ //
    f (fun i => (v i : ℝ)) ≤ (S : ℝ) ∧ ‖pi (fun i => (v i : ℝ))‖ = r} : ENNReal)

theorem main : ∃ k : ℕ, 2 ≤ k ∧
    ∃ pi : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Injective (fun v : Fin k → ℤ => pi (fun i => (v i : ℝ))) ∧
      ∃ f : (Fin k → ℝ) → ℝ, IsNorm f ∧
        0 < Filter.limsup
          (fun S : ℕ => Real.log ((M f pi S).toReal) / Real.log (S : ℝ))
          Filter.atTop := by
  sorry

end OMA.S_mo_511552
