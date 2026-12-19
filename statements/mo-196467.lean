import Mathlib

/-!
# Two-dimensional sections of polyhedral cones

Source: https://mathoverflow.net/questions/196467
Credit: @pankajarm

What is stated: A convex cone in finite-dimensional Euclidean space `ℝ^n` is a polyhedral cone
if and only if its intersection with every two-dimensional affine subspace is a polyhedral set.
In particular, there does not exist a non-polyhedral convex cone whose two-dimensional affine
sections are all polyhedral.

Reading choices: The ambient space is finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin n)` for an arbitrary `n : ℕ`. A convex cone is a subset containing `0`
and closed under addition and multiplication by nonnegative real scalars. A polyhedral cone is
a finite intersection of homogeneous closed half-spaces `{x | f i x ≤ 0}`, and a polyhedral
set (modeling a polygon or region enclosed by a polygonal curve in a two-dimensional plane) is
a finite intersection of closed half-spaces `{x | f i x ≤ b i}`. Closedness of the cone is not
assumed a priori, as it follows from the closedness of all two-dimensional sections.

Asks left out: None; both the characterization question and the existence question for a
non-polyhedral counterexample are directly settled by the biconditional.

How it is settled: Proved (Klee 1959 / Mirkil 1957). Every polyhedral cone has polyhedral
two-dimensional sections; conversely, if every two-dimensional affine section of a convex cone
is polyhedral, then the cone is closed, its compact cross-sections (after quotienting the
lineality space) have closed radial cones at every point, hence finitely many extreme points,
and therefore the cone is polyhedral by Krein-Milman and Weyl-Minkowski.
-/

namespace OMA.S_mo_196467

/-- A subset of `ℝ^n` is a convex cone if it contains `0` and is closed under addition and
nonnegative scalar multiplication. -/
def IsConvexCone {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C

/-- A subset of `ℝ^n` is polyhedral if it is a finite intersection of closed half-spaces. -/
def IsPolyhedralSet {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
    S = ⋂ i, {x | f i x ≤ b i}

/-- A subset of `ℝ^n` is a polyhedral cone if it is a finite intersection of homogeneous closed
half-spaces. -/
def IsPolyhedralCone {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ),
    C = ⋂ i, {x | f i x ≤ 0}

theorem main :
    ∀ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))),
      IsConvexCone C →
      (IsPolyhedralCone C ↔
        ∀ (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
          Module.finrank ℝ P.direction = 2 →
          IsPolyhedralSet (C ∩ (P : Set (EuclideanSpace ℝ (Fin n))))) := by
  sorry

end OMA.S_mo_196467
