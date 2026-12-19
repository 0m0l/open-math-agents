import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Tactic.LinearCombination

/-!
# MO 503647. Degree on the normalization and the integral Chern pairing

Use the cellular obstruction definition of the first Chern class of a complex
line bundle. A nonzero section on the one-skeleton, expressed in a frame on each
oriented two-cell, gives a boundary loop in ℂ*. The obstruction cochain assigns
its winding number to that cell. This definition applies to a triangulation
of a singular or noncompact complex variety. Cellular chains have finite support.

Triangulate compatibly with the proper curve and its singular points, lifting
the faces to its normalization. Orient the curve faces by their complex
orientation. The fundamental cycle pushes forward by adding these faces once.
A rational section on the normalization can be chosen nonzero and regular with
matching values at all branches over the finitely many singular points
(trivialize the line bundle over the semilocal ring at those points). Arrange
its divisor in face interiors, at most one point per face. Use the section on
the curve skeleton and extend over the other edges, possible since ℂ* is path
connected. Faces with a divisor point can be chosen to be small coordinate
discs. The remaining faces admit the section itself as frame.

In a coordinate disc a meromorphic section is z^m times a holomorphic unit.
The unit has a single-valued logarithm there. Rescale to the unit disc and
extend that logarithm continuously outside by radial retraction. The algebraic
valuation agrees with the analytic order since a uniformizer is a local
coordinate. We compute the order with Mathlib's meromorphicOrderAt. Independently
we compute the obstruction from an arbitrary continuous logarithm of the
boundary loop and prove equality by uniqueness of lifts through the exponential
covering. No ambient fundamental class or compactness of X is needed.
-/

namespace OMA.S_mo_503647

noncomputable section

def periodC : ℂ := 2 * Real.pi * Complex.I

def circleParam (t : ℝ) : ℂ := Complex.exp (t * periodC)

/-- A local expression in a frame on a disc of the normalization. -/
structure DiscSection where
  exponent : ℤ
  logUnit : ℂ → ℂ
  cont : Continuous logUnit
  analytic : AnalyticAt ℂ logUnit 0

def DiscSection.value (s : DiscSection) (z : ℂ) : ℂ :=
  z ^ s.exponent * Complex.exp (s.logUnit z)

/-- A logarithm lifted along the parametrized boundary, with coincident
exponential values at the two endpoints. -/
structure BoundaryLog where
  path : ℝ → ℂ
  cont : Continuous path
  closedExp : Complex.exp (path 1) = Complex.exp (path 0)

def winding (b : BoundaryLog) : ℤ :=
  Classical.choose (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)

def degree {I : Type} [Fintype I] (s : I → DiscSection) : ℤ :=
  ∑ i, (meromorphicOrderAt (s i).value 0).untopD 0

/-- Cellular Chern cochain on oriented ambient faces. -/
def obstruction {F : Type} (b : F → BoundaryLog) : FreeAbelianGroup F →+ ℤ :=
  FreeAbelianGroup.lift (fun j => winding (b j))

def curveChain {I F : Type} [Fintype I] (ν : I → F) : FreeAbelianGroup F :=
  ∑ i, FreeAbelianGroup.of (ν i)

theorem main :
    (∀ (s : DiscSection) (b : BoundaryLog),
      (∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) →
      meromorphicOrderAt s.value 0 = (winding b : WithTop ℤ)) ∧
    (∀ (I F : Type) [Fintype I] (ν : I → F) (s : I → DiscSection) (b : F → BoundaryLog),
      (∀ i (t : ℝ), Complex.exp ((b (ν i)).path t) = (s i).value (circleParam t)) →
      degree s = obstruction b (curveChain ν) ∧
      ∀ (B : AddSubgroup (FreeAbelianGroup F)),
        (∀ z ∈ B, obstruction b z = 0) →
        degree s ≠ 0 → ∀ k : ℤ, k ≠ 0 → k • curveChain ν ∉ B) := by
  sorry

end

end OMA.S_mo_503647
