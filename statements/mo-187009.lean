import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Paths to zeros and the regular-value degree

Source: https://mathoverflow.net/questions/187009
Question by Sridhar Ramesh on MathOverflow, CC BY-SA.
Credit: @yuanli19960805

Fix any common regular value of the boundary map and the normalized
extension away from its zeros. Choose orthonormal coordinates with
this value on the first positive coordinate axis. The domain is the
unit ball of ℝ^(n+1), and the boundary map is the restriction of g to
its sphere. We take a C¹ extension to ambient space. The inverse
function theorem only needs C¹ regularity near the ball.

The remaining n coordinates give local target coordinates at the
chosen value. At a boundary hit the determinant with first row
D(‖x‖²) gives the local degree sign by the outward-normal-first
orientation convention. In the interior, full rank of the last n
rows means there exists a first row making the determinant nonzero.

We count boundary hits from which a path in the regular fiber can
approach a zero arbitrarily closely. The zero is independent of the
requested tolerance. This formulation allows a nonisolated zero
set and makes no uniqueness assertion about limit points.
-/

namespace OMA.S_mo_187009

open Set Filter Metric
open scoped Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

variable {n : ℕ}

/-- The chosen common regular direction is the first coordinate vector. -/
noncomputable def axis (n : ℕ) : Space n := EuclideanSpace.single 0 1

noncomputable def radiusSq (x : Space n) : ℝ := ‖x‖ ^ 2

/-- Remove the first coordinate of the extension. -/
noncomputable def transverse (g : Space n → Space n) (x : Space n) : Space n :=
  g x - g x 0 • axis n

/-- The preimage of the selected direction under g / ‖g‖, including
the initial points on the sphere and excluding the zeros of g. -/
def fiber (g : Space n → Space n) : Set (Space n) :=
  {x | radiusSq x ≤ 1 ∧ 0 < g x 0 ∧ transverse g x = 0}

def boundary (g : Space n → Space n) : Set (Space n) :=
  {x | x ∈ fiber g ∧ radiusSq x = 1}

/-- Determinant of Dg with its first row replaced by the linear form L. -/
noncomputable def jac (g : Space n → Space n) (x : Space n) (L : Space n →L[ℝ] ℝ) : ℝ :=
  LinearMap.det ((fderiv ℝ (transverse g) x + L.smulRight (axis n)).toLinearMap)

/-- Full rank of the transverse derivative in the ball and of its
restriction to the tangent space on the boundary. -/
def Regular (g : Space n → Space n) : Prop :=
  ∀ x ∈ fiber g, (∃ L, jac g x L ≠ 0) ∧
    (radiusSq x = 1 → jac g x (fderiv ℝ radiusSq x) ≠ 0)

/-- Boundary hits of the selected orientation, for sign 1 or -1. -/
def hits (g : Space n → Space n) (s : ℝ) : Set (Space n) :=
  {x | x ∈ boundary g ∧ 0 < s * jac g x (fderiv ℝ radiusSq x)}

/-- Regular-value definition of the degree of the boundary map. -/
noncomputable def degree (g : Space n → Space n) : ℤ :=
  ((hits g 1).ncard : ℤ) - (hits g (-1)).ncard

/-- Starting points from which paths in the fiber come arbitrarily
close to one particular zero. -/
def successful (g : Space n → Space n) : Set (Space n) :=
  {x | ∃ z ∈ closure (pathComponentIn (fiber g) x), g z = 0}

theorem main : ∀ (n : ℕ) (g : Space n → Space n), ContDiff ℝ 1 g →
    (∀ x : Space n, ‖x‖ = 1 → ‖g x‖ = 1) → Regular g →
      (degree g).natAbs ≤ (boundary g ∩ successful g).ncard ∧
      (degree g ≠ 0 → ∃ x ∈ boundary g, ∃ z, g z = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ y, JoinedIn (fiber g) x y ∧ dist y z < ε) := by
  sorry

end OMA.S_mo_187009
