import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Space curves and their curvature-torsion plots

Source: https://mathoverflow.net/questions/153567
Question by Manfred Weis on MathOverflow, CC BY-SA.
Credit: @yuanli19960805

We interpret fractal dimension as Hausdorff dimension, and space filling
as containing a nonempty open set. This includes covering all possible
pairs of positive curvature and real torsion.

The classical version uses unit speed and three derivatives. Curvature
is differentiable wherever positive. The obstruction to filling the plane
requires no regularity of torsion. Three derivatives alone need not
give differentiable torsion. For a C³ curve the usual
torsion is continuous at positive curvature, and the stronger C⁴ hypothesis
gives a dimension bound for the plot. In particular a classical space
filling example has no possible enclosing radius or self-intersection
behavior because there is no such example.

The update proposes that the same parameter measure arc length on both
curves. The second assertion treats that proposal even for nonsmooth
curves, independently of the existence of a Frenet frame.
-/

namespace OMA.S_mo_153567

open Set Filter MeasureTheory
open scoped Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def UnitSpeed (γ : ℝ → Space) : Prop :=
  Differentiable ℝ γ ∧ ∀ s, ‖deriv γ s‖ = 1

noncomputable def curvature (γ : ℝ → Space) (s : ℝ) := ‖deriv (deriv γ) s‖

/-- The scalar triple product of three vectors in Euclidean space. -/
noncomputable def triple (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) +
  u 1 * (v 2 * w 0 - v 0 * w 2) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- For a unit-speed curve the denominator is the squared norm of
γ' × γ''. The value at zero curvature is set to zero. -/
noncomputable def torsion (γ : ℝ → Space) (s : ℝ) : ℝ :=
  triple (deriv γ s) (deriv (deriv γ) s) (deriv (deriv (deriv γ)) s) /
    (curvature γ s)^2

noncomputable def point (x y : ℝ) : Plane := !₂[x,y]

noncomputable def plot (γ : ℝ → Space) (s : ℝ) : Plane :=
  point (curvature γ s) (torsion γ s)

/-- Arc length on each compact interval equals the parameter increment. -/
def ByLength {E : Type} [MetricSpace E] (f : ℝ → E) : Prop :=
  ∀ a b : ℝ, a ≤ b → eVariationOn f (Icc a b) = ENNReal.ofReal (b-a)

theorem main :
    (∀ γ : ℝ → Space, UnitSpeed γ → dimH (range γ) = 1 ∧
      (Differentiable ℝ (deriv γ) → Differentiable ℝ (deriv (deriv γ)) →
        (∀ s, 0 < curvature γ s → DifferentiableAt ℝ (curvature γ) s) ∧
          interior (range (plot γ)) = ∅) ∧
      (ContDiff ℝ 3 γ → ∀ s, 0 < curvature γ s → ContinuousAt (torsion γ) s) ∧
      (ContDiff ℝ 4 γ → dimH (range (plot γ)) ≤ 1)) ∧
    (∀ (γ : ℝ → Space) (p : ℝ → Plane), ByLength γ → ByLength p →
      dimH (range γ) = 1 ∧ dimH (range p) = 1 ∧ interior (range p) = ∅) := by
  sorry

end OMA.S_mo_153567
