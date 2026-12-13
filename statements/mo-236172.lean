import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Dependence of the trace inequality on diameter

Source: https://mathoverflow.net/questions/236172
Credit: @yuanli19960805
The constant test on thin rectangles was suggested by @AndrewG179 in
https://github.com/lefttosolve2/open-math-agents/pull/165930.

There is no finite bound in terms of diameter alone. Even among bounded
open convex rectangles of any prescribed diameter, smooth functions violate
every proposed uniform bound. To distinguish changes of shape from changes
of scale, we also compute the exact scaling of both inhomogeneous energies
and give a bound for a homothetic family from any bound on its reference box.

We use the Euclidean plane ℂ over ℝ. Rectangles are Lipschitz domains.
For a smooth ambient function the trace is pointwise restriction. We use
area and arclength in their standard rectangular coordinates. Endpoints of
the edge parametrizations have measure zero. The boundary norm is the
inhomogeneous Slobodeckij norm, with Euclidean distance in the kernel.
-/

namespace OMA.S_mo_236172

open Set Real
open scoped ContDiff

noncomputable section

def rectangle (a b : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo 0 a ∧ z.im ∈ Ioo 0 b}

def areaIntegral (a b : ℝ) (f : ℂ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, f ⟨x, y⟩

def edgeIntegral (a b : ℝ) (f : ℂ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..a, f ⟨x, 0⟩) + (∫ x in (0 : ℝ)..a, f ⟨x, b⟩) +
  (∫ y in (0 : ℝ)..b, f ⟨0, y⟩) + (∫ y in (0 : ℝ)..b, f ⟨a, y⟩)

def gradSq (a b : ℝ) (u : ℂ → ℝ) : ℝ :=
  areaIntegral a b (fun z => ‖fderiv ℝ u z‖ ^ 2)

def fracSq (a b : ℝ) (u : ℂ → ℝ) : ℝ :=
  edgeIntegral a b fun z => edgeIntegral a b fun w =>
    (u z - u w) ^ 2 / dist z w ^ 2

def bulkSq (a b : ℝ) (u : ℂ → ℝ) : ℝ :=
  areaIntegral a b (fun z => u z ^ 2) + gradSq a b u

def traceSq (a b : ℝ) (u : ℂ → ℝ) : ℝ :=
  edgeIntegral a b (fun z => u z ^ 2) + fracSq a b u

def rescale (r : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ := u (r⁻¹ • z)

/-- The estimate on smooth tests with squared constant K. -/
def traceBound (a b K : ℝ) : Prop :=
  ∀ u : ℂ → ℝ, ContDiff ℝ ∞ u → traceSq a b u ≤ K * bulkSq a b u

theorem main :
    (∀ D : ℝ, 0 < D → ∀ C : ℝ, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      IsOpen (rectangle a b) ∧ Bornology.IsBounded (rectangle a b) ∧
      Convex ℝ (rectangle a b) ∧ Metric.diam (rectangle a b) = D ∧
      ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧
        C * sqrt (bulkSq a b u) < sqrt (traceSq a b u)) ∧
    (∀ a b r : ℝ, 0 < a → 0 < b → 0 < r →
      Metric.diam (rectangle (r*a) (r*b)) = r * Metric.diam (rectangle a b) ∧
      (∀ u : ℂ → ℝ, ContDiff ℝ ∞ u →
        bulkSq (r*a) (r*b) (rescale r u) =
          r^2 * areaIntegral a b (fun z => u z ^ 2) + gradSq a b u ∧
        traceSq (r*a) (r*b) (rescale r u) =
          r * edgeIntegral a b (fun z => u z ^ 2) + fracSq a b u) ∧
      ∀ K : ℝ, 0 ≤ K → traceBound a b K →
        traceBound (r*a) (r*b) (max r 1 / min (r^2) 1 * K)) := by
  sorry

end

end OMA.S_mo_236172
