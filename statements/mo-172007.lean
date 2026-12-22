import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-!
# Nonattainment on a complete narrowing cylinder
Source: https://mathoverflow.net/questions/172007
The compactness issue in the noncompact case matters for the proposed
existence argument at https://mathoverflow.net/a/435543.

Use the circle of coordinate length one and the metric on ℝ×S¹
  a(x)² dx² + a(x)⁻² dθ²,   a(x)=1+x².
It is complete (distance controls x and finite strips are compact).
The volume measure is dx dθ and a latitude has length 1/a. For arc
length s in the meridian, d/ds=a⁻¹ d/dx, so the warped product
formula gives K=-(d/dx)((1/a)'/a). We verify both differentiations
and a global lower bound. Thus this smooth surface is an Alexandrov
space with curvature bounded below.

We quantify over the family U of relatively compact open competitors
of finite boundary length (infinite lengths can be discarded). Use only
the two elementary perimeter inputs below: the lengths of the two ends
of an open strip, and the flux inequality for x ∂x, whose divergence
is 1 and norm is |x|a(x). In the latter one can cut off just outside
the compact closure and use Gauss-Green: perimeter is bounded above
by Hausdorff boundary length, so no regularity of minimizers is assumed.
The conclusion works for either perimeter convention. For EVERY
prescribed positive area the infimum is zero and unattained.
-/

open MeasureTheory Set
namespace OMA.S_mo_172007

noncomputable def a (x : ℝ) := 1+x^2
noncomputable def w (x : ℝ) := 1 / a x
noncomputable def slope (x : ℝ) := -2*x/(a x)^3

theorem main : (∀ x : ℝ, HasDerivAt w (a x*slope x) x ∧
    HasDerivAt slope ((10*x^2-2)/(a x)^4) x ∧ -10 ≤ (2-10*x^2)/(a x)^4) ∧
    ∀ {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (U : Set (Set (ℝ × S))) (P : Set (ℝ × S) → ℝ),
      (∀ l r : ℝ, l < r → (Ioo l r ×ˢ (univ : Set S)) ∈ U ∧
        P (Ioo l r ×ˢ univ) = w l + w r) →
      (∀ D ∈ U, ∃ R : ℝ, 0 < R ∧ ∀ z ∈ D, |z.1| ≤ R) →
      (∀ D ∈ U, ∀ B : ℝ, 0 < B → (∀ z ∈ D, |z.1| * a z.1 ≤ B) →
        (volume.prod ν).real D ≤ B * P D) →
      ∀ v : ℝ, 0 < v →
      let costs := {p : ℝ | ∃ D ∈ U, (volume.prod ν).real D = v ∧ P D = p}
      sInf costs = 0 ∧ 0 ∉ costs := by
  sorry

end OMA.S_mo_172007
