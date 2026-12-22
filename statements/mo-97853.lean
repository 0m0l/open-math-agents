import Mathlib

/-!
# A simply connected compact planar set with total varifold curvature larger than `2π`

Source: https://mathoverflow.net/questions/97853

This answers the explicit question about compact, simply connected subsets with
finite boundary length and bounded generalized curvature. The author's comment
specifies rectifiable varifolds. The ambient space `ℂ` has the Euclidean metric.
We use the multiplicity-one boundary measure `hausdorffLength.restrict (frontier Ω)`.
At almost every boundary point the local chart identifies both the boundary and its
occupied side, so its tangent and outward unit normal are the ones used in the
first variation. The sign convention makes the curvature of a unit disk `+1`.
-/

open Set Metric MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_97853

noncomputable def hausdorffLength : Measure ℂ := Measure.hausdorffMeasure 1

noncomputable def boundaryLength (Ω : Set ℂ) : Measure ℂ :=
  hausdorffLength.restrict (frontier Ω)

def planeDot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- A local unit-circle chart with the occupied side and the corresponding tangent. -/
def UnitDiskChartAt (Ω : Set ℂ) (n z : ℂ) : Prop :=
  ∃ (c : ℂ) (t : ℝ) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
    U ∩ Ω = U ∩ closedBall c 1 ∧ U ∩ frontier Ω = U ∩ sphere c 1 ∧
    circleMap c 1 t = z ∧ n = z - c ∧
    HasDerivAt (circleMap c 1) (n * Complex.I) t

theorem main :
    ∃ (Ω : Set ℂ) (normal : ℂ → ℂ) (κ : ℂ → ℝ),
      IsCompact Ω ∧ SimplyConnectedSpace Ω ∧ (interior Ω).Nonempty ∧
      (∃ f g : ℝ → ℂ, LipschitzWith 1 f ∧ LipschitzWith 1 g ∧
        frontier Ω = range f ∪ range g) ∧
      boundaryLength Ω univ < ⊤ ∧
      Measurable normal ∧ (∀ᵐ z ∂boundaryLength Ω, UnitDiskChartAt Ω (normal z) z) ∧
      MemLp κ ⊤ (boundaryLength Ω) ∧
      (∀ X : ℂ → ℂ, ContDiff ℝ 1 X →
        (∫ z, planeDot (fderiv ℝ X z (normal z * Complex.I)) (normal z * Complex.I)
          ∂boundaryLength Ω) = ∫ z, κ z * planeDot (X z) (normal z) ∂boundaryLength Ω) ∧
      2 * Real.pi < ∫ z, κ z ∂boundaryLength Ω := by
  sorry

end OMA.S_mo_97853
