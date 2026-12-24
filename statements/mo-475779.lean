import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Radial symmetrization of weighted planar level sets

Source: https://mathoverflow.net/questions/475779
Question by MathLearner (CC BY-SA).
Credit: @RiverMint78

The post asks for a definition of the symmetrized pair subject to two
integral conditions. We read its two typographical slips as {ψ* > t}
and {ψ = t}. Area is weighted by exp u and arc length is one-dimensional
Hausdorff measure. The weight and the level function may change together.
There is no requirement in the question to preserve their separate
unweighted distributions or to use a prescribed line-by-line operation.

We seek a radial pair with smooth log density and measurable level function,
taking values in the same range. We include continuity in the connected
case with nonempty boundary. The output region includes its boundary.
A disk of zero area is a point and infinite area gives the whole plane.
The boundary has the bottom value. A positive mass at that value can
give a whole plateau, so we ask for the exact bottom level set when the
original boundary is null. All comparisons hold for every real threshold.
-/

namespace OMA.S_mo_475779

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Weighted area of measurable planar sets. -/
def area (u : Plane → ℝ) : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (u x))

/-- Weighted area strictly above height t. -/
def mass (Ω : Set Plane) (u ψ : Plane → ℝ) (t : ℝ) : ℝ≥0∞ :=
  area u {x ∈ Ω | t < ψ x}

/-- Integral of the gradient norm along the entire specified level. -/
def flux (Ω : Set Plane) (u ψ : Plane → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x ∈ Ω | ψ x = t}, ENNReal.ofReal ‖gradient u x‖ ∂Measure.hausdorffMeasure 1

theorem main :
    ∀ (Ω : Set Plane) (u ψ : Plane → ℝ) (a b : ℝ),
      a ≤ b → ContDiff ℝ ∞ u → ContDiffOn ℝ ∞ ψ Ω →
      {x ∈ Ω | ψ x = a} = frontier Ω → MapsTo ψ Ω (Icc a b) →
      ∃ (D : Set Plane) (v φ : Plane → ℝ),
        SimplyConnectedSpace D ∧ IsClosed D ∧ (0 : Plane) ∈ D ∧
        (∀ x y : Plane, x ∈ D → ‖y‖ ≤ ‖x‖ → y ∈ D) ∧
        ContDiff ℝ ∞ v ∧ (∀ x y : Plane, ‖x‖ = ‖y‖ → v x = v y) ∧
        Measurable φ ∧ (∀ x y : Plane, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x) ∧
        MapsTo φ D (Icc a b) ∧
        (∀ x ∈ frontier D, φ x = a) ∧
        (area u (frontier Ω) = 0 → {x ∈ D | φ x = a} = frontier D) ∧
        (IsPreconnected Ω → (frontier Ω).Nonempty → Continuous φ) ∧
        ∀ t : ℝ, mass Ω u ψ t = mass D v φ t ∧ flux D v φ t ≤ flux Ω u ψ t := by
  sorry

end

end OMA.S_mo_475779
