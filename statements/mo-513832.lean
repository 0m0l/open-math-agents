import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# How should a sticky diffusion and its forward equation be formulated in two dimensions?

Source: https://mathoverflow.net/questions/513832

The fixed-time law on the closure of an arbitrary nonempty, connected, smooth bounded
planar domain has the proposed interior and boundary densities exactly when the law is
absolutely continuous with respect to interior area plus boundary arc length. The formula
is stated on Borel sets using the two restricted measures, so mass on the boundary is
separate from mass in the interior. A law of this form gives zero mass to each boundary
point. Such a probability law can give both strata positive mass on every such domain.

Smoothness is stated by the usual local smooth graph charts in rigid coordinates,
with the domain on one side of the graph. Arc length is one-dimensional Hausdorff
measure on the boundary. The statement concerns the law at a fixed time. In particular,
the absolute continuity criterion applies independently of any dynamics used to obtain it.
-/

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_513832

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A smooth boundary, with each graph defined on a closed interval containing the
coordinate projection of its open chart in the interior of the interval. -/
def HasSmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set Plane) (e : Plane ≃ᵃⁱ[ℝ] Plane) (a b : ℝ) (g : ℝ → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g (Icc a b) ∧
    (∀ z ∈ U, e z 0 ∈ Ioo a b) ∧
    (∀ z ∈ U, z ∈ Ω ↔ g (e z 0) < e z 1) ∧
    (∀ z ∈ U, z ∈ frontier Ω ↔ e z 1 = g (e z 0))

noncomputable def interiorArea (Ω : Set Plane) : Measure Plane :=
  volume.restrict Ω

noncomputable def boundaryLength (Ω : Set Plane) : Measure Plane :=
  (Measure.hausdorffMeasure 1).restrict (frontier Ω)

/-- The two density terms in the question, evaluated on every Borel set. -/
def HasDensitySplit (Ω : Set Plane) (μ : Measure Plane) : Prop :=
  ∃ p q : Plane → ℝ≥0∞, Measurable p ∧ Measurable q ∧
    ∀ A : Set Plane, MeasurableSet A →
      μ A = (∫⁻ x in A ∩ Ω, p x ∂volume) +
        ∫⁻ y in A ∩ frontier Ω, q y ∂(Measure.hausdorffMeasure 1)

theorem main :
    ∀ Ω : Set Plane, Ω.Nonempty → IsConnected Ω → IsOpen Ω → Bornology.IsBounded Ω →
      HasSmoothBoundary Ω →
      (∀ μ : Measure Plane, IsProbabilityMeasure μ → μ (closure Ω)ᶜ = 0 →
        (HasDensitySplit Ω μ ↔ μ ≪ interiorArea Ω + boundaryLength Ω) ∧
        (HasDensitySplit Ω μ → ∀ y ∈ frontier Ω, μ {y} = 0)) ∧
      (∃ μ : Measure Plane, IsProbabilityMeasure μ ∧ μ (closure Ω)ᶜ = 0 ∧
        HasDensitySplit Ω μ ∧ 0 < μ Ω ∧ 0 < μ (frontier Ω) ∧
        ∀ y ∈ frontier Ω, μ {y} = 0) := by
  sorry

end OMA.S_mo_513832
