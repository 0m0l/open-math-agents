import Mathlib

/-!
# Continuous affine extension from a Bauer simplex of probabilities
Source: https://mathoverflow.net/questions/65867

The main question asks whether every continuous affine real function on a Bauer
simplex of Radon probabilities extends continuously and affinely to the ambient
Radon probabilities. Our counterexample uses a closed copy of the one-point
compactification of the naturals in a nonmetrizable compact Hausdorff space.
The question page had no posted answer when checked.

Finite measures carry Mathlib's weak topology. We use its regular probability
measures, convex sets and extreme points. Convexity and concavity together express
affinity, since the nonnegative real coefficients are the coefficients of real
convex combinations. The barycenter map has domain the Borel probability measures
on the actual extreme-point space, and its formula is tested on every Borel set.
A continuous function on the base space would yield a continuous affine extension
by integration. The theorem addresses the main extension question. The separately
phrased linear extension questions are left outside its scope.
-/

namespace OMA.S_mo_65867

open MeasureTheory Set
open scoped NNReal

abbrev X := OnePoint ℕ × OnePoint (WithDiscreteTopology (Set ℕ))

noncomputable local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

theorem main :
    let P : Set (FiniteMeasure X) :=
      {μ | IsProbabilityMeasure (μ : Measure X) ∧ (μ : Measure X).Regular}
    CompactSpace X ∧ T2Space X ∧ ¬ TopologicalSpace.MetrizableSpace X ∧
    ∃ (S : Set (FiniteMeasure X)) (F : FiniteMeasure X → ℝ),
      S ⊆ P ∧ IsCompact S ∧ Convex ℝ≥0 S ∧
      IsCompact (S.extremePoints ℝ≥0) ∧
      (let E := S.extremePoints ℝ≥0
       letI : MeasurableSpace E := borel E
       letI : BorelSpace E := ⟨rfl⟩
       ∃ r : C(ProbabilityMeasure E, S), Function.Injective r ∧
         ∀ (ρ : ProbabilityMeasure E) (A : Set X), MeasurableSet A →
           ((r ρ).1 : Measure X) A = ∫⁻ ν : E, (ν.1 : Measure X) A ∂(ρ : Measure E)) ∧
      ContinuousOn F S ∧ ConvexOn ℝ≥0 S F ∧ ConcaveOn ℝ≥0 S F ∧
      ¬ ∃ G : FiniteMeasure X → ℝ,
        ContinuousOn G P ∧ ConvexOn ℝ≥0 P G ∧ ConcaveOn ℝ≥0 P G ∧ EqOn G F S := by
  sorry

end OMA.S_mo_65867
