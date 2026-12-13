import Mathlib

/-!
# Extending a Baire-to-Baire-Kernel to a Borel-to-Borel Kernel

Source: https://mathoverflow.net/questions/254595
Credit: @Aryan-Poonacha

Quoted ask, with its setting: Let X and Y be compact Hausdorff spaces, Ba_X and Ba_Y the Baire
σ-algebras on X and Y respectively. Let B_X and B_Y be the corresponding Borel σ-algebras.
Let κ : X × Ba_Y → ℝ a kernel, so that κ(x, ·) is a Baire measure for each x ∈ X and κ(·, E)
a Baire-measurable function for each Baire set E ∈ Ba_Y. Let κ* : X × B_Y → ℝ be defined by
letting κ*(x, ·) be the unique extension of κ(x, ·) to a regular Borel measure for each x ∈ X.
Is κ*(·, F) a Borel-measurable function for each Borel set F ∈ B_Y?
The question defines the Baire σ-algebra as the smallest σ-algebra that makes every real
continuous function measurable.

Left out: nothing.

Reading. κ is a Mathlib kernel from (X, Ba_X) to (Y, Ba_Y) whose measures are finite, since
κ takes real values. The family ν is any family of regular Borel measures with ν x = κ x on
Baire sets; by the uniqueness the question cites, ν x is κ*(x, ·). The spaces are types in
`Type`.

Answer: no. One counterexample: X = {0, 1}^ℕ, Y = {0, 1}^X with the product topologies,
κ(x, ·) the Dirac measure at the point of Y that is 1 at x and 0 elsewhere, and F the open set
of y with y(s) = 1 for some s in a fixed non-Borel set S ⊆ X; then κ*(·, F) is the indicator
of S.

I read the question page on 2026-11-29 (UTC). It had no answers and no comments. The answer and
the proof here are this submission's own, not taken from the source. The statement below is the
claim as asked; it is false.
-/

namespace OMA.S_mo_254595

open MeasureTheory

/-- The Baire σ-algebra: the smallest σ-algebra making every continuous real function
measurable. -/
def baireSigma (Z : Type*) [TopologicalSpace Z] : MeasurableSpace Z :=
  ⨆ f : ContinuousMap Z ℝ, MeasurableSpace.comap (fun z : Z => f z) (borel ℝ)

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (κ : @ProbabilityTheory.Kernel X Y (baireSigma X) (baireSigma Y)) (ν : X → Measure Y),
      (∀ x, IsFiniteMeasure (κ x)) →
      (∀ x, (ν x).Regular) →
      (∀ x (E : Set Y), @MeasurableSet Y (baireSigma Y) E → ν x E = κ x E) →
      ∀ F : Set Y, MeasurableSet F →
        @Measurable X ℝ (borel X) (borel ℝ) (fun x => (ν x F).toReal) := by
  sorry

end OMA.S_mo_254595
