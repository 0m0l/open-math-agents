import Mathlib

/-!
# Compactness of the integral of inner products over measurable selections

Source: https://mathoverflow.net/questions/421355

Let `X` be a compact space equipped with a probability measure `P`, `A ⊆ ℝ^d` be a compact set,
`F` be the collection of `P`-measurable functions `X → A`, and `v : X → ℝ^d` be `P`-integrable.
The question asks under what minimal conditions on `P` the set
`S = {∫ x, ⟪f x, v x⟫ ∂P | f ∈ F}` is compact.

No extra condition on `P` is needed: decomposing `P` into its countable atomic part and
its atomless part, the atomic contribution is a continuous image of a countable product of
copies of `A` (compact by Tychonoff), while on the atomless part Sierpinski's theorem shows
the set of integrals equals the closed interval between the integrals against measurable
minimizing and maximizing selections. Hence `S` is always compact for every probability
measure `P`.
-/

namespace OMA.S_mo_421355

open MeasureTheory

theorem main :
    ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      (P : Measure X) [IsProbabilityMeasure P] (d : ℕ)
      (A : Set (EuclideanSpace ℝ (Fin d))), IsCompact A →
      ∀ v : X → EuclideanSpace ℝ (Fin d), Integrable v P →
        IsCompact {r : ℝ | ∃ f : X → EuclideanSpace ℝ (Fin d),
          (∀ x, f x ∈ A) ∧ AEStronglyMeasurable f P ∧
          r = ∫ x, inner ℝ (f x) (v x) ∂P} := by
  sorry

end OMA.S_mo_421355
