import Mathlib

/-!
# Quantitative approximation of invariant measures by periodic ones

Source: https://mathoverflow.net/questions/211289
Credit: @harryxo

The question asks for a function tending to zero that bounds the weak-star
approximation error along periodic orbits of arbitrarily large length.

Formalization notes:
* The compact manifold has real Euclidean charts. The physical-measure
  condition uses Lebesgue-almost-everywhere convergence in each chart.
* `empirical f n x` is the measure of the first `n + 1` iterates, with equal weights.
  The length of a periodic orbit is its minimal positive period.
* A homeomorphism from `ProbabilityMeasure M` to a metric space represents the
  chosen metrization of the weak-star topology. The density hypothesis uses the
  weak-star closure of the measures of periodic orbits.
* The measure is invariant and gives full mass to no finite set, which expresses
  that it is not a finite sum of point masses. The conclusion is the displayed
  existential decay bound, including its strict inequality.
-/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace OMA.S_mo_211289

noncomputable def empirical {M : Type} [MeasurableSpace M] (f : M → M) (n : ℕ) (x : M) :
    ProbabilityMeasure M :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac ((f^[i.val]) x), by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

theorem main : ∀ (d : ℕ) (M D : Type) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [MeasurableSpace M] [BorelSpace M]
    [MetricSpace D] (metrization : ProbabilityMeasure M ≃ₜ D)
    (f : M → M) (μ : ProbabilityMeasure M),
    Continuous f → MeasurePreserving f (μ : Measure M) (μ : Measure M) →
    (∀ ν : ProbabilityMeasure M, MeasurePreserving f (ν : Measure M) (ν : Measure M) →
      ν ∈ closure {ν' | ∃ (n : ℕ) (x : M), minimalPeriod f x = n + 1 ∧
        ν' = empirical f n x}) →
    (∀ z : M,
      ∀ᵐ x ∂(volume.restrict (chartAt (EuclideanSpace ℝ (Fin d)) z).target),
        Tendsto (fun n => empirical f n ((chartAt (EuclideanSpace ℝ (Fin d)) z).symm x))
          atTop (𝓝 μ)) →
    (∀ s : Set M, s.Finite → (μ : Measure M) sᶜ ≠ 0) →
    ∃ γ : ℕ → ℝ, (∀ n, 0 ≤ γ n) ∧ Tendsto γ atTop (𝓝 0) ∧
      ∀ N : ℕ, ∃ (n : ℕ) (x : M), N < n + 1 ∧ minimalPeriod f x = n + 1 ∧
        dist (metrization (empirical f n x)) (metrization μ) < γ (n + 1) := by
  sorry

end OMA.S_mo_211289
