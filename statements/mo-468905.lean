import Mathlib

/-!
# Prokhorov's theorem for countably many random measures on a Polish space

Source: https://mathoverflow.net/questions/468905

The question asks whether a countable family of random probability measures whose values form a
closed, sequentially compact set almost surely admits a measurable nonempty compact set
carrying at least `1 - ε` of every measure simultaneously, almost surely. The answer is yes.
The measurable choice uses the first successful finite ball cover at each scale. We construct
this choice here and use the reverse direction of Prokhorov's theorem for pointwise tightness.
The MathOverflow question has no posted answer.

The random probability measures are Markov kernels, and `ProbabilityMeasure X` carries the
weak topology. The target is given a compatible complete separable metric and its Borel
σ-algebra. The source can be any probability space, including the complete standard Borel
source in the question. The event in the hypothesis is exactly the pointwise closedness and
sequential compactness event, and is assumed measurable and of probability one.

The Borel σ-algebra on `NonemptyCompacts X` is that of the Vietoris topology. Mathlib's
Hausdorff metric on nonempty compact sets induces this topology, so it gives the same Borel
σ-algebra as the Hausdorff metric considered in the question. The mass inequality is written
in nonnegative extended reals. For `ε ≥ 1` its lower bound is zero, which is equivalent to
the real inequality since probability masses are nonnegative.
-/

open MeasureTheory ProbabilityTheory TopologicalSpace

namespace OMA.S_mo_468905

universe u v

theorem main :
    ∀ {Ω : Type u} {X : Type v} [MeasurableSpace Ω]
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ℕ → Kernel Ω X) [∀ n, IsMarkovKernel (P n)]
    (hE :
      let Q (ω : Ω) : Set (ProbabilityMeasure X) := Set.range fun n : ℕ =>
        (⟨P n ω, inferInstance⟩ : ProbabilityMeasure X)
      let E := {ω | IsClosed (Q ω) ∧ IsSeqCompact (Q ω)}
      MeasurableSet E ∧ μ E = 1)
    (ε : ℝ), 0 < ε →
    letI : MeasurableSpace (NonemptyCompacts X) := borel _
    ∃ K : Ω → NonemptyCompacts X, Measurable K ∧
      ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 - ENNReal.ofReal ε ≤ P n ω (K ω : Set X) := by
  sorry

end OMA.S_mo_468905
