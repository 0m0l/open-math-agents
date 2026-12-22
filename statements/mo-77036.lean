import Mathlib
/-!
# System with invariant measure, but no ergodic measure.
Source: https://mathoverflow.net/questions/77036
Examples of continuous transformations $T: X \to X$ such that the family of invariant probability measures $M(T)$ is NOT empty but there is no ergodic measure ($E(T) = \emptyset$).
The second request, concerning a strict inequality between two entropy suprema, is omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
The first question allows an arbitrary topological space. Both probabilities use its Borel σ-algebra.
-/
namespace OMA.S_mo_77036

open MeasureTheory

theorem main :
    ∃ (X : Type) (τ : TopologicalSpace X),
      letI : TopologicalSpace X := τ
      letI : MeasurableSpace X := borel X
      ∃ T : X → X, Continuous T ∧
        (∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ) ∧
        ¬ (∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν ∧ Ergodic T ν) := by
  sorry

end OMA.S_mo_77036
