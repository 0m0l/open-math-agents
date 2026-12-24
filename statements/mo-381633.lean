import Mathlib

/-!
# Graph dependence for an arbitrary family of sigma algebras

Source: https://mathoverflow.net/questions/381633

Use a dependency graph on the index set, as proposed by Yuval Peres.
Each sigma algebra is independent of the join over its other nonneighbors.
A degree bound gives a notion of k-dependence, with degree zero recovering
joint independence.
-/

namespace OMA.S_mo_381633

open MeasureTheory ProbabilityTheory

universe u v

def GraphDependent {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    (m : ι → MeasurableSpace Ω) (μ : Measure Ω) (k : ℕ) (G : SimpleGraph ι) : Prop :=
  (∀ i, (G.neighborSet i).encard ≤ k) ∧
    ∀ i, Indep (m i) (⨆ j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}, m j) μ

theorem main : ∀ (Ω : Type u) (ι : Type v) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ι → MeasurableSpace Ω),
    (∀ i, m i ≤ mΩ) →
    (∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → GraphDependent m μ k G) ∧
    ((∃ G : SimpleGraph ι, GraphDependent m μ 0 G) ↔ iIndep m μ) := by
  sorry

end OMA.S_mo_381633
