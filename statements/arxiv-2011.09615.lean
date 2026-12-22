import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2011_09615

/-- Lemma 9.7 for a metric space with the unique midpoint extension
property used in the paper for the Teichmüller metric. -/
theorem main :
    ∀ {X : Type*} [MetricSpace X],
    (∀ a b u v : X, 0 < dist a b →
      dist u a = dist a b → dist u b = 2 * dist a b →
      dist v a = dist a b → dist v b = 2 * dist a b → u = v) →
    ∀ (K : Set X) (_hK : IsCompact K) (r : ℝ → X),
    (∀ s t, 0 ≤ s → 0 ≤ t → dist (r s) (r t) = |s - t|) →
    r 0 ∈ K → (∀ ρ > 0, Metric.ball (r ρ) ρ ∩ K = ∅) →
    ∀ ρ > 0, Metric.closedBall (r ρ) ρ ∩ K = {r 0} := by
  sorry

end OMA.S_arxiv_2011_09615
