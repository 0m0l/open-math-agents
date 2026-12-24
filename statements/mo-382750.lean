import Mathlib

/-!
Source: https://mathoverflow.net/questions/382750
Credit: @Kay0k1

Chart-unknotted spheres only: for any embedding of an open Euclidean region containing the closed unit ball, its unit sphere image bounds an embedded closed ball with exactly that parametrized boundary. No claim that asphericity supplies the chart.
-/

namespace OMA.S_mo_382750

theorem main :
  ∀ (M : Type) [TopologicalSpace M] (U : Set (EuclideanSpace ℝ (Fin 3)))
    (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ U)
    (e : U → M), Topology.IsEmbedding e →
    ∃ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      Topology.IsEmbedding b ∧
      b '' {x | ‖x.val‖ = 1} = e '' {x | ‖x.val‖ = 1} := by
  sorry

end OMA.S_mo_382750
