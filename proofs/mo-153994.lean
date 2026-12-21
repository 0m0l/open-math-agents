import OMAStatements.S_mo_153994
import Mathlib

namespace OMA.MO153994

open OMA.S_mo_153994

open OMA.S_mo_153994

theorem main' : 
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.adjMatrix ℝ).IsSymm ∧ (∀ v : V, G.adjMatrix ℝ v v = 0) ∧
      (∀ u v : V, G.Adj u v → G.adjMatrix ℝ u v = 1)
    := by
  intro V _ _ G _
  refine ⟨?_, fun v => ?_, fun u v h => ?_⟩
  · show (G.adjMatrix ℝ).transpose = G.adjMatrix ℝ
    simp
  · simp
  · simp [h]

end OMA.MO153994

theorem OMA.solution : type_of% @OMA.S_mo_153994.main := by
  exact OMA.MO153994.main'
