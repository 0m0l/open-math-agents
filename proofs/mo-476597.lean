import OMAStatements.S_mo_476597
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  refine ⟨fun r n => r n n + 1, ?_, ?_⟩
  · refine continuous_pi fun n => ?_
    exact continuous_of_discreteTopology.comp ((continuous_apply n).comp (continuous_apply n))
  · intro r i heq
    have := congrFun heq i
    simp at this
