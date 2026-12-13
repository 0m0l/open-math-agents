import OMAStatements.S_mo_250330
import Mathlib
open OMA.S_mo_250330
theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨fun t => ⟨by simp [Q₁] <;> ring, by simp [Q₂] <;> ring, by simp [Q₃] <;> ring⟩,
    fun t s h => by simpa using congrFun h 1, fun a b c h => ?_⟩
  have e1 := h ![0,1,0,0]
  have e2 := h ![1,0,0,1]
  have e3 := h ![0,0,1,0]
  simp [Q₁, Q₂, Q₃] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩ <;> simp_all
