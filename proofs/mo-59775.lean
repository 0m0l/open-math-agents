import OMAStatements.S_mo_59775
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  refine ⟨fun S => ?_, fun f e => ⟨e, ?_⟩⟩
  · classical
    exact ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S), fun _ _ => rfl,
      fun n _ => by simp⟩
  · cases f e e <;> simp
