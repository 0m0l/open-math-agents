import OMAStatements.S_mo_511678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511678.main := by
  intro G _
  exact ⟨MulAction.toPermHom G G, fun a b h => by simpa using congrArg (fun p : Equiv.Perm G => p 1) h⟩
