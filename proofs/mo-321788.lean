import OMAStatements.S_mo_321788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321788.main := by
  refine ⟨AddMonoidHom.prod (AddMonoidHom.id ℕ) (AddMonoidHom.id ℕ), 0, fun n => rfl,
    fun n => rfl, fun n => rfl, fun n => rfl, ?_⟩
  rintro ⟨S, hS⟩
  have := (hS 1).1
  simp at this
