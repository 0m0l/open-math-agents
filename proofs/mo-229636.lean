import OMAStatements.S_mo_229636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229636.main := by
  intro V g η ξ u a b c h1 h2 h3 h4 h
  have e1 := h ξ ξ
  have e2 := h u u
  rw [h1, h2] at e1
  rw [h3, h4] at e2
  constructor <;> linarith
