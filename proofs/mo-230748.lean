import OMAStatements.S_mo_230748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h00 := h 0 0
  have h10 := h 1 0
  have hm0 := h (-1) 0
  have h01 := h 0 1
  have h0m := h 0 (-1)
  have h11 := h 1 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
