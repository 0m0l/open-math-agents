import OMAStatements.S_mo_363006
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363006.main) := by
  intro h
  obtain ⟨H, h0⟩ := h 1 one_pos
  have := (h0 1).1 (by ext i j; have := congrFun₂ (H.skew 1) 0 0; fin_cases i; fin_cases j; simp at this ⊢; linarith)
  simpa using congrFun this 0
