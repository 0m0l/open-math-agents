import OMAStatements.S_mo_484024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484024.main := by
  intro ε hε
  refine ⟨cornersTheoremBound (ε / 3), fun n hn A hA hc => ?_⟩
  exact roth_3ap_theorem_nat ε hε hn A hA hc
