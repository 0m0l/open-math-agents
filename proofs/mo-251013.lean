import OMAStatements.S_mo_251013
import Mathlib

open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs ht
  apply mul_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith))
  have h := riemannZeta_pos_of_one_lt hs
  exact h.1
