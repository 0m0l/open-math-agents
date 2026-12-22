import OMAStatements.S_mo_222116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222116.main := by
  intro X _ _ s t hs ht hd
  exact exists_continuous_zero_one_of_isClosed hs ht hd
