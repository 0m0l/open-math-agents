import OMAStatements.S_mo_388726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388726.main := by
  intro C hC f g hf hg fC
  exact ComputablePred.rice C hC hf hg fC
