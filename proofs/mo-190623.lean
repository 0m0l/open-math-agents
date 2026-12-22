import OMAStatements.S_mo_190623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190623.main := by
  intro n X _ C hC f
  exact ContinuousMap.exists_restrict_eq hC f
