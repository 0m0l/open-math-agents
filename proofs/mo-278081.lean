import OMAStatements.S_mo_278081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278081.main := by
  intro n H h
  exact Int.addSubgroup_index_ne_zero_iff.mpr h
