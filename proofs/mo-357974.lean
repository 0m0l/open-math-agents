import OMAStatements.S_mo_357974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357974.main := by
  intro R _ ⟨e⟩
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  have h1 := e.finrank_eq
  rw [Module.finrank_self, Module.finrank_prod, Module.finrank_self] at h1
  omega
