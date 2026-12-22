import OMAStatements.S_mo_247441
import Mathlib

open OMA.S_mo_247441

theorem OMA.solution : type_of% @OMA.S_mo_247441.main := by
  rintro ⟨a, ha⟩
  have := (ha ![1, 0]).trans (ha ![0, 1]).symm
  simp [coeff, locus, mu, Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.empty_ne_univ] at this
