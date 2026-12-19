import OMAStatements.S_mo_39936
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q ⟨e, he⟩
  refine ⟨e, he, fun e' he' => ?_⟩
  haveI := p.epi
  ext
  exact (cancel_epi p.quotient).mp (he'.trans he.symm)
