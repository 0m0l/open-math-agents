import OMAStatements.S_mo_99679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99679.main := by
  intro R S M _ _ _ _ _ _ h1 h2
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
