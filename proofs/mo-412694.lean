import OMAStatements.S_mo_412694
import Mathlib

/-!
Apply Lambek’s lemma for the initial algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412694.main := by
  intro C _ F A h
  exact CategoryTheory.Endofunctor.Algebra.Initial.str_isIso h
