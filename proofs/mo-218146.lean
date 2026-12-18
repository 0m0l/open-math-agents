import OMAStatements.S_mo_218146
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_218146.main :=
  fun C _ _ => ⟨Mon.equivLaxMonoidalFunctorPUnit (C := C)⟩
