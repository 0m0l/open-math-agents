import OMAStatements.S_mo_436781

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436781.main :=
  fun _ _ h => zorn_le h
