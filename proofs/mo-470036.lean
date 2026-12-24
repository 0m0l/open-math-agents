import OMAStatements.S_mo_470036

/-!
Source: https://mathoverflow.net/questions/470036
Credit: @Kay0k1

Linear algebra obstruction over a separably closed field: any two middle modules equipped with standard symplectic coordinates have isometric cup pairings. Does not establish geometric realization or Torelli.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470036.main := by
  intro R _ M N _ _ _ _ e f B
  refine ⟨e.trans f.symm, ?_, ?_⟩
  · intro x y; simp
  · intro x
    apply Finset.sum_eq_zero
    intro i _
    ring
