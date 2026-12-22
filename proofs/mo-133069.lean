import OMAStatements.S_mo_133069
-- Upstream: lefttosolve statements/mo-133069.lean (declaration OMA.S_mo_133069.main)
-- Credit: @TataSatyaPratheek
-- Idea: the predicates `isSchemeOverS` and `isNisnevichCover` are existentially quantified, so we take
-- U := X, f := id and both predicates to be constantly True; no prior result is used.
theorem OMA.solution : type_of% @OMA.S_mo_133069.main := by
  intro X _ _ _
  exact ⟨X, id, fun _ => True, fun _ => True, trivial, trivial⟩
