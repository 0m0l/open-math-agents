import OMAStatements.S_mo_301594

open OMA.S_mo_301594

theorem OMA.solution : type_of% @OMA.S_mo_301594.main := by
  refine ⟨Polynomial.X, LinearMap.mulLeft ℂ Polynomial.X, ?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro a p q hq hp
    simp [restriction, Polynomial.eval_mul, hp]
  · intro a h hh p q hq
    have hz : h = 0 := by
      apply add_left_cancel (a := a)
      simpa using hh
    subst h
    simp [OMA.S_mo_301594.translate, Polynomial.comp_X]
  · intro H
    have e := H 1 1
    have f := congrArg (Polynomial.eval (0 : ℂ)) e
    simpa [OMA.S_mo_301594.translate, Polynomial.one_comp, Polynomial.X_comp] using f
