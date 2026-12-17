import OMAStatements.S_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  dsimp only
  have hneg (y : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-y)) y := by
    simpa using ((hasDerivAt_id y).neg.exp)
  have ht := (hneg t).mul ((hf _).comp t (((hneg t).const_mul (1+x)).sub_const 1))
  have hx := ((hasDerivAt_id x).const_add 1).mul
    (((hf _).comp x ((((hasDerivAt_id x).const_add 1).mul_const (Real.exp (-t))).sub_const 1)).const_mul (Real.exp (-t)))
  exact ⟨_,_,ht,hx,by simp only [Function.comp_apply, id_eq]; ring⟩
