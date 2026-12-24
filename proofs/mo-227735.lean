import OMAStatements.S_mo_227735

open OMA.S_mo_227735

theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  unfold L
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simpa using (((hasDerivAt_id t).mul_const (max a b)).const_add (a*x+b*y))
  · simpa using ((((hasDerivAt_id x).const_mul a).add_const (b*y)).add_const (t*max a b))
  · simpa using ((((hasDerivAt_id y).const_mul b).const_add (a*x)).add_const (t*max a b))
