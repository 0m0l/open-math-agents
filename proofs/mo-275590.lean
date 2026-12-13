import OMAStatements.S_mo_275590

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨(contDiff_fst.pow 2).add (contDiff_snd.pow 2), ?_, ?_⟩
  · intro x y
    constructor
    · simpa using ((hasDerivAt_id x).pow 2).add_const (y^2)
    · simpa using ((hasDerivAt_id y).pow 2).const_add (x^2)
  · intro x y r hr he
    by_contra h
    push_neg at h
    have hx : x=0 := by linarith [h.1]
    have hy : y=0 := by linarith [h.2]
    nlinarith [sq_pos_of_pos hr]
