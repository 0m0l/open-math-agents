import OMAStatements.S_mo_436540

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_436540.main := by
  intro R _
  constructor
  · rintro ⟨n, f, hf⟩
    refine ⟨n, fun i => f (X i), ?_⟩
    intro B _ g h hX
    apply hf B g h
    apply ringHom_ext
    · intro z
      exact DFunLike.congr_fun
        (Subsingleton.elim ((g.comp f).comp C) ((h.comp f).comp C)) z
    · exact hX
  · rintro ⟨n, x, hx⟩
    refine ⟨n, eval₂Hom (Int.castRingHom R) x, ?_⟩
    intro B _ g h hgh
    apply hx B g h
    intro i
    have hi := DFunLike.congr_fun hgh (X i)
    simpa only [RingHom.comp_apply, eval₂Hom_X'] using hi
