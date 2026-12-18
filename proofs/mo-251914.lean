import OMAStatements.S_mo_251914

open CategoryTheory Limits

-- The comparison map from pullback (inl, inr) to pullback (i, j) is mono, and E has the
-- of-postcomp property for monos since it is stable under base change.
theorem OMA.solution : type_of% @OMA.S_mo_251914.main := fun E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun k => ⟨_, _, _, _, k⟩, fun ⟨_, i, j, h, he⟩ => E.of_postcomp (W' := .monomorphisms _) _
    (pullback.map _ _ i j (𝟙 _) (𝟙 _) (pushout.desc i j h) (by simp [pushout.inl_desc])
      (by simp [pushout.inr_desc]))
    ⟨fun a b e => pullback.hom_ext (by simpa [pullback.lift_fst] using e =≫ pullback.fst _ _)
      (by simpa [pullback.lift_snd] using e =≫ pullback.snd _ _)⟩
    (by convert he; ext <;> simp [pullback.lift_fst, pullback.lift_snd])⟩
