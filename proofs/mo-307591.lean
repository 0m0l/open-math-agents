import OMAStatements.S_mo_307591

/-!
Source: https://mathoverflow.net/questions/307591
Credit: @Kay0k1

Algebraic split-generation criterion for equivariant K groups over any field: a section gives a left inverse; generation by differences of pulled-back classes suffices for an additive isomorphism. Does not establish generation for arbitrary affine bundles.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307591.main := by
  intro A B _ _ f g h
  refine ⟨Function.LeftInverse.injective h, ?_⟩
  constructor
  · intro gen
    have hr : ∀ b, f (g b) = b := by
      intro b
      obtain ⟨x,y,rfl⟩ := gen b
      rw [map_sub, h, h, map_sub]
    exact ⟨{ toFun := f, invFun := g, left_inv := h, right_inv := hr,
             map_add' := f.map_add }, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨e,he,_⟩ b
    exact ⟨e.symm b, 0, by rw [map_zero, sub_zero, ← he, e.apply_symm_apply]⟩
