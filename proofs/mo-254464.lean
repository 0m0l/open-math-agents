import OMAStatements.S_mo_254464

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_254464.main := by
  intro C _ _ _
  constructor
  · intro h X
    let p : X ⨯ ⊥_ C ⟶ X := prod.fst
    letI : IsIso p := h X
    refine ⟨{ default := inv p ≫ prod.snd, uniq := ?_ }⟩
    intro f
    have hl : prod.lift (𝟙 X) f = inv p := by
      apply (cancel_mono p).1
      rw [IsIso.inv_hom_id]
      exact prod.lift_fst (𝟙 X) f
    rw [← hl, prod.lift_snd]
  · intro h X f
    let q : X ⨯ ⊥_ C ⟶ ⊥_ C := prod.snd
    letI : IsIso q := h X
    have hl : f ≫ inv q = prod.lift (𝟙 X) f := by
      apply (cancel_mono q).1
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact (prod.lift_snd (𝟙 X) f).symm
    refine ⟨⟨inv q ≫ prod.fst, ?_, ?_⟩⟩
    · rw [← Category.assoc, hl, prod.lift_fst]
    · exact initial.hom_ext _ _
