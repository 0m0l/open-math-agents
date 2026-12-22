import OMAStatements.S_mo_386702

open CategoryTheory CategoryTheory.Limits OMA.S_mo_386702 in
theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ O A dom cod m hd hc
  dsimp only
  have compare (W : C) (f g h : W ⟶ A)
      (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom) :
      tripleL dom cod f g h hfg hgh ≫ (pullbackAssoc cod dom cod dom).hom =
        tripleR dom cod f g h hfg hgh := by
    apply pullback.hom_ext
    · simp [tripleL, tripleR, pullback.lift_fst, pullback.lift_fst_assoc]
    · apply pullback.hom_ext <;> simp [tripleL, tripleR, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  refine ⟨compare, (Iso.inv_comp_eq _).symm, ?_⟩
  constructor
  · intro he W f g h hfg hgh
    rw [he, ← Category.assoc, compare]
  · intro he
    let f := l12 dom cod ≫ pullback.fst cod dom
    let g := l12 dom cod ≫ pullback.snd cod dom
    let h := l3 dom cod
    have hfg : f ≫ cod = g ≫ dom := by
      simp [f, g, Category.assoc, pullback.condition]
    have hgh : g ≫ cod = h ≫ dom := by
      simpa [g, h, l12, l3, Category.assoc] using
        (pullback.condition (f := pullback.snd cod dom ≫ cod) (g := dom))
    have hl : pullback.lift f g hfg = l12 dom cod := by
      apply pullback.hom_ext
      · simp [f, pullback.lift_fst]
      · simp [g, pullback.lift_snd]
    have hid : tripleL dom cod f g h hfg hgh = 𝟙 (L dom cod) := by
      apply pullback.hom_ext
      · simp [tripleL, hl, l12, pullback.lift_fst]
      · simp [tripleL, h, l3, pullback.lift_snd]
    have ht := he (L dom cod) f g h hfg hgh
    rw [← compare, Category.assoc, hid, Category.id_comp, Category.id_comp] at ht
    exact ht
