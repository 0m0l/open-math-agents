import OMAStatements.S_mo_405775

open OMA.S_mo_405775 CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i F
  have key : ∀ (L' : C) (h : L' ⟶ L),
      F.map (h.op) (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) = eHomEquiv V h ≫ i.hom.app (op L') := by
    intro L' h
    have nat := i.hom.naturality h.op
    change (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map h.op = _
    erw [Category.assoc, ← nat, ← Category.assoc, eHomEquiv_id]
    have : eId V L ≫ ((eHomFunctor V C).flip.obj L).map h.op = eHomEquiv V h := by
      change eId V L ≫ eHomWhiskerRight V h L = _
      dsimp [eHomWhiskerRight]
      conv_rhs => rw [← Category.comp_id (eHomEquiv V h), ← e_comp_id V L' L]
      simp only [← Category.assoc]
      congr 1
      simp only [Category.assoc]
      rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, unitors_inv_equal]
      congr 1
      exact whisker_exchange (eHomEquiv V h) (eId V L) |>.symm.symm
    rw [this]
    rfl
  refine ⟨(IsInitial.ofUniqueHom (fun Y => ?_) ?_).op⟩
  · obtain ⟨X', x⟩ := Y
    let g : X'.unop ⟶ L := (eHomEquiv V).symm (x ≫ i.inv.app X')
    refine ⟨g.op, ?_⟩
    have := key X'.unop g
    refine this.trans ?_
    simp only [g, Equiv.apply_symm_apply]
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro Y m
    obtain ⟨X', x⟩ := Y
    obtain ⟨m, hm⟩ := m
    apply Subtype.ext
    have h2 := key X'.unop m.unop
    have h3 : F.map m.unop.op (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) = x := hm
    rw [h3] at h2
    have h4 : eHomEquiv V m.unop = x ≫ i.inv.app X' := by
      rw [h2]
      erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have h5 : m.unop = (eHomEquiv V).symm (x ≫ i.inv.app X') := by
      exact (Equiv.eq_symm_apply _).2 h4
    exact congrArg Quiver.Hom.op h5
