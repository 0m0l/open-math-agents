import OMAStatements.S_mo_440051

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Abelian OMA.S_mo_440051

theorem OMA.solution : type_of% @OMA.S_mo_440051.main := by
  intro A _ _ _ _ _ _ U hU D _ n τ
  let Z : DerivedCategory A := ((heart A).obj U)⟦(n : ℤ)⟧
  let Φ : ∀ M : A, ((heart A).obj M ⟶ Z) ≃+
      ((heart A).obj U ⟶ ((heart A).obj (D M))⟦(n : ℤ)⟧) := fun M =>
    { toEquiv := (((λ_ ((heart A).obj M)).symm.homCongr (Iso.refl Z)).trans
        (tensorRightHomEquiv (𝟙_ _) ((heart A).obj M) ((heart A).obj (D M)) Z)).trans
        (hU.symm.homCongr (τ.app ((heart A).obj (D M))))
      map_add' := by
        intro f g
        simp [Iso.homCongr_apply, tensorRightHomEquiv, Preadditive.comp_add,
          Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight] }
  have hΦ : ∀ (M : A) (φ : (heart A).obj M ⟶ Z), Φ M φ = hU.hom ≫
      ((ρ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ η_ ((heart A).obj M) ((heart A).obj (D M)) ≫
        (α_ _ _ _).inv ≫ ((λ_ _).hom ≫ φ) ▷ _) ≫ (τ.app ((heart A).obj (D M))).hom := by
    intro M φ
    simp [Φ, Iso.homCongr_apply, tensorRightHomEquiv]
  have h1 : ∀ {X Y : A} (x : ShiftedHom ((heart A).obj X) ((heart A).obj Y) (n : ℤ)),
      (Ext.homAddEquiv.symm x : Ext.{0} X Y n).hom = x :=
    fun x => Ext.homAddEquiv.apply_symm_apply x
  refine ⟨fun M => (Ext.homAddEquiv.trans (Φ M)).trans Ext.homAddEquiv.symm, ?_⟩
  intro M N f g hfg y
  apply Ext.ext
  simp only [AddEquiv.trans_apply, Ext.comp_hom, h1, Ext.homAddEquiv_apply, Ext.mk₀_hom]
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  have core : (ρ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ η_ ((heart A).obj M) ((heart A).obj (D M)) ≫
      (α_ _ _ _).inv ≫ ((λ_ _).hom ≫ (heart A).map f ≫ y.hom) ▷ _ =
      (ρ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ η_ ((heart A).obj N) ((heart A).obj (D N)) ≫
      (α_ _ _ _).inv ≫ ((λ_ _).hom ≫ y.hom) ▷ _ ≫ Z ◁ (heart A).map g := by
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hfg, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      MonoidalCategory.leftUnitor_naturality_assoc]
  rw [hΦ, hΦ, core]
  simp only [Category.assoc, Iso.app_hom]
  rw [← τ.hom.naturality]
  rfl
