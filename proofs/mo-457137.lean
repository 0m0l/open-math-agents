import OMAStatements.S_mo_457137

open CategoryTheory CategoryTheory.Limits OMA.S_mo_457137
universe u

namespace OMA.S_mo_457137

/- The central-action argument is due to Simon Wadsley's comment on MathOverflow 457137. -/

private def centralAction {k G : Type} [Field k] [Group G] [TopologicalSpace G]
    (z : Subgroup.center G) : CatCenter (SmoothRep.{u} k G) where
  app X := ObjectProperty.homMk (Rep.ofHom
    (LinearMap.intertwiningMap_of_isIntertwiningMap X.obj.ρ X.obj.ρ (X.obj.ρ (z : G))
      (fun g v ↦ by
        change (X.obj.ρ (z : G) * X.obj.ρ g) v = (X.obj.ρ g * X.obj.ρ (z : G)) v
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property g])))
  naturality {X Y} f := by
    apply (IsSmooth k G).ι.map_injective
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toFun_injective
    funext v
    change Y.obj.ρ (z : G) (f.hom.hom v) = f.hom.hom (X.obj.ρ (z : G) v)
    exact (Rep.hom_comm_apply f.hom (z : G) v).symm

private lemma centralAction_scalar {k G : Type} [Field k] [Group G] [TopologicalSpace G]
    {X : SmoothRep.{u} k G} {χ : Subgroup.center G →* kˣ}
    (h : HasCentralCharacter X χ) (z : Subgroup.center G) :
    (centralAction z).app X = (χ z : k) • 𝟙 X := by
  apply (IsSmooth k G).ι.map_injective
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toFun_injective
  funext v
  exact h.2 z v

/-- A natural endomorphism of the identity acts degreewise on cochain complexes. -/
private def cochainCenter {C : Type*} [Category* C] [Preadditive C]
    (a : CatCenter C) : CatCenter (CochainComplex C ℤ) where
  app K := { f := fun j ↦ a.app (K.X j), comm' := fun i j _ ↦ (a.naturality (K.d i j)).symm }
  naturality {K L} f := by
    apply HomologicalComplex.Hom.ext
    funext j
    exact a.naturality (f.f j)

private lemma cochainCenter_single {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] (a : CatCenter C) (j : ℤ) (X : C) :
    (cochainCenter a).app ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj X) =
      (HomologicalComplex.single C (ComplexShape.up ℤ) j).map (a.app X) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.single_map_f_self, ← cancel_mono
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j X).hom]
  change a.app _ ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j X).hom = _
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    (a.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j X).hom).symm

/-- A natural endomorphism acts by the same scalar on an object and its single complex. -/
private lemma localized_single_scalar {k : Type} [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [HasDerivedCategory C]
    (a : CatCenter C) (j : ℤ) (X : C) (r : k) (h : a.app X = r • 𝟙 X) :
    ((cochainCenter a).localization DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))).app
      ((DerivedCategory.singleFunctor C j).obj X) = r • 𝟙 _ := by
  rw [← DerivedCategory.Q_obj_single_obj, CatCenter.localization_app, cochainCenter_single, h]
  let F := CochainComplex.singleFunctor C j
  change DerivedCategory.Q.map (F.map (r • 𝟙 X)) = r • 𝟙 (DerivedCategory.Q.obj (F.obj X))
  rw [F.map_smul, F.map_id, DerivedCategory.Q.map_smul, DerivedCategory.Q.map_id]

/-- Distinct scalar actions of a categorical center element force Ext to vanish. -/
private lemma ext_subsingleton_of_scalars {k : Type} [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [HasExt C] (a : CatCenter C) {X Y : C} {r s : k}
    (hx : a.app X = r • 𝟙 X) (hy : a.app Y = s • 𝟙 Y) (hne : r ≠ s) (n : ℕ) :
    Subsingleton (Abelian.Ext X Y n) := by
  let := HasDerivedCategory.standard C
  let b := (cochainCenter a).localization DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let e := ((DerivedCategory.singleFunctors C).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (add_neg_cancel _)).app Y
  have hzero (f : (DerivedCategory.singleFunctor C 0).obj X ⟶
      (DerivedCategory.singleFunctor C (-(n : ℤ))).obj Y) : f = 0 := by
    have h := b.naturality f
    rw [localized_single_scalar a _ _ _ hx, localized_single_scalar a _ _ _ hy,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at h
    have hz : (r - s) • f = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  constructor
  intro x y
  apply Abelian.Ext.homEquiv.injective
  change x.hom = y.hom
  rw [← cancel_mono e.hom, hzero (x.hom ≫ e.hom), hzero (y.hom ≫ e.hom)]

private lemma centralCharacters_eq {k G : Type} [Field k] [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{u} k G} {φ ψ : Subgroup.center G →* kˣ}
    (hφ : HasCentralCharacter X φ) (hψ : HasCentralCharacter Y ψ) (n : ℕ)
    (hn : Nontrivial (SmoothExt X Y n)) : φ = ψ := by
  let := smoothAbelian.{u} k G
  let := HasExt.standard (SmoothRep.{u} k G)
  apply MonoidHom.ext
  intro z
  apply Units.ext
  by_contra hne
  have hSub : Subsingleton (Abelian.Ext X Y n) :=
    ext_subsingleton_of_scalars (centralAction z)
      (centralAction_scalar hφ z) (centralAction_scalar hψ z) hne n
  exact (not_nontrivial_iff_subsingleton.mpr hSub) hn

end OMA.S_mo_457137

theorem OMA.solution : type_of% @OMA.S_mo_457137.main := by
  intro p hp X Y φ _ _ hφ hY hExt
  obtain ⟨ψ, hψ⟩ := hY
  obtain ⟨n, _, hn⟩ := hExt
  exact (centralCharacters_eq hφ hψ n hn) ▸ hψ
