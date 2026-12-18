import OMAStatements.S_mo_365271

open CategoryTheory CategoryTheory.Idempotents
open OMA.S_mo_365271

namespace OMA.X_mo_365271

noncomputable section

private abbrev TwoElementMonoid : Type := WithZero PUnit
private abbrev OneObject := SingleObj TwoElementMonoid
private abbrev SplitObjects := Karoubi OneObject

private abbrev star : OneObject := SingleObj.star TwoElementMonoid

private def zeroArrow : star ⟶ star := (0 : TwoElementMonoid)

private abbrev includeOriginal : OneObject ⥤ SplitObjects := toKaroubi OneObject

private def splitZero : SplitObjects where
  X := star
  p := (0 : TwoElementMonoid)
  idem := by
    change (0 : TwoElementMonoid) * 0 = 0
    exact zero_mul _

/-- Copresheaves into types extend across the Karoubi envelope. -/
private def restrictEquiv : Copresheaves SplitObjects ≌ Copresheaves OneObject := by
  let : IsIdempotentComplete (Type 0) :=
    (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr
      (fun _ _ _ => inferInstance)
  let : (pullback includeOriginal).IsEquivalence := by
    unfold pullback
    infer_instance
  exact (pullback includeOriginal).asEquivalence

private theorem kills_zero (f : SplitObjects ⥤ OneObject) :
    (includeOriginal ⋙ f).map zeroArrow = 𝟙 _ := by
  have h := congrArg (fun g : splitZero ⟶ splitZero => f.map g) splitZero.decompId
  simp only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at h
  let p : TwoElementMonoid := f.map splitZero.decompId_p
  let i : TwoElementMonoid := f.map splitZero.decompId_i
  change (1 : TwoElementMonoid) = p * i at h
  change f.map (includeOriginal.map splitZero.p) = _
  rw [splitZero.decomp_p, Functor.map_comp]
  change i * p = 1
  exact (mul_comm _ _).trans h.symm

/-- The representable copresheaf sees the original nonidentity idempotent. -/
private theorem extension_not_pullback : ¬ IsPullback restrictEquiv.inverse := by
  rintro ⟨f, ⟨hf⟩⟩
  let X : Copresheaves OneObject := coyoneda.obj (Opposite.op star)
  have hc : includeOriginal ⋙ restrictEquiv.inverse.obj X ≅ X :=
    restrictEquiv.counitIso.app X
  have hfX : restrictEquiv.inverse.obj X ≅ f ⋙ X := hf.app X
  let i : (includeOriginal ⋙ f) ⋙ X ≅ X :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft includeOriginal hfX.symm ≪≫ hc
  have hi := i.hom.naturality zeroArrow
  have hz : ((includeOriginal ⋙ f) ⋙ X).map zeroArrow = 𝟙 _ := by
    rw [Functor.comp_map, kills_zero]
    exact X.map_id _
  rw [hz, Category.id_comp] at hi
  have hid := (cancel_epi_id (i.hom.app star)).mp hi.symm
  have h01 := congrArg (fun m : X.obj star ⟶ X.obj star => m (1 : TwoElementMonoid)) hid
  change (𝟙 star ≫ zeroArrow) = 𝟙 star at h01
  rw [Category.id_comp] at h01
  exact (zero_ne_one : (0 : TwoElementMonoid) ≠ 1) h01

private theorem restriction_not_rightKan : ¬ IsRightKan restrictEquiv.functor := by
  rintro ⟨f, ⟨adj⟩⟩
  exact extension_not_pullback ⟨f, ⟨restrictEquiv.symm.toAdjunction.leftAdjointUniq adj⟩⟩

private theorem rightAdjoint_isPra {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : Copresheaves C ⥤ Copresheaves D) [F.IsRightAdjoint] : IsPra F := by
  unfold IsPra
  infer_instance

private theorem pullback_identity (C : Type) [SmallCategory C] :
    pullback (𝟭 C) = 𝟭 (Copresheaves C) :=
  Functor.whiskeringLeft_obj_id

private theorem equivalent_identity {C D : Type} [SmallCategory C] [SmallCategory D]
    (e : Copresheaves C ≌ Copresheaves D) :
    Nonempty (e.functor ≅ (CategoryTheory.Equivalence.refl (C := Copresheaves C)).functor ⋙
      𝟭 (Copresheaves C) ⋙ e.functor) :=
  ⟨(Functor.leftUnitor e.functor).symm ≪≫
    (Functor.leftUnitor (𝟭 (Copresheaves C) ⋙ e.functor)).symm⟩

end

end OMA.X_mo_365271

open OMA.X_mo_365271 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365271.main) := by
  rintro (⟨P, hP, hPull⟩ | ⟨P, hP, hKan⟩)
  · let i := 𝟭 (Copresheaves OneObject)
    have hPra := rightAdjoint_isPra i
    have hId : IsPullback i :=
      ⟨𝟭 OneObject, ⟨eqToIso (pullback_identity OneObject).symm⟩⟩
    have hOnId := (hPull _ _ i hPra).mpr hId
    let e := restrictEquiv.symm
    have hOnEquiv := (hP OneObject OneObject OneObject SplitObjects
      CategoryTheory.Equivalence.refl e i e.functor hPra (rightAdjoint_isPra e.functor)
      (equivalent_identity e)).mp hOnId
    exact extension_not_pullback ((hPull _ _ e.functor (rightAdjoint_isPra e.functor)).mp hOnEquiv)
  · let i := 𝟭 (Copresheaves SplitObjects)
    have hPra := rightAdjoint_isPra i
    have hId : IsRightKan i :=
      ⟨𝟭 SplitObjects, ⟨Adjunction.id.ofNatIsoLeft (eqToIso (pullback_identity SplitObjects).symm)⟩⟩
    have hOnId := (hKan _ _ i hPra).mpr hId
    let e := restrictEquiv
    have hOnEquiv := (hP SplitObjects SplitObjects SplitObjects OneObject
      CategoryTheory.Equivalence.refl e i e.functor hPra (rightAdjoint_isPra e.functor)
      (equivalent_identity e)).mp hOnId
    exact restriction_not_rightKan ((hKan _ _ e.functor (rightAdjoint_isPra e.functor)).mp hOnEquiv)
