import OMAStatements.S_mo_459000

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open OMA.S_mo_459000

universe v u

private theorem triangleFacts {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∃ U : Triangle C, U ∈ distTriang C ∧ U.obj₁ = X ∧ U.obj₂ = Y ∧
      U.obj₃ = Z ∧ HEq U.mor₁ f ∧ HEq U.mor₂ g) :
    (IsIso f → IsZero Z) ∧ (IsZero X → IsIso g) ∧
      (IsIso g → IsZero X) ∧ (IsZero Z → IsIso f) := by
  obtain ⟨U, hU, rfl, rfl, rfl, hf, hg⟩ := h
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact ⟨(U.isZero₃_iff_isIso₁ hU).2, (U.isZero₁_iff_isIso₂ hU).1,
    (U.isZero₁_iff_isIso₂ hU).2, (U.isZero₃_iff_isIso₁ hU).1⟩

private theorem zeroIhom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] [Preadditive C]
    {X : C} (h : IsZero X) (M : C) : IsZero (X ⟶[C] M) := by
  rw [IsZero.iff_id_eq_zero]
  apply MonoidalClosed.uncurry_injective
  let Y := (X ⟶[C] M)
  apply (cancel_epi (β_ Y X).hom).1
  apply MonoidalClosed.curry_injective
  exact h.eq_of_src _ _

theorem OMA.solution : type_of% @OMA.S_mo_459000.main := by
  intro C _ _ _ _ _ _ _ _ _ T hT hu ha ht hh
  have hab := (triangleFacts _ _ (ht T.obj₁)).1 ha
  have hba := hab.of_iso (β_ T.obj₃ T.obj₁)
  have hb := (triangleFacts _ _ (ht T.obj₃)).2.1 hba
  have hb' : IsIso (T.mor₂ ▷ T.obj₃) := by
    have he : T.mor₂ ▷ T.obj₃ =
        (β_ T.obj₃ T.obj₂).inv ≫ (T.obj₃ ◁ T.mor₂) ≫ (β_ T.obj₃ T.obj₃).hom := by
      rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  have facts := fun N => triangleFacts _ _ (hh N)
  have e (N : C) : N ≅ (T.obj₂ ⟶[C] N) :=
    by
      rw [hu]
      exact MonoidalClosed.unitNatIso.app N
  have az (M : C) : IsZero (T.obj₃ ⟶[C] (T.obj₁ ⟶[C] M)) := by
    exact (zeroIhom hab M).of_iso
      (MonoidalClosed.ihomCurryIso _ _ _).symm
  have bz (M : C) : IsZero (T.obj₁ ⟶[C] (T.obj₃ ⟶[C] M)) := by
    exact (zeroIhom hba M).of_iso
      (MonoidalClosed.ihomCurryIso _ _ _).symm
  have ac (M : C) := (facts (T.obj₁ ⟶[C] M)).2.1 (az M)
  have bc (M : C) := (facts (T.obj₃ ⟶[C] M)).2.2.2 (bz M)
  refine ⟨hab, hba, hb, hb', ⟨(asIso (T.obj₃ ◁ T.mor₂)).symm ≪≫ eqToIso (congrArg (T.obj₃ ⊗ ·) hu)
    ≪≫ ρ_ _⟩, ?_, ?_, ?_, ?_⟩
  · intro M
    letI := ac M
    exact ⟨ac M, ⟨(asIso ((MonoidalClosed.pre T.mor₁).app (T.obj₁ ⟶[C] M))).symm ≪≫ (e _).symm⟩, az M⟩
  · intro M
    letI := bc M
    exact ⟨bc M, ⟨asIso ((MonoidalClosed.pre T.mor₂).app (T.obj₃ ⟶[C] M)) ≪≫ (e _).symm⟩, bz M⟩
  · intro N
    have h : IsIso ((MonoidalClosed.pre T.mor₁).app N) ↔ IsZero (T.obj₃ ⟶[C] N) :=
      ⟨(facts N).2.2.1, (facts N).2.1⟩
    have j : (∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M))) ↔
        IsZero (T.obj₃ ⟶[C] N) := by
      constructor
      · rintro ⟨M, ⟨i⟩⟩
        exact (az M).of_iso ((ihom T.obj₃).mapIso i)
      · intro hz
        letI := h.mpr hz
        exact ⟨N, ⟨e N ≪≫ asIso ((MonoidalClosed.pre T.mor₁).app N)⟩⟩
    exact ⟨h.trans j.symm, j⟩
  · intro N
    have h : IsIso ((MonoidalClosed.pre T.mor₂).app N) ↔ IsZero (T.obj₁ ⟶[C] N) :=
      ⟨(facts N).1, (facts N).2.2.2⟩
    have j : (∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M))) ↔
        IsZero (T.obj₁ ⟶[C] N) := by
      constructor
      · rintro ⟨M, ⟨i⟩⟩
        exact (bz M).of_iso ((ihom T.obj₁).mapIso i)
      · intro hz
        letI := h.mpr hz
        exact ⟨N, ⟨e N ≪≫ (asIso ((MonoidalClosed.pre T.mor₂).app N)).symm⟩⟩
    exact ⟨h.trans j.symm, j⟩
