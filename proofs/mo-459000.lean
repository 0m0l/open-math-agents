import OMAStatements.S_mo_459000
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_459000.main := by
  intro C _ _ _ _ _ _ _ _ _ T _hT hobj2 hA_idem htensor_exact hihom_exact
  -- Helper: from a triangle with specified objects and HEq morphisms, deduce IsIso/IsZero relations
  have hzero3_of_iso1 : ∀ {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃),
      (∃ T' : Triangle C, T' ∈ distTriang C ∧ T'.obj₁ = X₁ ∧ T'.obj₂ = X₂ ∧ T'.obj₃ = X₃ ∧
        HEq T'.mor₁ f ∧ HEq T'.mor₂ g) → IsIso f → IsZero X₃ := by
    rintro X₁ X₂ X₃ f g ⟨T', hT', h1, h2, h3, hm1, hm2⟩ hf
    subst h1; subst h2; subst h3
    cases eq_of_heq hm1
    exact T'.isZero₃_of_isIso₁ hT' hf
  have hiso2_of_zero1 : ∀ {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃),
      (∃ T' : Triangle C, T' ∈ distTriang C ∧ T'.obj₁ = X₁ ∧ T'.obj₂ = X₂ ∧ T'.obj₃ = X₃ ∧
        HEq T'.mor₁ f ∧ HEq T'.mor₂ g) → IsZero X₁ → IsIso g := by
    rintro X₁ X₂ X₃ f g ⟨T', hT', h1, h2, h3, hm1, hm2⟩ hz
    subst h1; subst h2; subst h3
    cases eq_of_heq hm2
    exact (T'.isZero₁_iff_isIso₂ hT').1 hz
  have hiso1_of_zero3 : ∀ {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃),
      (∃ T' : Triangle C, T' ∈ distTriang C ∧ T'.obj₁ = X₁ ∧ T'.obj₂ = X₂ ∧ T'.obj₃ = X₃ ∧
        HEq T'.mor₁ f ∧ HEq T'.mor₂ g) → IsZero X₃ → IsIso f := by
    rintro X₁ X₂ X₃ f g ⟨T', hT', h1, h2, h3, hm1, hm2⟩ hz
    subst h1; subst h2; subst h3
    cases eq_of_heq hm1
    exact (T'.isZero₃_iff_isIso₁ hT').1 hz
  -- Tensor-hom currying isomorphism: (X ⟶[C] (Y ⟶[C] M)) ≅ ((Y ⊗ X) ⟶[C] M)
  let ihomTensorIso : ∀ (X Y M : C), (X ⟶[C] (Y ⟶[C] M)) ≅ ((Y ⊗ X) ⟶[C] M) := fun X Y M =>
    { hom := MonoidalClosed.curry ((α_ Y X (X ⟶[C] (Y ⟶[C] M))).hom ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 (X ⟶[C] (Y ⟶[C] M)))))
      inv := MonoidalClosed.curry (MonoidalClosed.curry ((α_ Y X ((Y ⊗ X) ⟶[C] M)).inv ≫
        MonoidalClosed.uncurry (𝟙 ((Y ⊗ X) ⟶[C] M))))
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
          associator_inv_naturality_right_assoc, ← MonoidalClosed.uncurry_natural_left,
          Category.comp_id, MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]
      inv_hom_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          associator_naturality_right_assoc, ← MonoidalClosed.uncurry_natural_left,
          ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc] }
  have hihomTensor_nat : ∀ {X' X : C} (f : X' ⟶ X) (Y M : C),
      (MonoidalClosed.pre f).app (Y ⟶[C] M) ≫ (ihomTensorIso X' Y M).hom =
        (ihomTensorIso X Y M).hom ≫ (MonoidalClosed.pre (Y ◁ f)).app M := by
    intro X' X f Y M
    apply MonoidalClosed.uncurry_injective
    dsimp [ihomTensorIso]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      associator_naturality_right_assoc, ← MonoidalClosed.uncurry_natural_left,
      ← MonoidalClosed.uncurry_natural_left, Category.comp_id]
    have hpre1 : MonoidalClosed.uncurry ((MonoidalClosed.pre f).app (Y ⟶[C] M)) =
        (f ▷ (X ⟶[C] (Y ⟶[C] M))) ≫ MonoidalClosed.uncurry (𝟙 (X ⟶[C] (Y ⟶[C] M))) := by
      have := MonoidalClosed.uncurry_pre_app (f := 𝟙 (X ⟶[C] (Y ⟶[C] M))) (g := f)
      simpa using this
    rw [hpre1, MonoidalClosed.uncurry_natural_left]
    have hpre2 : MonoidalClosed.uncurry
        (MonoidalClosed.curry ((α_ Y X (X ⟶[C] (Y ⟶[C] M))).hom ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 (X ⟶[C] (Y ⟶[C] M))))) ≫
          (MonoidalClosed.pre (Y ◁ f)).app M) =
        ((Y ◁ f) ▷ (X ⟶[C] (Y ⟶[C] M))) ≫ (α_ Y X (X ⟶[C] (Y ⟶[C] M))).hom ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 (X ⟶[C] (Y ⟶[C] M)))) := by
      rw [MonoidalClosed.uncurry_pre_app (g := Y ◁ f), MonoidalClosed.uncurry_curry]
    rw [hpre2, associator_naturality_middle_assoc]
  -- Helper: internal Hom out of a zero object is zero
  have hihom_zero_left : ∀ {Z M : C}, IsZero Z → IsZero (Z ⟶[C] M) := by
    intro Z M hZ
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    have hZZ : IsZero (Z ⊗ (Z ⟶[C] M)) := by
      rw [IsZero.iff_id_eq_zero]
      have h1 : 𝟙 (Z ⊗ (Z ⟶[C] M)) = (β_ Z (Z ⟶[C] M)).hom ≫
          𝟙 ((Z ⟶[C] M) ⊗ Z) ≫ (β_ (Z ⟶[C] M) Z).hom := by simp
      rw [h1]
      have h2 : IsZero ((Z ⟶[C] M) ⊗ Z) := (tensorLeft (Z ⟶[C] M)).map_isZero hZ
      rw [h2.eq_of_src (𝟙 _) 0, zero_comp, comp_zero]
    exact hZZ.eq_of_src _ _
  -- Helper: pre is natural/isomorphism-preserving
  have hiso_pre_of_iso : ∀ {X Y : C} (f : X ⟶ Y) (M : C), IsIso f →
      IsIso ((MonoidalClosed.pre f).app M) := by
    intro X Y f M hf
    refine ⟨(MonoidalClosed.pre (inv f)).app M, ?_, ?_⟩
    · have := congrArg (fun η => η.app M) (MonoidalClosed.pre_map (inv f) f)
      dsimp at this
      rw [← this, IsIso.inv_hom_id, MonoidalClosed.pre_id]; rfl
    · have := congrArg (fun η => η.app M) (MonoidalClosed.pre_map f (inv f))
      dsimp at this
      rw [← this, IsIso.hom_inv_id, MonoidalClosed.pre_id]; rfl
  -- (1) A ⊗ B and B ⊗ A are zero objects
  have hAB_zero : IsZero (T.obj₁ ⊗ T.obj₃) :=
    hzero3_of_iso1 (T.obj₁ ◁ T.mor₁) (T.obj₁ ◁ T.mor₂) (htensor_exact T.obj₁) hA_idem
  have hBA_zero : IsZero (T.obj₃ ⊗ T.obj₁) :=
    hAB_zero.of_iso (β_ T.obj₃ T.obj₁)
  -- (2) B ◁ ι and ι ▷ B are isomorphisms, hence B ⊗ B ≅ B
  have hBι_iso : IsIso (T.obj₃ ◁ T.mor₂) :=
    hiso2_of_zero1 (T.obj₃ ◁ T.mor₁) (T.obj₃ ◁ T.mor₂) (htensor_exact T.obj₃) hBA_zero
  have hιB_iso : IsIso (T.mor₂ ▷ T.obj₃) := by
    have hcomm : T.mor₂ ▷ T.obj₃ = (β_ T.obj₂ T.obj₃).hom ≫ (T.obj₃ ◁ T.mor₂) ≫
        (β_ T.obj₃ T.obj₃).hom := by simp
    rw [hcomm]
    infer_instance
  have hBB_iso_B : Nonempty (T.obj₃ ⊗ T.obj₃ ≅ T.obj₃) := by
    have e2 : T.obj₃ ⊗ T.obj₂ ≅ T.obj₃ := by
      rw [hobj2]; exact ρ_ T.obj₃
    exact ⟨(asIso (T.obj₃ ◁ T.mor₂)).symm ≪≫ e2⟩
  -- Helper for (3) and (4): pre f at (Y ⟶[C] M) is iso whenever Y ◁ f is iso
  have hiso_pre_ihom : ∀ {X' X : C} (f : X' ⟶ X) (Y M : C), IsIso (Y ◁ f) →
      IsIso ((MonoidalClosed.pre f).app (Y ⟶[C] M)) := by
    intro X' X f Y M hf
    have h1 := hihomTensor_nat f Y M
    have hpre := hiso_pre_of_iso (Y ◁ f) M hf
    have he1 : IsIso (ihomTensorIso X Y M).hom := (ihomTensorIso X Y M).isIso_hom
    have he2 : IsIso (ihomTensorIso X' Y M).hom := (ihomTensorIso X' Y M).isIso_hom
    have hcomp : IsIso ((ihomTensorIso X Y M).hom ≫ (MonoidalClosed.pre (Y ◁ f)).app M) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ he1 hpre
    rw [← h1] at hcomp
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ he2 hcomp
  -- Helper: unit iso using hobj2
  have hunitIso : ∀ N : C, (T.obj₂ ⟶[C] N) ≅ N := fun N => by
    rw [hobj2]
    exact
      { hom := (λ_ ((𝟙_ C) ⟶[C] N)).inv ≫ (ihom.ev (𝟙_ C)).app N
        inv := MonoidalClosed.curry (λ_ N).hom
        hom_inv_id := by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_id_eq_ev, MonoidalCategory.whiskerLeft_comp,
            Category.assoc, leftUnitor_naturality, ← Category.assoc,
            leftUnitor_naturality, Iso.hom_inv_id, Category.id_comp]
        inv_hom_id := by
          rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Iso.inv_hom_id] }
  -- (3) Properties of A ⟶[C] M
  have hpart3 : ∀ M : C,
      IsIso ((MonoidalClosed.pre T.mor₁).app (T.obj₁ ⟶[C] M)) ∧
      Nonempty ((T.obj₁ ⟶[C] (T.obj₁ ⟶[C] M)) ≅ (T.obj₁ ⟶[C] M)) ∧
      IsZero (T.obj₃ ⟶[C] (T.obj₁ ⟶[C] M)) := by
    intro M
    have hiso : IsIso ((MonoidalClosed.pre T.mor₁).app (T.obj₁ ⟶[C] M)) :=
      hiso_pre_ihom T.mor₁ T.obj₁ M hA_idem
    refine ⟨hiso, ⟨(asIso ((MonoidalClosed.pre T.mor₁).app (T.obj₁ ⟶[C] M))).symm ≪≫
      hunitIso (T.obj₁ ⟶[C] M)⟩, ?_⟩
    exact (hihom_zero_left hAB_zero).of_iso (ihomTensorIso T.obj₃ T.obj₁ M)
  -- (4) Properties of B ⟶[C] M
  have hpart4 : ∀ M : C,
      IsIso ((MonoidalClosed.pre T.mor₂).app (T.obj₃ ⟶[C] M)) ∧
      Nonempty ((T.obj₃ ⟶[C] (T.obj₃ ⟶[C] M)) ≅ (T.obj₃ ⟶[C] M)) ∧
      IsZero (T.obj₁ ⟶[C] (T.obj₃ ⟶[C] M)) := by
    intro M
    have hiso : IsIso ((MonoidalClosed.pre T.mor₂).app (T.obj₃ ⟶[C] M)) :=
      hiso_pre_ihom T.mor₂ T.obj₃ M hBι_iso
    refine ⟨hiso, ⟨(asIso ((MonoidalClosed.pre T.mor₂).app (T.obj₃ ⟶[C] M))) ≪≫
      hunitIso (T.obj₃ ⟶[C] M)⟩, ?_⟩
    exact (hihom_zero_left hBA_zero).of_iso (ihomTensorIso T.obj₁ T.obj₃ M)
  -- (5) TFAE for A-complete / solid objects
  have hpart5 : ∀ N : C,
      (IsIso ((MonoidalClosed.pre T.mor₁).app N) ↔ ∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M))) ∧
      ((∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M))) ↔ IsZero (T.obj₃ ⟶[C] N)) := by
    intro N
    have h12 : IsIso ((MonoidalClosed.pre T.mor₁).app N) → ∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M)) :=
      fun h => ⟨N, ⟨(hunitIso N).symm ≪≫ asIso ((MonoidalClosed.pre T.mor₁).app N)⟩⟩
    have h23 : (∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M))) → IsZero (T.obj₃ ⟶[C] N) := by
      rintro ⟨M, ⟨e⟩⟩
      exact (hpart3 M).2.2.of_iso ((ihom T.obj₃).mapIso e)
    have h31 : IsZero (T.obj₃ ⟶[C] N) → IsIso ((MonoidalClosed.pre T.mor₁).app N) :=
      fun hz => hiso2_of_zero1 ((MonoidalClosed.pre T.mor₂).app N)
        ((MonoidalClosed.pre T.mor₁).app N) (hihom_exact N) hz
    exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩
  -- (6) TFAE for B-local objects
  have hpart6 : ∀ N : C,
      (IsIso ((MonoidalClosed.pre T.mor₂).app N) ↔ ∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M))) ∧
      ((∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M))) ↔ IsZero (T.obj₁ ⟶[C] N)) := by
    intro N
    have h12 : IsIso ((MonoidalClosed.pre T.mor₂).app N) → ∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M)) :=
      fun h => ⟨N, ⟨(hunitIso N).symm ≪≫ (asIso ((MonoidalClosed.pre T.mor₂).app N)).symm⟩⟩
    have h23 : (∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M))) → IsZero (T.obj₁ ⟶[C] N) := by
      rintro ⟨M, ⟨e⟩⟩
      exact (hpart4 M).2.2.of_iso ((ihom T.obj₁).mapIso e)
    have h31 : IsZero (T.obj₁ ⟶[C] N) → IsIso ((MonoidalClosed.pre T.mor₂).app N) :=
      fun hz => hiso1_of_zero3 ((MonoidalClosed.pre T.mor₂).app N)
        ((MonoidalClosed.pre T.mor₁).app N) (hihom_exact N) hz
    exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩
  exact ⟨hAB_zero, hBA_zero, hBι_iso, hιB_iso, hBB_iso_B, hpart3, hpart4, hpart5, hpart6⟩
