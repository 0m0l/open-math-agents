import OMAStatements.S_mo_490726

open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory
open OMA.S_mo_490726

namespace MO490726

universe u

variable {R : Type u} [CommRing R]

abbrev Mod (R : Type u) [CommRing R] := ModuleCat.{u} R
abbrev Cpx (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{u} R) ℤ

/-! ### Section 1: Basic tensor, flip, shift, mapping cone, and short exact lemmas -/

lemma acyclic_of_iso {K L : Cpx R} (e : K ≅ L) (hK : K.Acyclic) : L.Acyclic :=
  fun n => (exactAt_iff_of_quasiIsoAt e.hom n).mp (hK n)

lemma quasiIso_of_iso_square {K₁ K₂ L₁ L₂ : Cpx R} (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂)
    (e₁ : K₁ ≅ L₁) (e₂ : K₂ ≅ L₂) (h : e₁.hom ≫ g = f ≫ e₂.hom) :
    QuasiIso f ↔ QuasiIso g :=
  quasiIso_iff_of_arrow_mk_iso f g (Arrow.isoMk e₁ e₂ h)

lemma isKFlat_of_iso {K L : Cpx R} (e : K ≅ L) (hK : IsKFlat R K) : IsKFlat R L :=
  fun C _ hC => acyclic_of_iso (e ⊗ᵢ Iso.refl C) (hK C hC)

lemma quasiIso_iff_acyclic_mappingCone {K L : Cpx R} (q : K ⟶ L) :
    QuasiIso q ↔ (CochainComplex.mappingCone q).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  have h1 : QuasiIso q ↔
      HomotopyCategory.quasiIso (Mod R) (.up ℤ) ((HomotopyCategory.quotient _ _).map q) := by
    rw [HomotopyCategory.mem_quasiIso_iff, quasiIso_iff]
    refine forall_congr' (fun n => ?_)
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors (Mod R) (.up ℤ) n) q).symm
  rw [h1, HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ObjectProperty.trW_iff_of_distinguished _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished q)

noncomputable def tensorFlipIso (K L : Cpx R) : K ⊗ L ≅ L ⊗ K :=
  let e : HomologicalComplex.mapBifunctor K L (curriedTensor (Mod R)) (.up ℤ) ≅
      HomologicalComplex.mapBifunctor K L (curriedTensor (Mod R)).flip (.up ℤ) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun j =>
        { hom := mapBifunctorDesc (fun i₁ i₂ h => (β_ (K.X i₁) (L.X i₂)).hom ≫
            ιMapBifunctor K L (curriedTensor (Mod R)).flip (.up ℤ) i₁ i₂ j h)
          inv := mapBifunctorDesc (fun i₁ i₂ h => (β_ (L.X i₂) (K.X i₁)).hom ≫
            ιMapBifunctor K L (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ j h)
          hom_inv_id := by
            apply mapBifunctor.hom_ext; intro i₁ i₂ h
            simp [ι_mapBifunctorDesc_assoc]
          inv_hom_id := by
            apply mapBifunctor.hom_ext; intro i₁ i₂ h
            simp [ι_mapBifunctorDesc_assoc] })
      (fun j j' (hjj' : j + 1 = j') => by
        apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = j)
        have h1 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (i₁ + 1, i₂) = j' := by
          change i₁ + 1 + i₂ = j'; omega
        have h2 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (i₁, i₂ + 1) = j' := by
          change i₁ + (i₂ + 1) = j'; omega
        simp only [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.add_comp,
          mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, ι_mapBifunctorDesc_assoc,
          mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
        congr 1
        · rw [mapBifunctor.d₁_eq (h' := h1) _ _ _ _ rfl,
            mapBifunctor.d₁_eq (h' := h1) _ _ _ _ rfl]
          simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Units.smul_def,
            Category.assoc, ι_mapBifunctorDesc, curriedTensor_map_app,
            Functor.flip_map_app, curriedTensor_obj_map]
          congr 1; rw [← Category.assoc, ← Category.assoc]; congr 1
          exact (BraidedCategory.braiding_naturality_left (K.d i₁ (i₁ + 1)) (L.X i₂)).symm
        · rw [mapBifunctor.d₂_eq (h' := h2) _ _ _ _ _ rfl,
            mapBifunctor.d₂_eq (h' := h2) _ _ _ _ _ rfl]
          simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Units.smul_def,
            Category.assoc, ι_mapBifunctorDesc, curriedTensor_map_app, Functor.flip_obj_map,
            curriedTensor_obj_map]
          congr 1; rw [← Category.assoc, ← Category.assoc]; congr 1
          exact (BraidedCategory.braiding_naturality_right (K.X i₁) (L.d i₂ (i₂ + 1))).symm)
  e ≪≫ HomologicalComplex.mapBifunctorFlipIso L K (curriedTensor (Mod R)) (.up ℤ)

lemma tensorFlipIso_hom_naturality {K₁ K₂ L₁ L₂ : Cpx R} (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) :
    (f ⊗ₘ g) ≫ (tensorFlipIso K₂ L₂).hom = (tensorFlipIso K₁ L₁).hom ≫ (g ⊗ₘ f) := by
  apply HomologicalComplex.hom_ext; intro j
  apply mapBifunctor.hom_ext; intro i₁ i₂ h
  change ιMapBifunctor K₁ L₁ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ j h ≫
    (HomologicalComplex.tensorHom f g).f j ≫ (tensorFlipIso K₂ L₂).hom.f j =
    ιMapBifunctor K₁ L₁ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ j h ≫
    (tensorFlipIso K₁ L₁).hom.f j ≫ (HomologicalComplex.tensorHom g f).f j
  simp only [tensorFlipIso, Iso.trans_hom, comp_f, Category.assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [← HomologicalComplex.comp_f (mapBifunctorFlipIso L₁ K₁ _ _).hom,
    ← HomologicalComplex.mapBifunctorFlipIso_hom_naturality g f]
  dsimp only [HomologicalComplex.Hom.isoOfComponents, comp_f]
  simp only [Category.assoc, ι_mapBifunctorDesc_assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc,
    Functor.flip_map_app, Functor.flip_obj_map, curriedTensor_map_app, curriedTensor_obj_map]
  have hnat : (f.f i₁ ▷ L₁.X i₂) ≫ (K₂.X i₁ ◁ g.f i₂) ≫ (β_ (K₂.X i₁) (L₂.X i₂)).hom =
      (β_ (K₁.X i₁) (L₁.X i₂)).hom ≫ (L₁.X i₂ ◁ f.f i₁) ≫ (g.f i₂ ▷ K₂.X i₁) := by
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def,
      BraidedCategory.braiding_naturality, MonoidalCategory.tensorHom_def']
  exact (reassoc_of% hnat) _

noncomputable def tensorShift₂Iso (K L : Cpx R) (n : ℤ) :
    K ⊗ (L⟦n⟧) ≅ (K ⊗ L)⟦n⟧ :=
  CochainComplex.mapBifunctorShift₂Iso K L (curriedTensor (Mod R)) n

/-! #### Tensoring commutes with mapping cones -/

private noncomputable def tensorConeHom (K : Cpx R) {C₁ C₂ : Cpx R} (q : C₁ ⟶ C₂) (n : ℤ) :
    (K ⊗ CochainComplex.mappingCone q).X n ⟶ (CochainComplex.mappingCone (𝟙 K ⊗ₘ q)).X n :=
  mapBifunctorDesc (fun i₁ i₂ (h : i₁ + i₂ = n) =>
    ((ComplexShape.up ℤ).ε i₁ : ℤ) •
      ((K.X i₁) ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) ≫
      ιTensorObj K C₁ i₁ (i₂ + 1) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (𝟙 K ⊗ₘ q)).v (n + 1) n (by omega) +
    ((K.X i₁) ◁ (CochainComplex.mappingCone.snd q).v i₂ i₂ (add_zero _)) ≫
      ιTensorObj K C₂ i₁ i₂ n h ≫
      (CochainComplex.mappingCone.inr (𝟙 K ⊗ₘ q)).f n)

private noncomputable def tensorConeInv (K : Cpx R) {C₁ C₂ : Cpx R} (q : C₁ ⟶ C₂) (n : ℤ) :
    (CochainComplex.mappingCone (𝟙 K ⊗ₘ q)).X n ⟶ (K ⊗ CochainComplex.mappingCone q).X n :=
  (CochainComplex.mappingCone.fst (𝟙 K ⊗ₘ q)).1.v n (n + 1) rfl ≫
    mapBifunctorDesc (fun i₁ i₂ (h : i₁ + i₂ = n + 1) =>
      ((ComplexShape.up ℤ).ε i₁ : ℤ) •
        ((K.X i₁) ◁ (CochainComplex.mappingCone.inl q).v i₂ (i₂ - 1) (by omega)) ≫
        ιTensorObj K (CochainComplex.mappingCone q) i₁ (i₂ - 1) n (by omega)) +
  (CochainComplex.mappingCone.snd (𝟙 K ⊗ₘ q)).v n n (add_zero _) ≫
    mapBifunctorDesc (fun i₁ i₂ (h : i₁ + i₂ = n) =>
      ((K.X i₁) ◁ (CochainComplex.mappingCone.inr q).f i₂) ≫
        ιTensorObj K (CochainComplex.mappingCone q) i₁ i₂ n h)

private lemma tensorCone_hom_inv (K : Cpx R) {C₁ C₂ : Cpx R} (q : C₁ ⟶ C₂) (n : ℤ) :
    tensorConeHom K q n ≫ tensorConeInv K q n = 𝟙 _ := by
  apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
  have hε2 : ((ComplexShape.up ℤ).ε i₁ : ℤ) * ((ComplexShape.up ℤ).ε i₁ : ℤ) = 1 := by simp
  dsimp only [tensorConeHom, tensorConeInv]
  rw [ι_mapBifunctorDesc_assoc]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    CochainComplex.mappingCone.inl_v_fst_v_assoc,
    CochainComplex.mappingCone.inr_f_fst_v_assoc,
    CochainComplex.mappingCone.inl_v_snd_v_assoc,
    CochainComplex.mappingCone.inr_f_snd_v_assoc,
    zero_comp, comp_zero, add_zero, zero_add, smul_zero,
    ι_mapBifunctorDesc, smul_smul, hε2, one_smul]
  have hterm1 : (K.X i₁ ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) ≫
      (K.X i₁ ◁ (CochainComplex.mappingCone.inl q).v (i₂ + 1) (i₂ + 1 - 1) (by omega)) ≫
      ιTensorObj K (CochainComplex.mappingCone q) i₁ (i₂ + 1 - 1) n (by omega) =
      (K.X i₁ ◁ ((CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl ≫
        (CochainComplex.mappingCone.inl q).v (i₂ + 1) i₂ (by omega))) ≫
      ιTensorObj K (CochainComplex.mappingCone q) i₁ i₂ n h := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hs : ∀ (k : ℤ) (hk : k = i₂) (hp : i₂ + 1 + -1 = k) (hq : i₁ + k = n),
        (K.X i₁ ◁ ((CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl ≫
          (CochainComplex.mappingCone.inl q).v (i₂ + 1) k hp)) ≫
          ιTensorObj K (CochainComplex.mappingCone q) i₁ k n hq =
        (K.X i₁ ◁ ((CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl ≫
          (CochainComplex.mappingCone.inl q).v (i₂ + 1) i₂ (by omega))) ≫
          ιTensorObj K (CochainComplex.mappingCone q) i₁ i₂ n h := by
      rintro _ rfl _ _; rfl
    exact hs (i₂ + 1 - 1) (by omega) _ _
  rw [hterm1, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← Preadditive.add_comp, ← MonoidalPreadditive.whiskerLeft_add,
    CochainComplex.mappingCone.id_X q i₂ (i₂ + 1) rfl,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (Category.comp_id _).symm

private lemma tensorCone_inv_hom (K : Cpx R) {C₁ C₂ : Cpx R} (q : C₁ ⟶ C₂) (n : ℤ) :
    tensorConeInv K q n ≫ tensorConeHom K q n = 𝟙 _ := by
  rw [CochainComplex.mappingCone.ext_from_iff (𝟙 K ⊗ₘ q) (n + 1) n (by omega)]
  have hε2 : ∀ i : ℤ, ((ComplexShape.up ℤ).ε i : ℤ) * ((ComplexShape.up ℤ).ε i : ℤ) = 1 :=
    fun i => by simp
  constructor
  · apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n + 1)
    dsimp only [tensorConeHom, tensorConeInv]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      CochainComplex.mappingCone.inl_v_fst_v_assoc,
      CochainComplex.mappingCone.inl_v_snd_v_assoc,
      zero_comp, add_zero, ι_mapBifunctorDesc_assoc,
      Preadditive.zsmul_comp, Category.comp_id]
    rw [ι_mapBifunctorDesc]
    simp only [Preadditive.comp_add, Preadditive.comp_zsmul]
    have h1 : (K.X i₁ ◁ (CochainComplex.mappingCone.inl q).v i₂ (i₂ - 1) (by omega)) ≫
        (K.X i₁ ◁ (CochainComplex.mappingCone.snd q).v (i₂ - 1) (i₂ - 1) (add_zero _)) = 0 := by
      rw [← MonoidalCategory.whiskerLeft_comp, CochainComplex.mappingCone.inl_v_snd_v,
        MonoidalPreadditive.whiskerLeft_zero]
    rw [reassoc_of% h1, zero_comp, add_zero, smul_smul, hε2, one_smul]
    rw [← Category.assoc (K.X i₁ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
    have hs : ∀ (k : ℤ) (hk : k = i₂) (hp : i₂ - 1 + 1 = k) (hq : i₁ + k = n + 1),
        (K.X i₁ ◁ ((CochainComplex.mappingCone.inl q).v i₂ (i₂ - 1) (by omega) ≫
          (CochainComplex.mappingCone.fst q).1.v (i₂ - 1) k hp)) ≫
          ιTensorObj K C₁ i₁ k (n + 1) hq ≫
          (CochainComplex.mappingCone.inl (𝟙 K ⊗ₘ q)).v (n + 1) n (by omega) =
        ιMapBifunctor K C₁ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ (n + 1) h ≫
          (CochainComplex.mappingCone.inl (𝟙 K ⊗ₘ q)).v (n + 1) n (by omega) := by
      rintro _ rfl _ _
      rw [CochainComplex.mappingCone.inl_v_fst_v, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact hs (i₂ - 1 + 1) (by omega) _ _
  · apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
    dsimp only [tensorConeHom, tensorConeInv]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      CochainComplex.mappingCone.inr_f_fst_v_assoc,
      CochainComplex.mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add, ι_mapBifunctorDesc_assoc, Category.comp_id]
    rw [ι_mapBifunctorDesc]
    simp only [Preadditive.comp_add, Preadditive.comp_zsmul]
    have h1 : (K.X i₁ ◁ (CochainComplex.mappingCone.inr q).f i₂) ≫
        (K.X i₁ ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) = 0 := by
      rw [← MonoidalCategory.whiskerLeft_comp, CochainComplex.mappingCone.inr_f_fst_v,
        MonoidalPreadditive.whiskerLeft_zero]
    have h2 : (K.X i₁ ◁ (CochainComplex.mappingCone.inr q).f i₂) ≫
        (K.X i₁ ◁ (CochainComplex.mappingCone.snd q).v i₂ i₂ (add_zero _)) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, CochainComplex.mappingCone.inr_f_snd_v,
        MonoidalCategory.whiskerLeft_id]
    rw [reassoc_of% h1, zero_comp, smul_zero, zero_add, reassoc_of% h2]

private lemma tensorCone_comm (K : Cpx R) {C₁ C₂ : Cpx R} (q : C₁ ⟶ C₂) (n n' : ℤ)
    (hnn' : n + 1 = n') :
    tensorConeHom K q n ≫ (CochainComplex.mappingCone (𝟙 K ⊗ₘ q)).d n n' =
      (K ⊗ CochainComplex.mappingCone q).d n n' ≫ tensorConeHom K q n' := by
  subst hnn'
  apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
  rw [CochainComplex.mappingCone.ext_to_iff (𝟙 K ⊗ₘ q) (n + 1) (n + 1 + 1) rfl]
  have hε : ((ComplexShape.up ℤ).ε (i₁ + 1) : ℤ) = -((ComplexShape.up ℤ).ε i₁ : ℤ) := by
    simp [ComplexShape.ε, Int.negOnePow_succ]
  have hε2 : ((ComplexShape.up ℤ).ε i₁ : ℤ) * ((ComplexShape.up ℤ).ε i₁ : ℤ) = 1 := by simp
  have h10 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (i₁ + 1, i₂) = n + 1 := by
    change i₁ + 1 + i₂ = n + 1; omega
  have h01 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (i₁, i₂ + 1) = n + 1 := by
    change i₁ + (i₂ + 1) = n + 1; omega
  have h11 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (i₁ + 1, i₂ + 1) = n + 1 + 1 := by
    change i₁ + 1 + (i₂ + 1) = n + 1 + 1; omega
  have h02 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (i₁, i₂ + 1 + 1) = n + 1 + 1 := by
    change i₁ + (i₂ + 1 + 1) = n + 1 + 1; omega
  dsimp only [tensorConeHom]
  constructor
  · rw [ι_mapBifunctorDesc_assoc]
    simp only [Preadditive.add_comp, Category.assoc,
      CochainComplex.mappingCone.d_fst_v (𝟙 K ⊗ₘ q) n (n + 1) (n + 1 + 1) rfl rfl,
      Preadditive.comp_neg, Preadditive.zsmul_comp,
      CochainComplex.mappingCone.inl_v_fst_v_assoc,
      CochainComplex.mappingCone.inr_f_fst_v_assoc, zero_comp, comp_zero, neg_zero, add_zero]
    change ((ComplexShape.up ℤ).ε i₁ : ℤ) •
        -((K.X i₁ ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) ≫
          ιMapBifunctor K C₁ (curriedTensor (Mod R)) (.up ℤ) i₁ (i₂ + 1) (n + 1) h01 ≫
          (HomologicalComplex.mapBifunctor K C₁ (curriedTensor (Mod R)) (.up ℤ)).d (n + 1) (n + 1 + 1)) =
      ιMapBifunctor K (CochainComplex.mappingCone q) (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
        (HomologicalComplex.mapBifunctor K (CochainComplex.mappingCone q) (curriedTensor (Mod R)) (.up ℤ)).d n (n + 1) ≫
        _ ≫ (CochainComplex.mappingCone.fst (𝟙 K ⊗ₘ q)).1.v (n + 1) (n + 1 + 1) rfl
    simp only [mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.add_comp,
      mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
    rw [mapBifunctor.d₁_eq (h' := h11) _ _ _ _ rfl,
      mapBifunctor.d₂_eq (h' := h02) _ _ _ _ _ rfl,
      mapBifunctor.d₁_eq (h' := h10) _ _ _ _ rfl,
      mapBifunctor.d₂_eq (h' := h01) _ _ _ _ _ rfl]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Units.smul_def,
      Category.assoc, ι_mapBifunctorDesc_assoc, Preadditive.add_comp,
      CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
      comp_zero, add_zero, curriedTensor_obj_map, curriedTensor_map_app]
    have hterm1 : (K.d i₁ (i₁ + 1) ▷ (CochainComplex.mappingCone q).X i₂) ≫
        (K.X (i₁ + 1) ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) =
        (K.X i₁ ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) ≫
        (K.d i₁ (i₁ + 1) ▷ C₁.X (i₂ + 1)) :=
      (MonoidalCategory.whisker_exchange _ _).symm
    have hneg : ∀ {A B : Mod R} (g : A ⟶ B), K.X i₁ ◁ (-g) = -(K.X i₁ ◁ g) :=
      fun _ => Functor.map_neg ((curriedTensor (Mod R)).obj (K.X i₁))
    rw [← Category.assoc (K.d i₁ (i₁ + 1) ▷ _), hterm1, Category.assoc,
      ← Category.assoc (K.X i₁ ◁ (CochainComplex.mappingCone q).d _ _),
      ← MonoidalCategory.whiskerLeft_comp,
      CochainComplex.mappingCone.d_fst_v q i₂ (i₂ + 1) (i₂ + 1 + 1) rfl rfl,
      hneg, Preadditive.neg_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hε1 : ∀ j, (TotalComplexShape.ε₁ (ComplexShape.up ℤ) (.up ℤ) (.up ℤ) (i₁, j) : ℤ) = 1 :=
      fun _ => rfl
    have hε2' : ∀ j, (TotalComplexShape.ε₂ (ComplexShape.up ℤ) (.up ℤ) (.up ℤ) (i₁, j) : ℤ) =
        ((ComplexShape.up ℤ).ε i₁ : ℤ) := fun _ => rfl
    dsimp only [ιTensorObj, MonoidalCategory.tensorObj, HomologicalComplex.tensorObj]
    simp only [hε1, hε2', hε, one_smul, neg_smul, smul_add, smul_neg, neg_add, smul_smul, hε2,
      one_mul, Category.comp_id]
  · rw [ι_mapBifunctorDesc_assoc]
    simp only [Preadditive.add_comp, Category.assoc,
      CochainComplex.mappingCone.d_snd_v (𝟙 K ⊗ₘ q) n (n + 1) rfl,
      Preadditive.comp_add, Preadditive.zsmul_comp,
      CochainComplex.mappingCone.inl_v_fst_v_assoc,
      CochainComplex.mappingCone.inr_f_fst_v_assoc,
      CochainComplex.mappingCone.inl_v_snd_v_assoc,
      CochainComplex.mappingCone.inr_f_snd_v_assoc, zero_comp, add_zero, zero_add]
    change ((ComplexShape.up ℤ).ε i₁ : ℤ) •
        ((K.X i₁ ◁ (CochainComplex.mappingCone.fst q).1.v i₂ (i₂ + 1) rfl) ≫
          ιMapBifunctor K C₁ (curriedTensor (Mod R)) (.up ℤ) i₁ (i₂ + 1) (n + 1) h01 ≫
          (HomologicalComplex.tensorHom (𝟙 K) q).f (n + 1)) +
      ((K.X i₁ ◁ (CochainComplex.mappingCone.snd q).v i₂ i₂ (add_zero _)) ≫
        ιMapBifunctor K C₂ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
        (HomologicalComplex.mapBifunctor K C₂ (curriedTensor (Mod R)) (.up ℤ)).d n (n + 1)) =
      ιMapBifunctor K (CochainComplex.mappingCone q) (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
        (HomologicalComplex.mapBifunctor K (CochainComplex.mappingCone q) (curriedTensor (Mod R)) (.up ℤ)).d n (n + 1) ≫
        _ ≫ (CochainComplex.mappingCone.snd (𝟙 K ⊗ₘ q)).v (n + 1) (n + 1) (add_zero _)
    simp only [mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.add_comp,
      mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      HomologicalComplex.ι_mapBifunctorMap]
    rw [mapBifunctor.d₁_eq (h' := h10) _ _ _ _ rfl,
      mapBifunctor.d₂_eq (h' := h01) _ _ _ _ _ rfl,
      mapBifunctor.d₁_eq (h' := h10) _ _ _ _ rfl,
      mapBifunctor.d₂_eq (h' := h01) _ _ _ _ _ rfl]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Units.smul_def,
      Category.assoc, ι_mapBifunctorDesc_assoc, Preadditive.add_comp,
      CochainComplex.mappingCone.inl_v_snd_v, CochainComplex.mappingCone.inr_f_snd_v,
      comp_zero, smul_zero, zero_add, curriedTensor_obj_map, curriedTensor_map_app, id_f,
      MonoidalCategory.id_whiskerRight]
    have hterm1 : (K.d i₁ (i₁ + 1) ▷ (CochainComplex.mappingCone q).X i₂) ≫
        (K.X (i₁ + 1) ◁ (CochainComplex.mappingCone.snd q).v i₂ i₂ (add_zero _)) =
        (K.X i₁ ◁ (CochainComplex.mappingCone.snd q).v i₂ i₂ (add_zero _)) ≫
        (K.d i₁ (i₁ + 1) ▷ C₂.X i₂) :=
      (MonoidalCategory.whisker_exchange _ _).symm
    rw [← Category.assoc (K.d i₁ (i₁ + 1) ▷ _), hterm1, Category.assoc,
      ← Category.assoc (K.X i₁ ◁ (CochainComplex.mappingCone q).d _ _),
      ← MonoidalCategory.whiskerLeft_comp,
      CochainComplex.mappingCone.d_snd_v q i₂ (i₂ + 1) rfl,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, smul_add,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hε1 : (TotalComplexShape.ε₁ (ComplexShape.up ℤ) (.up ℤ) (.up ℤ) (i₁, i₂) : ℤ) = 1 := rfl
    have hε2' : (TotalComplexShape.ε₂ (ComplexShape.up ℤ) (.up ℤ) (.up ℤ) (i₁, i₂) : ℤ) =
        ((ComplexShape.up ℤ).ε i₁ : ℤ) := rfl
    dsimp only [ιTensorObj, MonoidalCategory.tensorObj, HomologicalComplex.tensorObj]
    simp only [hε1, hε2', one_smul, Category.comp_id, Category.assoc]
    erw [Category.id_comp]
    abel

/-- Tensoring on the left commutes with mapping cones. -/
noncomputable def tensorMappingConeIso (K : Cpx R) {C₁ C₂ : Cpx R} (q : C₁ ⟶ C₂) :
    K ⊗ CochainComplex.mappingCone q ≅ CochainComplex.mappingCone (𝟙 K ⊗ₘ q) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := tensorConeHom K q n
        inv := tensorConeInv K q n
        hom_inv_id := tensorCone_hom_inv K q n
        inv_hom_id := tensorCone_inv_hom K q n })
    (fun n n' hnn' => tensorCone_comm K q n n' hnn')

lemma quasiIso_tensorLeft_of_isKFlat {K C₁ C₂ : Cpx R} (hK : IsKFlat R K)
    (q : C₁ ⟶ C₂) (hq : QuasiIso q) : QuasiIso (𝟙 K ⊗ₘ q) := by
  rw [quasiIso_iff_acyclic_mappingCone] at hq ⊢
  exact acyclic_of_iso (tensorMappingConeIso K q) (hK (CochainComplex.mappingCone q) hq)

lemma quasiIso_tensorRight_of_isKFlat {K C₁ C₂ : Cpx R} (hK : IsKFlat R K)
    (q : C₁ ⟶ C₂) (hq : QuasiIso q) : QuasiIso (q ⊗ₘ 𝟙 K) := by
  rw [quasiIso_of_iso_square (q ⊗ₘ 𝟙 K) (𝟙 K ⊗ₘ q) (tensorFlipIso C₁ K) (tensorFlipIso C₂ K)
    (tensorFlipIso_hom_naturality q (𝟙 K)).symm]
  exact quasiIso_tensorLeft_of_isKFlat hK q hq

/-! #### Degreewise-split short exact sequences and 5-lemma for QuasiIso -/

structure DegreewiseSplit (S : ShortComplex (Cpx R)) where
  r : ∀ n : ℤ, S.X₂.X n ⟶ S.X₁.X n
  s : ∀ n : ℤ, S.X₃.X n ⟶ S.X₂.X n
  f_r : ∀ n : ℤ, S.f.f n ≫ r n = 𝟙 _
  s_g : ∀ n : ℤ, s n ≫ S.g.f n = 𝟙 _
  id_eq : ∀ n : ℤ, r n ≫ S.f.f n + S.g.f n ≫ s n = 𝟙 _

lemma shortExact_of_degreewiseSplit {S : ShortComplex (Cpx R)} (σ : DegreewiseSplit S) :
    S.ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  have hspl : ShortComplex.Splitting ((HomologicalComplex.eval (Mod R) (.up ℤ) n).mapShortComplex.obj S) :=
    { r := σ.r n
      s := σ.s n
      f_r := σ.f_r n
      s_g := σ.s_g n
      id := σ.id_eq n }
  exact hspl.shortExact

noncomputable def tensorLeftShortComplex (K : Cpx R) (S : ShortComplex (Cpx R)) :
    ShortComplex (Cpx R) :=
  ShortComplex.mk (𝟙 K ⊗ₘ S.f) (𝟙 K ⊗ₘ S.g) (by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, S.zero]
    apply HomologicalComplex.hom_ext; intro n
    apply mapBifunctor.hom_ext; intro i₁ i₂ h
    change ιMapBifunctor K S.X₁ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
      (HomologicalComplex.tensorHom (𝟙 K) (0 : S.X₁ ⟶ S.X₃)).f n = _
    rw [HomologicalComplex.ι_mapBifunctorMap]
    simp [curriedTensor_obj_map, MonoidalPreadditive.whiskerLeft_zero])

private lemma degreewiseSplit_tensorLeft_f_r (K : Cpx R) {S : ShortComplex (Cpx R)}
    (σ : DegreewiseSplit S) (n : ℤ) :
    (𝟙 K ⊗ₘ S.f).f n ≫
      mapBifunctorDesc (fun i₁ i₂ h => (K.X i₁ ◁ σ.r i₂) ≫ ιTensorObj K S.X₁ i₁ i₂ n h) =
      𝟙 ((K ⊗ S.X₁).X n) := by
  apply mapBifunctor.hom_ext; intro i₁ i₂ h
  change ιMapBifunctor K S.X₁ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
    (HomologicalComplex.tensorHom (𝟙 K) S.f).f n ≫ _ = _
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  simp only [ι_mapBifunctorDesc, curriedTensor_map_app, curriedTensor_obj_map, id_f,
    MonoidalCategory.id_whiskerRight, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, σ.f_r, MonoidalCategory.whiskerLeft_id]
  exact (Category.comp_id _).symm

private lemma degreewiseSplit_tensorLeft_s_g (K : Cpx R) {S : ShortComplex (Cpx R)}
    (σ : DegreewiseSplit S) (n : ℤ) :
    mapBifunctorDesc (fun i₁ i₂ h => (K.X i₁ ◁ σ.s i₂) ≫ ιTensorObj K S.X₂ i₁ i₂ n h) ≫
      (𝟙 K ⊗ₘ S.g).f n = 𝟙 ((K ⊗ S.X₃).X n) := by
  apply mapBifunctor.hom_ext; intro i₁ i₂ h
  change ιMapBifunctor K S.X₃ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
    mapBifunctorDesc _ ≫ (HomologicalComplex.tensorHom (𝟙 K) S.g).f n = _
  rw [ι_mapBifunctorDesc_assoc, Category.assoc, HomologicalComplex.ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, id_f, MonoidalCategory.id_whiskerRight,
    ← Category.assoc, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp,
    σ.s_g, MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp]

private lemma degreewiseSplit_tensorLeft_id_eq (K : Cpx R) {S : ShortComplex (Cpx R)}
    (σ : DegreewiseSplit S) (n : ℤ) :
    mapBifunctorDesc (fun i₁ i₂ h => (K.X i₁ ◁ σ.r i₂) ≫ ιTensorObj K S.X₁ i₁ i₂ n h) ≫
        (𝟙 K ⊗ₘ S.f).f n +
      (𝟙 K ⊗ₘ S.g).f n ≫
        mapBifunctorDesc (fun i₁ i₂ h => (K.X i₁ ◁ σ.s i₂) ≫ ιTensorObj K S.X₂ i₁ i₂ n h) =
      𝟙 ((K ⊗ S.X₂).X n) := by
  apply mapBifunctor.hom_ext; intro i₁ i₂ h
  rw [Preadditive.comp_add]
  change ιMapBifunctor K S.X₂ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
      mapBifunctorDesc _ ≫ (HomologicalComplex.tensorHom (𝟙 K) S.f).f n +
    ιMapBifunctor K S.X₂ (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
      (HomologicalComplex.tensorHom (𝟙 K) S.g).f n ≫ mapBifunctorDesc _ = _
  rw [ι_mapBifunctorDesc_assoc, Category.assoc, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.ι_mapBifunctorMap_assoc]
  simp only [ι_mapBifunctorDesc, curriedTensor_map_app, curriedTensor_obj_map, id_f,
    MonoidalCategory.id_whiskerRight, ← Category.assoc, Category.comp_id,
    ← MonoidalCategory.whiskerLeft_comp]
  erw [Category.id_comp]
  rw [← Preadditive.add_comp, ← MonoidalPreadditive.whiskerLeft_add, σ.id_eq,
    MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp]

noncomputable def degreewiseSplit_tensorLeft (K : Cpx R) {S : ShortComplex (Cpx R)}
    (σ : DegreewiseSplit S) : DegreewiseSplit (tensorLeftShortComplex K S) where
  r n := mapBifunctorDesc (fun i₁ i₂ h => (K.X i₁ ◁ σ.r i₂) ≫ ιTensorObj K S.X₁ i₁ i₂ n h)
  s n := mapBifunctorDesc (fun i₁ i₂ h => (K.X i₁ ◁ σ.s i₂) ≫ ιTensorObj K S.X₂ i₁ i₂ n h)
  f_r := degreewiseSplit_tensorLeft_f_r K σ
  s_g := degreewiseSplit_tensorLeft_s_g K σ
  id_eq := degreewiseSplit_tensorLeft_id_eq K σ

lemma shortExact_tensorLeft (K : Cpx R) {S : ShortComplex (Cpx R)} (σ : DegreewiseSplit S) :
    (tensorLeftShortComplex K S).ShortExact :=
  shortExact_of_degreewiseSplit (degreewiseSplit_tensorLeft K σ)

/-! ### Section 2: Sequential colimits preserve tensor, acyclicity, quasi-isos, and K-flatness -/

abbrev SeqIdx := ULift.{u} ℕ

noncomputable def tensorColimitIso (K : Cpx R) (D : SeqIdx.{u} ⥤ Cpx R) :
    K ⊗ colimit D ≅ colimit (D ⋙ MonoidalCategory.tensorLeft K) := by
  let c : Cocone (D ⋙ MonoidalCategory.tensorLeft K) :=
    { pt := K ⊗ colimit D
      ι :=
        { app := fun j => K ◁ colimit.ι D j
          naturality := fun j₁ j₂ f => by
            dsimp
            rw [Category.comp_id, ← MonoidalCategory.whiskerLeft_comp, colimit.w] } }
  have hc : IsColimit c := by
    refine HomologicalComplex.isColimitOfEval _ _ (fun n => ?_)
    let cn := (HomologicalComplex.eval (Mod R) (.up ℤ) n).mapCocone c
    refine
      { desc := fun s => mapBifunctorDesc (fun i₁ i₂ (h : i₁ + i₂ = n) =>
          let hcol := isColimitOfPreserves
            (HomologicalComplex.eval (Mod R) (.up ℤ) i₂ ⋙ MonoidalCategory.tensorLeft (K.X i₁))
            (colimit.isColimit D)
          hcol.desc
            { pt := s.pt
              ι :=
                { app := fun j => ιTensorObj K (D.obj j) i₁ i₂ n h ≫ s.ι.app j
                  naturality := fun j₁ j₂ f => by
                    dsimp [HomologicalComplex.eval]
                    rw [Category.comp_id, ← Category.assoc]
                    have hm := HomologicalComplex.ι_mapBifunctorMap (𝟙 K) (D.map f)
                      (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h
                    simp only [curriedTensor_map_app, curriedTensor_obj_map, id_f,
                      MonoidalCategory.id_whiskerRight] at hm
                    erw [Category.id_comp] at hm
                    rw [← hm, Category.assoc]
                    exact congrArg _ (s.w f) } })
        fac := fun s j => by
          apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
          dsimp [cn, c]
          change ιMapBifunctor K (D.obj j) (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h ≫
            (HomologicalComplex.tensorHom (𝟙 K) (colimit.ι D j)).f n ≫ mapBifunctorDesc _ = _
          rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
          simp only [curriedTensor_map_app, curriedTensor_obj_map, id_f,
            MonoidalCategory.id_whiskerRight]
          erw [Category.id_comp, ι_mapBifunctorDesc]
          exact (isColimitOfPreserves
            (HomologicalComplex.eval (Mod R) (.up ℤ) i₂ ⋙ MonoidalCategory.tensorLeft (K.X i₁))
            (colimit.isColimit D)).fac _ j
        uniq := fun s m hm => by
          apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
          erw [ι_mapBifunctorDesc]
          dsimp only
          let s' : Cocone (D ⋙ HomologicalComplex.eval (Mod R) (.up ℤ) i₂ ⋙
              MonoidalCategory.tensorLeft (K.X i₁)) :=
            { pt := s.pt
              ι :=
                { app := fun j => ιTensorObj K (D.obj j) i₁ i₂ n h ≫ s.ι.app j
                  naturality := fun j₁ j₂ f => by
                    dsimp [HomologicalComplex.eval]
                    rw [Category.comp_id, ← Category.assoc]
                    have hm := HomologicalComplex.ι_mapBifunctorMap (𝟙 K) (D.map f)
                      (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h
                    simp only [curriedTensor_map_app, curriedTensor_obj_map, id_f,
                      MonoidalCategory.id_whiskerRight] at hm
                    erw [Category.id_comp] at hm
                    rw [← hm, Category.assoc]
                    exact congrArg _ (s.w f) } }
          let m' : (K ⊗ colimit D).X n ⟶ s.pt := m
          exact (isColimitOfPreserves
            (HomologicalComplex.eval (Mod R) (.up ℤ) i₂ ⋙ MonoidalCategory.tensorLeft (K.X i₁))
            (colimit.isColimit D)).uniq s' (ιTensorObj K (colimit D) i₁ i₂ n h ≫ m') (fun j => by
              dsimp [s', HomologicalComplex.eval]
              have hmj := congrArg (fun g => ιTensorObj K (D.obj j) i₁ i₂ n h ≫ g) (hm j)
              dsimp [cn, c] at hmj
              rw [← hmj, ← Category.assoc]
              have hmap := HomologicalComplex.ι_mapBifunctorMap (𝟙 K) (colimit.ι D j)
                (curriedTensor (Mod R)) (.up ℤ) i₁ i₂ n h
              simp only [curriedTensor_map_app, curriedTensor_obj_map, id_f,
                MonoidalCategory.id_whiskerRight] at hmap
              erw [Category.id_comp] at hmap
              exact congrArg (· ≫ m') hmap.symm) }
  exact hc.coconePointUniqueUpToIso (colimit.isColimit _)

private def seqShortComplex (D : SeqIdx.{u} ⥤ Cpx R) (n : ℤ) :
    ShortComplex (SeqIdx.{u} ⥤ Mod R) :=
  ShortComplex.mk
    ({ app := fun j => (D.obj j).d (n - 1) n
       naturality := fun _ _ f => (D.map f).comm (n - 1) n } :
      (D ⋙ HomologicalComplex.eval (Mod R) (.up ℤ) (n - 1)) ⟶
      (D ⋙ HomologicalComplex.eval (Mod R) (.up ℤ) n))
    ({ app := fun j => (D.obj j).d n (n + 1)
       naturality := fun _ _ f => (D.map f).comm n (n + 1) } :
      (D ⋙ HomologicalComplex.eval (Mod R) (.up ℤ) n) ⟶
      (D ⋙ HomologicalComplex.eval (Mod R) (.up ℤ) (n + 1)))
    (by apply NatTrans.ext; funext j; exact (D.obj j).d_comp_d (n - 1) n (n + 1))

private noncomputable def colimSeqShortComplexIso (D : SeqIdx.{u} ⥤ Cpx R) (n : ℤ) :
    (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).mapShortComplex.obj (seqShortComplex D n) ≅
      (colimit D).sc' (n - 1) n (n + 1) :=
  ShortComplex.isoMk
    (preservesColimitIso (HomologicalComplex.eval (Mod R) (.up ℤ) (n - 1)) D).symm
    (preservesColimitIso (HomologicalComplex.eval (Mod R) (.up ℤ) n) D).symm
    (preservesColimitIso (HomologicalComplex.eval (Mod R) (.up ℤ) (n + 1)) D).symm
    (by
      apply colimit.hom_ext; intro j
      dsimp [seqShortComplex]
      erw [ι_colimMap_assoc, ι_preservesColimitIso_inv]
      erw [ι_preservesColimitIso_inv_assoc]
      exact (colimit.ι D j).comm (n - 1) n)
    (by
      apply colimit.hom_ext; intro j
      dsimp [seqShortComplex]
      erw [ι_colimMap_assoc, ι_preservesColimitIso_inv]
      erw [ι_preservesColimitIso_inv_assoc]
      exact (colimit.ι D j).comm n (n + 1))

lemma acyclic_colimit (D : SeqIdx.{u} ⥤ Cpx R) (hD : ∀ j, (D.obj j).Acyclic) :
    (colimit D).Acyclic := by
  intro n
  have : PreservesFiniteLimits (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have : (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).PreservesHomology := inferInstance
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have hnext : (ComplexShape.up ℤ).next n = n + 1 := by simp
  have hS : (seqShortComplex D n).Exact := by
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext; funext j
    have hj : (((evaluation SeqIdx.{u} (Mod R)).obj j).mapShortComplex.obj (seqShortComplex D n)).Exact := by
      have hDj := hD j n
      rw [(D.obj j).exactAt_iff' (n - 1) n (n + 1) hprev hnext] at hDj
      exact hDj
    have hz : IsZero ((((evaluation SeqIdx.{u} (Mod R)).obj j).mapShortComplex.obj (seqShortComplex D n)).homology) :=
      (ShortComplex.exact_iff_isZero_homology _).mp hj
    have e := (ShortComplex.homologyFunctorIso ((evaluation SeqIdx.{u} (Mod R)).obj j)).app
      (seqShortComplex D n)
    exact (IsZero.of_iso hz e.symm).eq_of_src _ _
  have hcolS : ((colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).mapShortComplex.obj (seqShortComplex D n)).Exact :=
    hS.map (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R)
  rw [(colimit D).exactAt_iff' (n - 1) n (n + 1) hprev hnext]
  exact ShortComplex.exact_of_iso (colimSeqShortComplexIso D n) hcolS

lemma quasiIso_colimMap {D₁ D₂ : SeqIdx.{u} ⥤ Cpx R} (α : D₁ ⟶ D₂)
    (hα : ∀ j, QuasiIso (α.app j)) : QuasiIso (colimMap α) := by
  rw [quasiIso_iff]
  intro n
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have hnext : (ComplexShape.up ℤ).next n = n + 1 := by simp
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) hprev hnext, ShortComplex.quasiIso_iff]
  have : PreservesFiniteLimits (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have : (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).PreservesHomology := inferInstance
  let φ : seqShortComplex D₁ n ⟶ seqShortComplex D₂ n :=
    { τ₁ := { app := fun j => (α.app j).f (n - 1)
              naturality := fun _ _ f => congrArg (fun g => g.f (n - 1)) (α.naturality f) }
      τ₂ := { app := fun j => (α.app j).f n
              naturality := fun _ _ f => congrArg (fun g => g.f n) (α.naturality f) }
      τ₃ := { app := fun j => (α.app j).f (n + 1)
              naturality := fun _ _ f => congrArg (fun g => g.f (n + 1)) (α.naturality f) }
      comm₁₂ := by apply NatTrans.ext; funext j; exact (α.app j).comm (n - 1) n
      comm₂₃ := by apply NatTrans.ext; funext j; exact (α.app j).comm n (n + 1) }
  have : IsIso (ShortComplex.homologyMap φ) := by
    have : ∀ j, IsIso ((ShortComplex.homologyMap φ).app j) := fun j => by
      have hj := hα j
      have hiso : IsIso (ShortComplex.homologyMap
          (((evaluation SeqIdx.{u} (Mod R)).obj j).mapShortComplex.map φ)) := by
        have hqj := (quasiIsoAt_iff' (α.app j) (n - 1) n (n + 1) hprev hnext).mp inferInstance
        exact (ShortComplex.quasiIso_iff _).mp hqj
      exact (NatIso.isIso_map_iff
        (ShortComplex.homologyFunctorIso ((evaluation SeqIdx.{u} (Mod R)).obj j)) φ).mp hiso
    exact NatIso.isIso_of_isIso_app (ShortComplex.homologyMap φ)
  have : IsIso (ShortComplex.homologyMap
      ((colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).mapShortComplex.map φ)) :=
    (NatIso.isIso_map_iff
      (ShortComplex.homologyFunctorIso (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R)) φ).mpr
      (Functor.map_isIso (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R) (ShortComplex.homologyMap φ))
  have hcomm : (colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).mapShortComplex.map φ ≫
      (colimSeqShortComplexIso D₂ n).hom =
      (colimSeqShortComplexIso D₁ n).hom ≫
      (HomologicalComplex.shortComplexFunctor' (Mod R) (.up ℤ) (n - 1) n (n + 1)).map (colimMap α) := by
    apply ShortComplex.hom_ext
    · apply colimit.hom_ext; intro j
      dsimp [colimSeqShortComplexIso, φ]
      erw [ι_colimMap_assoc, ι_preservesColimitIso_inv]
      erw [ι_preservesColimitIso_inv_assoc]
      exact congrArg (fun g => g.f (n - 1)) (ι_colimMap α j).symm
    · apply colimit.hom_ext; intro j
      dsimp [colimSeqShortComplexIso, φ]
      erw [ι_colimMap_assoc, ι_preservesColimitIso_inv]
      erw [ι_preservesColimitIso_inv_assoc]
      exact congrArg (fun g => g.f n) (ι_colimMap α j).symm
    · apply colimit.hom_ext; intro j
      dsimp [colimSeqShortComplexIso, φ]
      erw [ι_colimMap_assoc, ι_preservesColimitIso_inv]
      erw [ι_preservesColimitIso_inv_assoc]
      exact congrArg (fun g => g.f (n + 1)) (ι_colimMap α j).symm
  have hH : ShortComplex.homologyMap ((colim : (SeqIdx.{u} ⥤ Mod R) ⥤ Mod R).mapShortComplex.map φ) ≫
      ShortComplex.homologyMap (colimSeqShortComplexIso D₂ n).hom =
      ShortComplex.homologyMap (colimSeqShortComplexIso D₁ n).hom ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (Mod R) (.up ℤ) (n - 1) n (n + 1)).map (colimMap α)) := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hcomm]
  have : IsIso (ShortComplex.homologyMap (colimSeqShortComplexIso D₁ n).hom ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (Mod R) (.up ℤ) (n - 1) n (n + 1)).map (colimMap α))) := by
    rw [← hH]; infer_instance
  exact IsIso.of_isIso_comp_left (ShortComplex.homologyMap (colimSeqShortComplexIso D₁ n).hom) _

lemma isKFlat_colimit (D : SeqIdx.{u} ⥤ Cpx R) (hD : ∀ j, IsKFlat R (D.obj j)) :
    IsKFlat R (colimit D) := by
  intro C _ hC
  have e : colimit D ⊗ C ≅ colimit (D ⋙ MonoidalCategory.tensorLeft C) :=
    tensorFlipIso (colimit D) C ≪≫ tensorColimitIso C D
  refine acyclic_of_iso e.symm (acyclic_colimit _ (fun j => ?_))
  exact acyclic_of_iso (tensorFlipIso (D.obj j) C) (hD j C hC)


/-! ### Section 3: Single free modules, bounded induction, and subcomplex colimits -/

lemma acyclic_shift {K : Cpx R} (hK : K.Acyclic) (d : ℤ) : (K⟦d⟧).Acyclic := by
  intro n
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have hnext : (ComplexShape.up ℤ).next n = n + 1 := by simp
  have hprev' : (ComplexShape.up ℤ).prev (n + d) = n - 1 + d := by simp; omega
  have hnext' : (ComplexShape.up ℤ).next (n + d) = n + 1 + d := by simp; omega
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) hprev hnext,
    ShortComplex.moduleCat_exact_iff]
  have hK' := (K.exactAt_iff' (n - 1 + d) (n + d) (n + 1 + d) hprev' hnext').mp (hK (n + d))
  rw [ShortComplex.moduleCat_exact_iff] at hK'
  intro x hx
  have hε2 : (d.negOnePow : ℤ) * (d.negOnePow : ℤ) = 1 := by simp
  have hx' : (K.d (n + d) (n + 1 + d)).hom x = 0 := by
    have h1 : (d.negOnePow : ℤ) • (K.d (n + d) (n + 1 + d)).hom x = 0 := hx
    calc (K.d (n + d) (n + 1 + d)).hom x
        = ((d.negOnePow : ℤ) * (d.negOnePow : ℤ)) • (K.d (n + d) (n + 1 + d)).hom x := by
          rw [hε2, one_smul]
      _ = (d.negOnePow : ℤ) • ((d.negOnePow : ℤ) • (K.d (n + d) (n + 1 + d)).hom x) := by
          rw [mul_smul]
      _ = 0 := by rw [h1, smul_zero]
  obtain ⟨y, hy⟩ := hK' x hx'
  let y' : K.X (n - 1 + d) := y
  refine ⟨(d.negOnePow : ℤ) • y', ?_⟩
  change (d.negOnePow : ℤ) • (K.d (n - 1 + d) (n + d)).hom ((d.negOnePow : ℤ) • y') = x
  rw [map_zsmul, ← mul_smul, hε2, one_smul]
  exact hy

private noncomputable def singleZeroTensorIso (M : Mod R) (C : Cpx R) :
    (CochainComplex.singleFunctor (Mod R) 0).obj M ⊗ C ≅
      ((MonoidalCategory.tensorLeft M).mapHomologicalComplex (.up ℤ)).obj C :=
  let S0 := (CochainComplex.singleFunctor (Mod R) 0).obj M
  let e0 : S0.X 0 ≅ M := singleObjXIsoOfEq (.up ℤ) 0 M 0 rfl
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := mapBifunctorDesc (fun i₁ i₂ (h : i₁ + i₂ = n) =>
          if hi : i₁ = 0 then
            ((singleObjXIsoOfEq (.up ℤ) 0 M i₁ hi).hom ▷ C.X i₂) ≫
              (M ◁ (C.XIsoOfEq (by omega : i₂ = n)).hom)
          else 0)
        inv := (e0.inv ▷ C.X n) ≫ ιTensorObj S0 C 0 n n (zero_add n)
        hom_inv_id := by
          apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
          rw [ι_mapBifunctorDesc_assoc]
          by_cases hi : i₁ = 0
          · subst hi
            have hn : i₂ = n := by omega
            subst hn
            rw [dif_pos rfl]
            simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
              MonoidalCategory.whiskerLeft_id]
            erw [Category.comp_id, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
              e0.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
          · rw [dif_neg hi, zero_comp]
            exact (((curriedTensor (Mod R)).flip.obj (C.X i₂)).map_isZero
              (isZero_single_obj_X (.up ℤ) 0 M i₁ hi)).eq_of_src _ _
        inv_hom_id := by
          change ((e0.inv ▷ C.X n) ≫ ιTensorObj S0 C 0 n n (zero_add n)) ≫ mapBifunctorDesc _ = _
          rw [Category.assoc, ι_mapBifunctorDesc, dif_pos rfl]
          simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
            MonoidalCategory.whiskerLeft_id]
          erw [Category.comp_id, ← MonoidalCategory.comp_whiskerRight,
            e0.inv_hom_id, MonoidalCategory.id_whiskerRight]; rfl })
    (fun n n' (hnn' : n + 1 = n') => by
      subst hnn'
      apply mapBifunctor.hom_ext; intro i₁ i₂ (h : i₁ + i₂ = n)
      by_cases hi : i₁ = 0
      · subst hi
        have hn : i₂ = n := by omega
        subst hn
        rw [ι_mapBifunctorDesc_assoc, dif_pos rfl]
        change (e0.hom ▷ C.X i₂) ≫ (M ◁ (C.XIsoOfEq rfl).hom) ≫ (M ◁ C.d i₂ (i₂ + 1)) =
          ιMapBifunctor S0 C (curriedTensor (Mod R)) (.up ℤ) 0 i₂ i₂ (zero_add i₂) ≫
            (HomologicalComplex.mapBifunctor S0 C (curriedTensor (Mod R)) (.up ℤ)).d i₂ (i₂ + 1) ≫ _
        dsimp only
        erw [mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
          mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc]
        have h10 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (0 + 1, i₂) = i₂ + 1 := by
          change 0 + 1 + i₂ = i₂ + 1; omega
        have h01 : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (0, i₂ + 1) = i₂ + 1 := by
          change 0 + (i₂ + 1) = i₂ + 1; omega
        rw [mapBifunctor.d₁_eq (h' := h10) _ _ _ _ rfl,
          mapBifunctor.d₂_eq (h' := h01) _ _ _ _ _ rfl]
        erw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Units.smul_def, Units.smul_def,
          Category.assoc, Category.assoc, ι_mapBifunctorDesc, ι_mapBifunctorDesc]
        rw [dif_neg (show (0 + 1 : ℤ) ≠ 0 by omega), dif_pos rfl]
        erw [comp_zero, smul_zero, zero_add]
        have hε2 : (TotalComplexShape.ε₂ (ComplexShape.up ℤ) (.up ℤ) (.up ℤ) (0, i₂) : ℤ) = 1 := rfl
        rw [hε2, one_smul]
        simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, curriedTensor_obj_map]
        erw [Category.comp_id]
        exact (MonoidalCategory.whisker_exchange e0.hom (C.d i₂ (i₂ + 1))).symm
      · exact (((curriedTensor (Mod R)).flip.obj (C.X i₂)).map_isZero
          (isZero_single_obj_X (.up ℤ) 0 M i₁ hi)).eq_of_src _ _)

private lemma exact_finsupp_tensor (S : Type u) {M₁ M₂ M₃ : Mod R}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact) :
    ((MonoidalCategory.tensorLeft (ModuleCat.of R (S →₀ R))).mapShortComplex.obj
      (ShortComplex.mk f g hfg)).Exact := by
  classical
  rw [ShortComplex.moduleCat_exact_iff] at hex ⊢
  intro x hx
  let e (N : Mod R) : TensorProduct R (S →₀ R) N ≃ₗ[R] (S →₀ N) :=
    (TensorProduct.finsuppLeft R R R N S).trans (Finsupp.mapRange.linearEquiv (TensorProduct.lid R N))
  have hmap : ∀ {A B : Mod R} (φ : A ⟶ B) (u : TensorProduct R (S →₀ R) A) (s : S),
      e B ((ModuleCat.of R (S →₀ R) ◁ φ).hom u) s = φ.hom (e A u s) := by
    intro A B φ u s
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      dsimp [e]
      simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply]
      change (TensorProduct.lid R B)
          ((TensorProduct.finsuppLeft R R R B S) (a ⊗ₜ[R] φ.hom b) s) =
        φ.hom ((TensorProduct.lid R A)
          ((TensorProduct.finsuppLeft R R R A S) (a ⊗ₜ[R] b) s))
      rw [TensorProduct.finsuppLeft_apply_tmul, TensorProduct.finsuppLeft_apply_tmul]
      simp only [Finsupp.sum_apply, Finsupp.single_apply, Finsupp.sum_ite_eq']
      by_cases ha : a s = 0 <;> simp [ha]
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
  have hgx : ∀ s : S, g.hom (e M₂ x s) = 0 := by
    intro s
    have h1 : (ModuleCat.of R (S →₀ R) ◁ g).hom x = 0 := hx
    rw [← hmap g x s, h1, map_zero, Finsupp.zero_apply]
  have hpre : ∀ s : S, ∃ a : M₁, f.hom a = e M₂ x s := fun s => hex (e M₂ x s) (hgx s)
  choose pre hpre using hpre
  let y_fin : S →₀ M₁ :=
    Finsupp.onFinset (e M₂ x).support (fun s => if s ∈ (e M₂ x).support then pre s else 0) (by
      intro s hs; by_contra hns; simp [hns] at hs)
  refine ⟨(e M₁).symm y_fin, ?_⟩
  apply (e M₂).injective
  ext s
  change e M₂ ((ModuleCat.of R (S →₀ R) ◁ f).hom ((e M₁).symm y_fin)) s = e M₂ x s
  rw [hmap f ((e M₁).symm y_fin) s, LinearEquiv.apply_symm_apply]
  dsimp [y_fin]
  by_cases hs : s ∈ (e M₂ x).support
  · simp [hs, hpre s]
  · simp only [hs, ↓reduceIte, map_zero]
    exact (Finsupp.notMem_support_iff.mp hs).symm

private noncomputable def singleShiftIso (M : Mod R) (d : ℤ) :
    (CochainComplex.singleFunctor (Mod R) d).obj M ≅
      ((CochainComplex.singleFunctor (Mod R) 0).obj M)⟦-d⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k =>
      if hk : k = d then
        singleObjXIsoOfEq (.up ℤ) d M k hk ≪≫
          (singleObjXIsoOfEq (.up ℤ) 0 M (k + (-d)) (by omega)).symm
      else
        { hom := 0
          inv := 0
          hom_inv_id := (isZero_single_obj_X (.up ℤ) d M k hk).eq_of_src _ _
          inv_hom_id := (isZero_single_obj_X (.up ℤ) 0 M (k + (-d)) (by omega)).eq_of_src _ _ })
    (fun i j hij => by
      by_cases hi : i = d
      · have hj : j ≠ d := by change i + 1 = j at hij; omega
        exact (isZero_single_obj_X (.up ℤ) 0 M (j + (-d)) (by omega)).eq_of_tgt _ _
      · exact (isZero_single_obj_X (.up ℤ) d M i hi).eq_of_src _ _)

lemma isKFlat_single_free (S : Type u) (d : ℤ) :
    IsKFlat R ((CochainComplex.singleFunctor (Mod R) d).obj (ModuleCat.of R (S →₀ R))) := by
  have h0 : IsKFlat R ((CochainComplex.singleFunctor (Mod R) 0).obj (ModuleCat.of R (S →₀ R))) := by
    intro C _ hC
    refine acyclic_of_iso (singleZeroTensorIso (ModuleCat.of R (S →₀ R)) C).symm (fun n => ?_)
    have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
    have hnext : (ComplexShape.up ℤ).next n = n + 1 := by simp
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) hprev hnext]
    have hCn := (C.exactAt_iff' (n - 1) n (n + 1) hprev hnext).mp (hC n)
    exact exact_finsupp_tensor S (C.d (n - 1) n) (C.d n (n + 1)) (C.d_comp_d (n - 1) n (n + 1)) hCn
  refine isKFlat_of_iso (singleShiftIso (ModuleCat.of R (S →₀ R)) d).symm (fun C _ hC => ?_)
  have e := CochainComplex.mapBifunctorShift₁Iso
    ((CochainComplex.singleFunctor (Mod R) 0).obj (ModuleCat.of R (S →₀ R))) C
    (curriedTensor (Mod R)) (-d)
  exact acyclic_of_iso e.symm (acyclic_shift (h0 C hC) (-d))

/-! #### Bounded complexes and subcomplexes -/

def SupportedIn (C : Cpx R) (a b : ℤ) : Prop := ∀ k : ℤ, k < a ∨ b < k → IsZero (C.X k)
def BoundedAbove (C : Cpx R) (b : ℤ) : Prop := ∀ k : ℤ, b < k → IsZero (C.X k)
def DegreewiseFree (C : Cpx R) : Prop :=
  ∀ k : ℤ, ∃ S : Type u, Nonempty (C.X k ≅ ModuleCat.of R (S →₀ R))

private lemma isZero_punit : IsZero (ModuleCat.of R PUnit.{u + 1}) := by
  rw [IsZero.iff_id_eq_zero]; ext ⟨⟩

private lemma isZero_tensor_left {K B : Cpx R} (hzB : ∀ k, IsZero (B.X k)) : IsZero (K ⊗ B) := by
  rw [IsZero.iff_id_eq_zero]; apply HomologicalComplex.hom_ext; intro n
  apply mapBifunctor.hom_ext; intro i₁ i₂ h
  exact (((curriedTensor (Mod R)).obj (K.X i₁)).map_isZero (hzB i₂)).eq_of_src _ _

private lemma isZero_tensor_right {B C : Cpx R} (hzB : ∀ k, IsZero (B.X k)) : IsZero (B ⊗ C) :=
  IsZero.of_iso (isZero_tensor_left hzB) (tensorFlipIso B C)

/-- Stupid truncation keeping degrees `< b`. -/
def truncLT (C : Cpx R) (b : ℤ) : Cpx R where
  X k := if k < b then C.X k else ModuleCat.of R PUnit
  d i j :=
    if hi : i < b then
      if hj : j < b then eqToHom (if_pos hi) ≫ C.d i j ≫ eqToHom (if_pos hj).symm else 0
    else 0
  shape i j hij := by
    by_cases hi : i < b
    · by_cases hj : j < b
      · simp [hi, hj, C.shape i j hij]
      · simp [hi, hj]
    · simp [hi]
  d_comp_d' i j k _ _ := by
    by_cases hi : i < b <;> by_cases hj : j < b <;> by_cases hk : k < b
    · simp [hi, hj, hk, Category.assoc]
    all_goals simp [hi, hj, hk]

private noncomputable def truncLTInc (C : Cpx R) (b : ℤ) (hb : BoundedAbove C b) :
    (CochainComplex.singleFunctor (Mod R) b).obj (C.X b) ⟶ C where
  f k := if hk : k = b then (singleObjXIsoOfEq (.up ℤ) b (C.X b) k hk).hom ≫ eqToHom (by rw [hk]) else 0
  comm' i j (hij : i + 1 = j) := by
    by_cases hi : i = b
    · exact (hb j (by omega)).eq_of_tgt _ _
    · exact (isZero_single_obj_X (.up ℤ) b (C.X b) i hi).eq_of_src _ _

private def truncLTProj (C : Cpx R) (b : ℤ) : C ⟶ truncLT C b where
  f k := if hk : k < b then eqToHom (if_pos hk).symm else 0
  comm' i j (hij : i + 1 = j) := by
    by_cases hi : i < b
    · by_cases hj : j < b
      · rw [dif_pos hi, dif_pos hj]
        dsimp only [truncLT]
        rw [dif_pos hi, dif_pos hj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · rw [dif_pos hi, dif_neg hj, comp_zero]
        dsimp only [truncLT]
        rw [dif_pos hi, dif_neg hj, comp_zero]; rfl
    · have hj : ¬ j < b := by omega
      rw [dif_neg hi, dif_neg hj, zero_comp, comp_zero]

/-- Degreewise-split SES `0 → C^b[-b] → C → truncLT C b → 0` when `BoundedAbove C b`. -/
noncomputable def truncLTShortComplex (C : Cpx R) (b : ℤ) (hb : BoundedAbove C b) :
    ShortComplex (Cpx R) :=
  ShortComplex.mk (truncLTInc C b hb) (truncLTProj C b) (by
    apply HomologicalComplex.hom_ext; intro k
    dsimp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, truncLTInc, truncLTProj]
    by_cases hk : k = b
    · subst hk; simp only [dif_neg (lt_irrefl k), comp_zero]
    · simp only [dif_neg hk, zero_comp])

noncomputable def truncLTShortComplex_split (C : Cpx R) (b : ℤ) (hb : BoundedAbove C b) :
    DegreewiseSplit (truncLTShortComplex C b hb) where
  r k :=
    if hk : k = b then eqToHom (by change C.X k = C.X b; rw [hk]) ≫
      (singleObjXIsoOfEq (.up ℤ) b (C.X b) k hk).inv
    else 0
  s k :=
    if hk : k < b then eqToHom (show (truncLT C b).X k = C.X k from if_pos hk) else 0
  f_r k := by
    by_cases hk : k = b
    · subst hk
      dsimp only [truncLTShortComplex, truncLTInc]
      erw [dif_pos rfl, dif_pos rfl, eqToHom_refl, Category.comp_id, Category.id_comp,
        Iso.hom_inv_id]
    · exact (isZero_single_obj_X (.up ℤ) b (C.X b) k hk).eq_of_src _ _
  s_g k := by
    by_cases hk : k < b
    · dsimp only [truncLTShortComplex, truncLTProj]
      erw [dif_pos hk, dif_pos hk, eqToHom_trans, eqToHom_refl]
    · have hz : IsZero ((truncLT C b).X k) := by
        dsimp [truncLT]; rw [if_neg hk]; exact isZero_punit
      exact hz.eq_of_src _ _
  id_eq k := by
    by_cases hk1 : k = b
    · subst hk1
      dsimp only [truncLTShortComplex, truncLTInc, truncLTProj]
      erw [dif_pos rfl, dif_pos rfl, dif_neg (lt_irrefl k), dif_neg (lt_irrefl k),
        comp_zero, add_zero, eqToHom_refl, Category.id_comp, Category.comp_id,
        Iso.inv_hom_id]
    · by_cases hk2 : k < b
      · dsimp only [truncLTShortComplex, truncLTInc, truncLTProj]
        erw [dif_neg hk1, dif_neg hk1, dif_pos hk2, dif_pos hk2,
          zero_comp, zero_add, eqToHom_trans, eqToHom_refl]
      · exact (hb k (by omega)).eq_of_src _ _

private lemma isKFlat_of_all_zero {B : Cpx R} (hzB : ∀ k, IsZero (B.X k)) : IsKFlat R B := by
  intro C _ _ n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.homologyFunctor (Mod R) (.up ℤ) n).map_isZero (isZero_tensor_right hzB)

lemma isKFlat_of_bounded_free (B : Cpx R) (hfree : DegreewiseFree B)
    {a b : ℤ} (hsupp : SupportedIn B a b) : IsKFlat R B := by
  suffices h : ∀ (n : ℕ) (B : Cpx R), DegreewiseFree B → ∀ (a b : ℤ),
      b - a ≤ n → SupportedIn B a b → IsKFlat R B by
    by_cases hab : a ≤ b
    · exact h (b - a).toNat B hfree a b (by omega) hsupp
    · exact isKFlat_of_all_zero (fun k => hsupp k (by omega))
  intro n
  induction n with
  | zero =>
    intro B hfree a b hlen hsupp
    by_cases hab : a ≤ b
    · have hba : b = a := by omega
      subst b
      obtain ⟨S, ⟨eS⟩⟩ := hfree a
      have eB : (CochainComplex.singleFunctor (Mod R) a).obj (ModuleCat.of R (S →₀ R)) ≅ B :=
        HomologicalComplex.Hom.isoOfComponents
          (fun k =>
            if hk : k = a then
              singleObjXIsoOfEq (.up ℤ) a _ k hk ≪≫ eS.symm ≪≫ eqToIso (by rw [hk])
            else
              { hom := 0
                inv := 0
                hom_inv_id := (isZero_single_obj_X (.up ℤ) a _ k hk).eq_of_src _ _
                inv_hom_id := (hsupp k (lt_or_gt_of_ne hk)).eq_of_src _ _ })
          (fun i j hij => by
            by_cases hi : i = a
            · have hj : j ≠ a := by change i + 1 = j at hij; omega
              exact (hsupp j (lt_or_gt_of_ne hj)).eq_of_tgt _ _
            · exact (isZero_single_obj_X (.up ℤ) a _ i hi).eq_of_src _ _)
      exact isKFlat_of_iso eB (isKFlat_single_free S a)
    · exact isKFlat_of_all_zero (fun k => hsupp k (by omega))
  | succ n ih =>
    intro B hfree a b hlen hsupp
    have hb : BoundedAbove B b := fun k hk => hsupp k (Or.inr hk)
    let S := truncLTShortComplex B b hb
    let σ := truncLTShortComplex_split B b hb
    have hX1 : IsKFlat R S.X₁ := by
      obtain ⟨T, ⟨eT⟩⟩ := hfree b
      exact isKFlat_of_iso ((CochainComplex.singleFunctor (Mod R) b).mapIso eT.symm)
        (isKFlat_single_free T b)
    have hX3 : IsKFlat R S.X₃ := by
      refine ih (truncLT B b) ?_ a (b - 1) (by omega) ?_
      · intro k
        by_cases hk : k < b
        · obtain ⟨T, ⟨eT⟩⟩ := hfree k
          exact ⟨T, ⟨eqToIso (by dsimp [truncLT]; rw [if_pos hk]) ≪≫ eT⟩⟩
        · exact ⟨PEmpty, ⟨{
            hom := 0
            inv := 0
            hom_inv_id := by
              have hz : IsZero ((truncLT B b).X k) := by
                dsimp [truncLT]; rw [if_neg hk]; exact isZero_punit
              exact hz.eq_of_src _ _
            inv_hom_id := by
              ext x; exact x.elim }⟩⟩
      · intro k hk
        dsimp [truncLT]
        by_cases hkb : k < b
        · rw [if_pos hkb]; exact hsupp k (Or.inl (by omega))
        · rw [if_neg hkb]; exact isZero_punit
    intro C _ hC
    have hSC : (tensorLeftShortComplex C S).ShortExact := shortExact_tensorLeft C σ
    have h1 : (C ⊗ S.X₁).Acyclic := acyclic_of_iso (tensorFlipIso S.X₁ C) (hX1 C hC)
    have h3 : (C ⊗ S.X₃).Acyclic := acyclic_of_iso (tensorFlipIso S.X₃ C) (hX3 C hC)
    exact acyclic_of_iso (tensorFlipIso C B) (hSC.acyclic_X₂ h1 h3)

lemma acyclic_tensorRight_of_bounded (K : Cpx R)
    (hs : ∀ (d : ℤ) (M : Mod R), (K ⊗ (CochainComplex.singleFunctor (Mod R) d).obj M).Acyclic)
    (B : Cpx R) {a b : ℤ} (hsupp : SupportedIn B a b) : (K ⊗ B).Acyclic := by
  suffices h : ∀ (n : ℕ) (B : Cpx R) (a b : ℤ),
      b - a ≤ n → SupportedIn B a b → (K ⊗ B).Acyclic by
    by_cases hab : a ≤ b
    · exact h (b - a).toNat B a b (by omega) hsupp
    · intro k; rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact (HomologicalComplex.homologyFunctor (Mod R) (.up ℤ) k).map_isZero
        (isZero_tensor_left (fun j => hsupp j (by omega)))
  intro n; induction n with
  | zero =>
    intro B a b hlen hsupp
    by_cases hab : a ≤ b
    · have hba : b = a := by omega
      subst b
      have eB : (CochainComplex.singleFunctor (Mod R) a).obj (B.X a) ≅ B :=
        HomologicalComplex.Hom.isoOfComponents
          (fun k => if hk : k = a then singleObjXIsoOfEq (.up ℤ) a (B.X a) k hk ≪≫ eqToIso (by rw [hk])
            else ⟨0, 0, (isZero_single_obj_X (.up ℤ) a _ k hk).eq_of_src _ _,
              (hsupp k (lt_or_gt_of_ne hk)).eq_of_src _ _⟩)
          (fun i j hij => by
            by_cases hi : i = a
            · have hj : j ≠ a := by change i + 1 = j at hij; omega
              exact (hsupp j (lt_or_gt_of_ne hj)).eq_of_tgt _ _
            · exact (isZero_single_obj_X (.up ℤ) a _ i hi).eq_of_src _ _)
      exact acyclic_of_iso (Iso.refl K ⊗ᵢ eB) (hs a (B.X a))
    · intro k; rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact (HomologicalComplex.homologyFunctor (Mod R) (.up ℤ) k).map_isZero
        (isZero_tensor_left (fun j => hsupp j (by omega)))
  | succ n ih =>
    intro B a b hlen hsupp
    have hb : BoundedAbove B b := fun k hk => hsupp k (Or.inr hk)
    have hSC := shortExact_tensorLeft K (truncLTShortComplex_split B b hb)
    refine hSC.acyclic_X₂ (hs b (B.X b)) (ih (truncLT B b) a (b - 1) (by omega) (fun k hk => by
      dsimp [truncLT]; by_cases hkb : k < b
      · rw [if_pos hkb]; exact hsupp k (Or.inl (by omega))
      · rw [if_neg hkb]; exact isZero_punit))

/-! #### Generic subcomplexes and eventually-constant sequential colimits -/

/-- A subcomplex of `C` specified by a family of submodules closed under `C.d`. -/
def subCpx (C : Cpx R) (P : ∀ k : ℤ, Submodule R (C.X k))
    (hP : ∀ i j x, x ∈ P i → (C.d i j).hom x ∈ P j) : Cpx R where
  X k := ModuleCat.of R (P k)
  d i j := ModuleCat.ofHom
    { toFun := fun x => ⟨(C.d i j).hom x.1, hP i j x.1 x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp }
  shape i j hij := by ext ⟨x, hx⟩; simp [C.shape i j hij]
  d_comp_d' i j k _ _ := by
    ext ⟨x, hx⟩
    exact congrArg (fun φ => φ.hom x) (C.d_comp_d i j k)

def subCpxIncl (C : Cpx R) (P : ∀ k : ℤ, Submodule R (C.X k))
    (hP : ∀ i j x, x ∈ P i → (C.d i j).hom x ∈ P j) : subCpx C P hP ⟶ C where
  f k := ModuleCat.ofHom (P k).subtype
  comm' _ _ _ := by ext ⟨x, hx⟩; rfl

def subCpxMono (C : Cpx R) {P Q : ∀ k : ℤ, Submodule R (C.X k)}
    (hP : ∀ i j x, x ∈ P i → (C.d i j).hom x ∈ P j)
    (hQ : ∀ i j x, x ∈ Q i → (C.d i j).hom x ∈ Q j)
    (hle : ∀ k, P k ≤ Q k) : subCpx C P hP ⟶ subCpx C Q hQ where
  f k := ModuleCat.ofHom (Submodule.inclusion (hle k))
  comm' _ _ _ := by ext ⟨x, hx⟩; rfl

lemma subCpx_isZero_of_bot (C : Cpx R) (P : ∀ k : ℤ, Submodule R (C.X k))
    (hP : ∀ i j x, x ∈ P i → (C.d i j).hom x ∈ P j) {k : ℤ} (hk : P k = ⊥) :
    IsZero ((subCpx C P hP).X k) := by
  rw [IsZero.iff_id_eq_zero]; ext ⟨x, hx⟩; apply Subtype.ext; change x = 0; rw [hk] at hx; exact hx

lemma subCpxIncl_isIso_of_top (C : Cpx R) (P : ∀ k : ℤ, Submodule R (C.X k))
    (hP : ∀ i j x, x ∈ P i → (C.d i j).hom x ∈ P j) {k : ℤ} (hk : P k = ⊤) :
    IsIso ((subCpxIncl C P hP).f k) := by
  refine ⟨ModuleCat.ofHom { toFun := fun x => ⟨x, hk ▸ trivial⟩
                            map_add' := fun _ _ => rfl
                            map_smul' := fun _ _ => rfl }, ?_, ?_⟩
  · ext ⟨x, hx⟩; rfl
  · ext x; rfl

/-- Eventually-constant sequential cocones are colimit cocones. -/
noncomputable def colimitIsoOfEventuallyIso (D : SeqIdx.{u} ⥤ Cpx R) (c : Cocone D)
    (heq : ∀ k : ℤ, ∃ N : ℕ, ∀ j : SeqIdx.{u}, N ≤ j.down → IsIso ((c.ι.app j).f k)) :
    colimit D ≅ c.pt := by
  have hc : IsColimit c := by
    refine HomologicalComplex.isColimitOfEval _ _ (fun k => ?_)
    let N : ℕ := (heq k).choose
    have hN : ∀ j : SeqIdx.{u}, N ≤ j.down → IsIso ((c.ι.app j).f k) := (heq k).choose_spec
    have hNiso : IsIso ((c.ι.app ⟨N⟩).f k) := hN ⟨N⟩ le_rfl
    let eN : (D.obj ⟨N⟩).X k ≅ c.pt.X k := @asIso _ _ _ _ ((c.ι.app ⟨N⟩).f k) hNiso
    refine
      { desc := fun s => eN.inv ≫ s.ι.app ⟨N⟩
        fac := fun s j => by
          let M : SeqIdx.{u} := ⟨max N j.down⟩
          have hMiso : IsIso ((c.ι.app M).f k) := hN M (le_max_left _ _)
          have hNM : (⟨N⟩ : SeqIdx.{u}) ⟶ M := homOfLE (ULift.up_le.mpr (le_max_left _ _))
          have hjM : j ⟶ M := homOfLE (ULift.up_le.mpr (le_max_right _ _))
          have hwN : (D.map hNM).f k ≫ (c.ι.app M).f k = eN.hom :=
            congrArg (fun g => g.f k) (c.w hNM)
          have hwj : (D.map hjM).f k ≫ (c.ι.app M).f k = (c.ι.app j).f k :=
            congrArg (fun g => g.f k) (c.w hjM)
          have hswN : (D.map hNM).f k ≫ s.ι.app M = s.ι.app ⟨N⟩ := s.w hNM
          have hswj : (D.map hjM).f k ≫ s.ι.app M = s.ι.app j := s.w hjM
          have hD : IsIso ((D.map hNM).f k) := by
            have : IsIso ((c.ι.app M).f k) := hMiso
            have : IsIso ((D.map hNM).f k ≫ (c.ι.app M).f k) := by rw [hwN]; exact hNiso
            exact IsIso.of_isIso_comp_right ((D.map hNM).f k) ((c.ι.app M).f k)
          let eD : (D.obj ⟨N⟩).X k ≅ (D.obj M).X k := @asIso _ _ _ _ ((D.map hNM).f k) hD
          have hfac : (c.ι.app M).f k ≫ eN.inv ≫ s.ι.app ⟨N⟩ = s.ι.app M := by
            have h1 : eD.hom ≫ (c.ι.app M).f k ≫ eN.inv ≫ s.ι.app ⟨N⟩ = eD.hom ≫ s.ι.app M := by
              rw [← Category.assoc, show eD.hom ≫ (c.ι.app M).f k = eN.hom from hwN]
              erw [Iso.hom_inv_id_assoc]
              exact hswN.symm
            have h2 := congrArg (fun φ => eD.inv ≫ φ) h1
            erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h2
            exact h2
          change (c.ι.app j).f k ≫ eN.inv ≫ s.ι.app ⟨N⟩ = s.ι.app j
          rw [← hwj, Category.assoc, hfac, hswj]
        uniq := fun s m hm => by
          have h1 : eN.hom ≫ m = s.ι.app ⟨N⟩ := hm ⟨N⟩
          have h2 := congrArg (fun φ => eN.inv ≫ φ) h1
          erw [Iso.inv_hom_id_assoc] at h2
          exact h2 }
  exact (colimit.isColimit D).coconePointUniqueUpToIso hc

def subCpxDiagram (C : Cpx R) (P : ℕ → ∀ k : ℤ, Submodule R (C.X k))
    (hP : ∀ n i j x, x ∈ P n i → (C.d i j).hom x ∈ P n j)
    (hmono : ∀ {m n}, m ≤ n → ∀ k, P m k ≤ P n k) : SeqIdx.{u} ⥤ Cpx R where
  obj n := subCpx C (P n.down) (hP n.down)
  map {m n} h := subCpxMono C (hP _) (hP _) (hmono (ULift.up_le.mp (leOfHom h)))
  map_id _ := by apply HomologicalComplex.hom_ext; intro k; ext ⟨x, hx⟩; rfl
  map_comp _ _ := by apply HomologicalComplex.hom_ext; intro k; ext ⟨x, hx⟩; rfl

noncomputable def subCpxColimitIso (C : Cpx R) (P : ℕ → ∀ k : ℤ, Submodule R (C.X k))
    (hP : ∀ n i j x, x ∈ P n i → (C.d i j).hom x ∈ P n j)
    (hmono : ∀ {m n}, m ≤ n → ∀ k, P m k ≤ P n k)
    (htop : ∀ k : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P n k = ⊤) :
    colimit (subCpxDiagram C P hP hmono) ≅ C :=
  colimitIsoOfEventuallyIso (subCpxDiagram C P hP hmono)
    { pt := C
      ι :=
        { app := fun n => subCpxIncl C (P n.down) (hP n.down)
          naturality := fun _ _ _ => by apply HomologicalComplex.hom_ext; intro k; ext ⟨x, hx⟩; rfl } }
    (fun k => let ⟨N, hN⟩ := htop k; ⟨N, fun j hj => subCpxIncl_isIso_of_top C _ _ (hN j.down hj)⟩)

/-- Stupid truncation family `σ_{≥ -n} C`. -/
def truncGEPred (C : Cpx R) (n : ℕ) (k : ℤ) : Submodule R (C.X k) :=
  if -(n : ℤ) ≤ k then ⊤ else ⊥

lemma truncGEPred_closed (C : Cpx R) (n : ℕ) (i j : ℤ) (x : C.X i)
    (hx : x ∈ truncGEPred C n i) : (C.d i j).hom x ∈ truncGEPred C n j := by
  dsimp [truncGEPred] at hx ⊢
  by_cases hi : -(n : ℤ) ≤ i
  · by_cases hij : i + 1 = j
    · rw [if_pos (by omega)]; trivial
    · have h0 : C.d i j = 0 := C.shape i j hij
      simp [h0]
  · rw [if_neg hi] at hx; rw [(by simpa using hx : x = 0), map_zero]; exact zero_mem _

lemma isKFlat_of_boundedAbove_free (P : Cpx R) (hfree : DegreewiseFree P)
    {b : ℤ} (hb : BoundedAbove P b) : IsKFlat R P := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → ∀ k, truncGEPred P m k ≤ truncGEPred P n k := by
    intro m n hmn k; dsimp [truncGEPred]
    by_cases hk : -(m : ℤ) ≤ k
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk]; exact bot_le
  have eP := subCpxColimitIso P (truncGEPred P) (truncGEPred_closed P) hmono
    (fun k => ⟨(-k).toNat, fun n hn => by dsimp [truncGEPred]; rw [if_pos (by omega)]⟩)
  refine isKFlat_of_iso eP (isKFlat_colimit _ (fun m => ?_))
  refine isKFlat_of_bounded_free _ ?_ (a := -(m.down : ℤ)) (b := b) ?_
  · intro k
    by_cases hk : -(m.down : ℤ) ≤ k
    · obtain ⟨S, ⟨eS⟩⟩ := hfree k
      have hiso : IsIso ((subCpxIncl P (truncGEPred P m.down) (truncGEPred_closed P m.down)).f k) :=
        subCpxIncl_isIso_of_top P (truncGEPred P m.down) (truncGEPred_closed P m.down)
          (by dsimp [truncGEPred]; rw [if_pos hk])
      exact ⟨S, ⟨@asIso _ _ _ _ ((subCpxIncl P (truncGEPred P m.down) (truncGEPred_closed P m.down)).f k) hiso ≪≫ eS⟩⟩
    · exact ⟨PEmpty, ⟨{
        hom := 0
        inv := 0
        hom_inv_id := (subCpx_isZero_of_bot P (truncGEPred P m.down) (truncGEPred_closed P m.down) (by dsimp [truncGEPred]; rw [if_neg hk])).eq_of_src _ _
        inv_hom_id := by
          ext x; exact x.elim }⟩⟩
  · intro k hk
    by_cases hmk : -(m.down : ℤ) ≤ k
    · have hiso : IsIso ((subCpxIncl P (truncGEPred P m.down) (truncGEPred_closed P m.down)).f k) :=
        subCpxIncl_isIso_of_top P (truncGEPred P m.down) (truncGEPred_closed P m.down)
          (by dsimp [truncGEPred]; rw [if_pos hmk])
      exact IsZero.of_iso (hb k (by omega))
        (@asIso _ _ _ _ ((subCpxIncl P (truncGEPred P m.down) (truncGEPred_closed P m.down)).f k) hiso)
    · exact subCpx_isZero_of_bot P (truncGEPred P m.down) (truncGEPred_closed P m.down) (by dsimp [truncGEPred]; rw [if_neg hmk])

lemma acyclic_tensorRight_of_boundedAbove (K : Cpx R)
    (hs : ∀ (d : ℤ) (M : Mod R), (K ⊗ (CochainComplex.singleFunctor (Mod R) d).obj M).Acyclic)
    (C : Cpx R) {b : ℤ} (hb : BoundedAbove C b) : (K ⊗ C).Acyclic := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → ∀ k, truncGEPred C m k ≤ truncGEPred C n k := by
    intro m n hmn k; dsimp [truncGEPred]
    by_cases hk : -(m : ℤ) ≤ k
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk]; exact bot_le
  have eC := subCpxColimitIso C (truncGEPred C) (truncGEPred_closed C) hmono
    (fun k => ⟨(-k).toNat, fun n hn => by dsimp [truncGEPred]; rw [if_pos (by omega)]⟩)
  refine acyclic_of_iso ((tensorColimitIso K _).symm ≪≫ (Iso.refl K ⊗ᵢ eC))
    (acyclic_colimit _ (fun m => acyclic_tensorRight_of_bounded K hs _ (a := -(m.down : ℤ)) (b := b) (fun k hk => ?_)))
  by_cases hmk : -(m.down : ℤ) ≤ k
  · have hiso := subCpxIncl_isIso_of_top C (truncGEPred C m.down) (truncGEPred_closed C m.down)
      (by dsimp [truncGEPred]; rw [if_pos hmk])
    exact IsZero.of_iso (hb k (by omega)) (@asIso _ _ _ _ ((subCpxIncl C _ _).f k) hiso)
  · exact subCpx_isZero_of_bot C (truncGEPred C m.down) (truncGEPred_closed C m.down)
      (by dsimp [truncGEPred]; rw [if_neg hmk])

/-- Canonical truncation family `τ_{≤ n} C`. -/
def canonTruncLEPred (C : Cpx R) (n : ℕ) (k : ℤ) : Submodule R (C.X k) :=
  if k < (n : ℤ) then ⊤
  else if k = (n : ℤ) then LinearMap.ker (C.d k (k + 1)).hom
  else ⊥

lemma canonTruncLEPred_closed (C : Cpx R) (n : ℕ) (i j : ℤ) (x : C.X i)
    (hx : x ∈ canonTruncLEPred C n i) : (C.d i j).hom x ∈ canonTruncLEPred C n j := by
  dsimp [canonTruncLEPred] at hx ⊢
  by_cases hi : i < (n : ℤ)
  · by_cases hj : j < (n : ℤ)
    · rw [if_pos hj]; trivial
    · by_cases hjn : j = (n : ℤ)
      · rw [if_neg hj, if_pos hjn, LinearMap.mem_ker]
        exact congrArg (fun φ => φ.hom x) (C.d_comp_d i j (j + 1))
      · have hij : ¬ (i + 1 = j) := by omega
        have h0 : C.d i j = 0 := C.shape i j hij
        simp [h0]
  · by_cases hin : i = (n : ℤ)
    · rw [if_neg hi, if_pos hin, LinearMap.mem_ker] at hx
      by_cases hij : i + 1 = j
      · subst hij; rw [hx]; exact zero_mem _
      · have h0 : C.d i j = 0 := C.shape i j hij
        simp [h0]
    · rw [if_neg hi, if_neg hin] at hx
      rw [(by simpa using hx : x = 0), map_zero]; exact zero_mem _

lemma canonTruncLEPred_mono (C : Cpx R) {m n : ℕ} (hmn : m ≤ n) (k : ℤ) :
    canonTruncLEPred C m k ≤ canonTruncLEPred C n k := by
  dsimp [canonTruncLEPred]
  by_cases h1 : k < (m : ℤ)
  · rw [if_pos h1, if_pos (by omega)]
  · by_cases h2 : k = (m : ℤ)
    · rw [if_neg h1, if_pos h2]
      by_cases h3 : k < (n : ℤ)
      · rw [if_pos h3]; exact le_top
      · rw [if_neg h3, if_pos (by omega)]
    · rw [if_neg h1, if_neg h2]; exact bot_le

lemma acyclic_tensorRight_of_all (K : Cpx R)
    (hs : ∀ (d : ℤ) (M : Mod R), (K ⊗ (CochainComplex.singleFunctor (Mod R) d).obj M).Acyclic)
    (C : Cpx R) : (K ⊗ C).Acyclic := by
  have eC := subCpxColimitIso C (canonTruncLEPred C) (canonTruncLEPred_closed C)
    (canonTruncLEPred_mono C)
    (fun k => ⟨(k + 1).toNat, fun n hn => by dsimp [canonTruncLEPred]; rw [if_pos (by omega)]⟩)
  exact acyclic_of_iso ((tensorColimitIso K _).symm ≪≫ (Iso.refl K ⊗ᵢ eC))
    (acyclic_colimit _ (fun n => acyclic_tensorRight_of_boundedAbove K hs _ (b := (n.down : ℤ)) (fun k hk =>
      subCpx_isZero_of_bot C (canonTruncLEPred C n.down) (canonTruncLEPred_closed C n.down)
        (by dsimp [canonTruncLEPred]; rw [if_neg (by omega), if_neg (by omega)]))))

/-! ### Section 4: Elementary Spaltenstein K-flat resolution -/

noncomputable section

private def resNode (Y : Cpx R) (b : ℤ) : (m : ℕ) →
    Σ' (S : Type u), (ModuleCat.of R (S →₀ R) ⟶ Y.X (b - m)) × Submodule R (S →₀ R)
  | 0 =>
    ⟨Y.X b,
      ModuleCat.ofHom (Finsupp.linearCombination R id) ≫ eqToHom (by simp),
      ⊤⟩
  | m + 1 =>
    let prev := resNode Y b m
    let S' := { z : (prev.1 →₀ R) × Y.X (b - (m + 1 : ℕ)) //
      z.1 ∈ prev.2.2 ∧ prev.2.1.hom z.1 = (Y.d (b - (m + 1 : ℕ)) (b - m)).hom z.2 }
    let d' : ModuleCat.of R (S' →₀ R) ⟶ ModuleCat.of R (prev.1 →₀ R) :=
      ModuleCat.ofHom (Finsupp.linearCombination R (fun z : S' => z.1.1))
    let p' : ModuleCat.of R (S' →₀ R) ⟶ Y.X (b - (m + 1 : ℕ)) :=
      ModuleCat.ofHom (Finsupp.linearCombination R (fun z : S' => z.1.2))
    ⟨S', p', LinearMap.ker d'.hom⟩

private abbrev resS (Y : Cpx R) (b : ℤ) (m : ℕ) : Type u := (resNode Y b m).1
private abbrev resM (Y : Cpx R) (b : ℤ) (m : ℕ) : Mod R := ModuleCat.of R (resS Y b m →₀ R)
private abbrev resP (Y : Cpx R) (b : ℤ) (m : ℕ) : resM Y b m ⟶ Y.X (b - m) := (resNode Y b m).2.1
private abbrev resKer (Y : Cpx R) (b : ℤ) (m : ℕ) : Submodule R (resS Y b m →₀ R) := (resNode Y b m).2.2

private def resD (Y : Cpx R) (b : ℤ) (m : ℕ) : resM Y b (m + 1) ⟶ resM Y b m :=
  ModuleCat.ofHom (Finsupp.linearCombination R (fun z : resS Y b (m + 1) => z.1.1))

private lemma resD_comp_resD (Y : Cpx R) (b : ℤ) (m : ℕ) :
    resD Y b (m + 1) ≫ resD Y b m = 0 := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro z
  apply LinearMap.ext_ring
  change (resD Y b m).hom (Finsupp.linearCombination R (fun w : resS Y b (m + 2) => w.1.1)
    (Finsupp.single z 1)) = 0
  erw [Finsupp.linearCombination_single, one_smul]
  exact z.2.1

private lemma resD_comp_resP (Y : Cpx R) (b : ℤ) (m : ℕ) :
    resD Y b m ≫ resP Y b m = resP Y b (m + 1) ≫ Y.d (b - (m + 1 : ℕ)) (b - m) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro z
  apply LinearMap.ext_ring
  change (resP Y b m).hom (Finsupp.linearCombination R (fun w : resS Y b (m + 1) => w.1.1)
    (Finsupp.single z 1)) =
    (Y.d (b - (m + 1 : ℕ)) (b - m)).hom
      (Finsupp.linearCombination R (fun w : resS Y b (m + 1) => w.1.2) (Finsupp.single z 1))
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  exact z.2.2

private lemma resCpx_X_eq (Y : Cpx R) (b k : ℤ) (hk : k ≤ b) (m : ℕ) (hm : (b - k).toNat = m) :
    (if k ≤ b then resM Y b (b - k).toNat else ModuleCat.of R PUnit) = resM Y b m := by
  rw [if_pos hk, hm]

/-- Downward free resolution of a bounded-above complex `Y` (supported in degrees `≤ b`). -/
def resCpx (Y : Cpx R) (b : ℤ) : Cpx R where
  X k := if k ≤ b then resM Y b (b - k).toNat else ModuleCat.of R PUnit
  d i j :=
    if hi : i ≤ b then
      if hj : j ≤ b then
        if hij : i + 1 = j then
          eqToHom (resCpx_X_eq Y b i hi ((b - j).toNat + 1) (by omega)) ≫
            resD Y b (b - j).toNat ≫
            eqToHom (resCpx_X_eq Y b j hj (b - j).toNat rfl).symm
        else 0
      else 0
    else 0
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    by_cases hi : i ≤ b <;> by_cases hj : j ≤ b
    · simp [hi, hj, hij]
    all_goals simp [hi, hj]
  d_comp_d' i j k (hij : i + 1 = j) (hjk : j + 1 = k) := by
    by_cases hk : k ≤ b
    · have hj : j ≤ b := by omega
      have hi : i ≤ b := by omega
      simp only [dif_pos hi, dif_pos hj, dif_pos hk, dif_pos hij, dif_pos hjk, Category.assoc]
      have hm : (b - j).toNat = (b - k).toNat + 1 := by omega
      have hmid : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂ + 1),
          resD Y b m₁ ≫ eqToHom (congrArg (resM Y b) h) ≫ resD Y b m₂ = 0 := by
        rintro _ m₂ rfl; simp only [eqToHom_refl, Category.id_comp, resD_comp_resD]
      have h0 := hmid (b - j).toNat (b - k).toNat hm
      rw [eqToHom_trans_assoc, reassoc_of% h0, zero_comp, comp_zero]
    · simp [hk]

def resMap (Y : Cpx R) (b : ℤ) (hb : BoundedAbove Y b) : resCpx Y b ⟶ Y where
  f k :=
    if hk : k ≤ b then
      eqToHom (resCpx_X_eq Y b k hk (b - k).toNat rfl) ≫
        resP Y b (b - k).toNat ≫
        eqToHom (congrArg Y.X (by omega : b - ((b - k).toNat : ℤ) = k))
    else 0
  comm' i j (hij : i + 1 = j) := by
    by_cases hj : j ≤ b
    · have hi : i ≤ b := by omega
      rw [dif_pos hi, dif_pos hj]
      dsimp only [resCpx]
      rw [dif_pos hi, dif_pos hj, dif_pos hij]
      have hm : (b - i).toNat = (b - j).toNat + 1 := by omega
      set m := (b - j).toNat
      have hbi : b - ((m + 1 : ℕ) : ℤ) = i := by omega
      have hbj : b - (m : ℤ) = j := by omega
      have hdY : ∀ (i' j' : ℤ) (hi' : i' = i) (hj' : j' = j),
          Y.d i' j' ≫ eqToHom (congrArg Y.X hj') = eqToHom (congrArg Y.X hi') ≫ Y.d i j := by
        rintro _ _ rfl rfl; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      have haux : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂)
          (p₁ : (if i ≤ b then resM Y b (b - i).toNat else ModuleCat.of R PUnit) = resM Y b m₁)
          (p₂ : (if i ≤ b then resM Y b (b - i).toNat else ModuleCat.of R PUnit) = resM Y b m₂)
          (q₁ : b - (m₁ : ℤ) = i) (q₂ : b - (m₂ : ℤ) = i),
          eqToHom p₁ ≫ resP Y b m₁ ≫ eqToHom (congrArg Y.X q₁) =
          eqToHom p₂ ≫ resP Y b m₂ ≫ eqToHom (congrArg Y.X q₂) := by
        rintro _ _ rfl _ _ _ _; rfl
      symm
      calc (eqToHom (resCpx_X_eq Y b i hi (m + 1) hm) ≫ resD Y b m ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl).symm) ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl) ≫ resP Y b m ≫ eqToHom (congrArg Y.X hbj)
          = eqToHom (resCpx_X_eq Y b i hi (m + 1) hm) ≫ (resD Y b m ≫ resP Y b m) ≫
              eqToHom (congrArg Y.X hbj) := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        _ = eqToHom (resCpx_X_eq Y b i hi (m + 1) hm) ≫ resP Y b (m + 1) ≫
              Y.d (b - ((m + 1 : ℕ) : ℤ)) (b - (m : ℤ)) ≫ eqToHom (congrArg Y.X hbj) := by
              rw [resD_comp_resP, Category.assoc]
        _ = eqToHom (resCpx_X_eq Y b i hi (m + 1) hm) ≫ resP Y b (m + 1) ≫
              eqToHom (congrArg Y.X hbi) ≫ Y.d i j := by
              rw [hdY _ _ hbi hbj]
        _ = (eqToHom (resCpx_X_eq Y b i hi (b - i).toNat rfl) ≫
              resP Y b (b - i).toNat ≫ eqToHom (congrArg Y.X (by omega : b - ((b - i).toNat : ℤ) = i))) ≫
              Y.d i j := by
              rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ Y.d i j)
                (haux (m + 1) (b - i).toNat hm.symm _ _ hbi (by omega))
    · exact (hb j (by omega)).eq_of_tgt _ _

lemma resCpx_free (Y : Cpx R) (b : ℤ) : DegreewiseFree (resCpx Y b) := by
  intro k
  by_cases hk : k ≤ b
  · exact ⟨resS Y b (b - k).toNat, ⟨eqToIso (resCpx_X_eq Y b k hk (b - k).toNat rfl)⟩⟩
  · exact ⟨PEmpty, ⟨{
      hom := 0
      inv := 0
      hom_inv_id := by
        have hz : IsZero ((resCpx Y b).X k) := by dsimp [resCpx]; rw [if_neg hk]; exact isZero_punit
        exact hz.eq_of_src _ _
      inv_hom_id := by ext x; exact x.elim }⟩⟩

lemma resCpx_boundedAbove (Y : Cpx R) (b : ℤ) : BoundedAbove (resCpx Y b) b := by
  intro k hk; dsimp [resCpx]; rw [if_neg (by omega)]; exact isZero_punit

lemma resCpx_isKFlat (Y : Cpx R) (b : ℤ) : IsKFlat R (resCpx Y b) :=
  isKFlat_of_boundedAbove_free (resCpx Y b) (resCpx_free Y b) (resCpx_boundedAbove Y b)

private lemma resCpx_d_eq_resD (Y : Cpx R) (b k : ℤ) (hk : k + 1 ≤ b) (m : ℕ)
    (hm : (b - (k + 1)).toNat = m) :
    eqToHom (resCpx_X_eq Y b k (by omega) (m + 1) (by omega)).symm ≫ (resCpx Y b).d k (k + 1) ≫
      eqToHom (resCpx_X_eq Y b (k + 1) hk m hm) = resD Y b m := by
  dsimp only [resCpx]
  rw [dif_pos (by omega : k ≤ b), dif_pos hk, dif_pos rfl]
  subst hm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private lemma resMap_f_eq_resP (Y : Cpx R) (b : ℤ) (hb : BoundedAbove Y b) (k : ℤ) (hk : k ≤ b)
    (m : ℕ) (hm : (b - k).toNat = m) :
    eqToHom (resCpx_X_eq Y b k hk m hm).symm ≫ (resMap Y b hb).f k =
      resP Y b m ≫ eqToHom (congrArg Y.X (by omega : b - (m : ℤ) = k)) := by
  dsimp only [resMap]
  rw [dif_pos hk]
  subst hm
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma eqToHom_d_eqToHom (Y : Cpx R) {i i' j j' : ℤ} (hi : i' = i) (hj : j' = j) :
    eqToHom (congrArg Y.X hi.symm) ≫ Y.d i' j' ≫ eqToHom (congrArg Y.X hj) = Y.d i j := by
  subst hi; subst hj; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

lemma resMap_quasiIso (Y : Cpx R) (b : ℤ) (hb : BoundedAbove Y b) :
    QuasiIso (resMap Y b hb) := by
  let P := resCpx Y b
  let p := resMap Y b hb
  rw [quasiIso_iff_acyclic_mappingCone]
  intro k
  have hprev : (ComplexShape.up ℤ).prev k = k - 1 := by simp
  have hnext : (ComplexShape.up ℤ).next k = k + 1 := by simp
  rw [HomologicalComplex.exactAt_iff' _ (k - 1) k (k + 1) hprev hnext, ShortComplex.moduleCat_exact_iff]
  intro z hz
  change ((CochainComplex.mappingCone p).d k (k + 1)).hom z = 0 at hz
  have hlift : ∀ (x : P.X k),
      (P.d k (k + 1)).hom x = -(((CochainComplex.mappingCone.fst p).1.v k (k + 1) rfl).hom z) →
      (p.f k).hom x = ((CochainComplex.mappingCone.snd p).v k k (add_zero k)).hom z →
      ∃ w : (CochainComplex.mappingCone p).X (k - 1),
        ((CochainComplex.mappingCone p).d (k - 1) k).hom w = z := by
    intro x hdx hpx
    refine ⟨((CochainComplex.mappingCone.inl p).v k (k - 1) (by omega)).hom x, ?_⟩
    have h1 := congrArg (fun φ => φ.hom x)
      (CochainComplex.mappingCone.inl_v_d p k (k - 1) (k + 1) (by omega) (by omega))
    change ((CochainComplex.mappingCone p).d (k - 1) k).hom
        (((CochainComplex.mappingCone.inl p).v k (k - 1) (by omega)).hom x) =
      ((CochainComplex.mappingCone.inr p).f k).hom ((p.f k).hom x) -
      ((CochainComplex.mappingCone.inl p).v (k + 1) k (by omega)).hom ((P.d k (k + 1)).hom x) at h1
    rw [h1, hpx, hdx, map_neg, sub_neg_eq_add]
    have h2 := congrArg (fun φ => φ.hom z) (CochainComplex.mappingCone.id_X p k (k + 1) rfl)
    change ((CochainComplex.mappingCone.inl p).v (k + 1) k (by omega)).hom
          (((CochainComplex.mappingCone.fst p).1.v k (k + 1) rfl).hom z) +
        ((CochainComplex.mappingCone.inr p).f k).hom
          (((CochainComplex.mappingCone.snd p).v k k (add_zero k)).hom z) = z at h2
    rw [add_comm]; exact h2
  set u : P.X (k + 1) := ((CochainComplex.mappingCone.fst p).1.v k (k + 1) rfl).hom z
  set y : Y.X k := ((CochainComplex.mappingCone.snd p).v k k (add_zero k)).hom z
  have hdu : (P.d (k + 1) (k + 2)).hom u = 0 := by
    have h1 := congrArg (fun φ => φ.hom z)
      (CochainComplex.mappingCone.d_fst_v p k (k + 1) (k + 2) rfl (by omega))
    change (((CochainComplex.mappingCone.fst p).1.v (k + 1) (k + 2) (by omega)).hom
        (((CochainComplex.mappingCone p).d k (k + 1)).hom z)) =
      -((P.d (k + 1) (k + 2)).hom u) at h1
    rw [hz, map_zero] at h1
    exact neg_eq_zero.mp h1.symm
  have hpu : (p.f (k + 1)).hom (-u) = (Y.d k (k + 1)).hom y := by
    have h1 := congrArg (fun φ => φ.hom z)
      (CochainComplex.mappingCone.d_snd_v p k (k + 1) rfl)
    change (((CochainComplex.mappingCone.snd p).v (k + 1) (k + 1) (add_zero _)).hom
        (((CochainComplex.mappingCone p).d k (k + 1)).hom z)) =
      (p.f (k + 1)).hom u + (Y.d k (k + 1)).hom y at h1
    rw [hz, map_zero] at h1
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_right h1.symm).symm
  by_cases hkb : b < k
  · refine hlift 0 ?_ ?_
    · rw [map_zero]
      have h := (resCpx_boundedAbove Y b (k + 1) (by omega)).eq_of_src (𝟙 _) 0
      simpa using (congrArg (fun φ => φ.hom (-u)) h).symm
    · rw [map_zero]
      have h := (hb k hkb).eq_of_src (𝟙 _) 0
      simpa using (congrArg (fun φ => φ.hom y) h).symm
  · by_cases heq : k = b
    · subst heq
      have hu0 : u = 0 := by
        have h := (resCpx_boundedAbove Y k (k + 1) (by omega)).eq_of_src (𝟙 _) 0
        exact congrArg (fun φ => φ.hom u) h
      let e0 : P.X k ≅ resM Y k 0 := eqToIso (resCpx_X_eq Y k k le_rfl 0 (by omega))
      refine hlift (e0.inv.hom (Finsupp.single y 1)) ?_ ?_
      · rw [hu0, neg_zero]
        have h := (resCpx_boundedAbove Y k (k + 1) (by omega)).eq_of_tgt (P.d k (k + 1)) 0
        exact congrArg (fun φ => φ.hom (e0.inv.hom (Finsupp.single y (1 : R)))) h
      · have hf := resMap_f_eq_resP Y k hb k le_rfl 0 (by omega)
        have h1 := congrArg (fun φ => φ.hom (Finsupp.single y (1 : R))) hf
        change (p.f k).hom (e0.inv.hom (Finsupp.single y 1)) =
          (resP Y k 0 ≫ eqToHom (congrArg Y.X (by omega : k - (0 : ℕ) = k))).hom
            (Finsupp.single y 1) at h1
        rw [h1]
        have h2 : (resP Y k 0 ≫ eqToHom (congrArg Y.X (by omega : k - (0 : ℕ) = k))) =
            (ModuleCat.ofHom (Finsupp.linearCombination R (id : Y.X k → Y.X k)) : resM Y k 0 ⟶ Y.X k) := by
          dsimp only [resP, resNode]
          erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]; rfl
        have h3 := congrArg (fun φ => φ.hom (Finsupp.single y (1 : R))) h2
        rw [h3]
        change Finsupp.linearCombination R (id : Y.X k → Y.X k) (Finsupp.single y 1) = y
        rw [Finsupp.linearCombination_single, one_smul]; rfl
    · have hklt : k + 1 ≤ b := by omega
      have hkle : k ≤ b := by omega
      have hstep_m : ∀ (m : ℕ) (hm : (b - (k + 1)).toNat = m),
          ∃ w : (CochainComplex.mappingCone p).X (k - 1),
            ((CochainComplex.mappingCone p).d (k - 1) k).hom w = z := by
        intro m hm
        have hm1 : (b - k).toNat = m + 1 := by omega
        have hbk1 : b - (m : ℤ) = k + 1 := by omega
        have hbk : b - ((m + 1 : ℕ) : ℤ) = k := by omega
        let em : P.X (k + 1) ≅ resM Y b m := eqToIso (resCpx_X_eq Y b (k + 1) hklt m hm)
        let em1 : P.X k ≅ resM Y b (m + 1) := eqToIso (resCpx_X_eq Y b k hkle (m + 1) hm1)
        let eYk : Y.X k ≅ Y.X (b - ((m + 1 : ℕ) : ℤ)) := eqToIso (congrArg Y.X hbk.symm)
        let u' : resM Y b m := em.hom.hom (-u)
        let y' : Y.X (b - ((m + 1 : ℕ) : ℤ)) := eYk.hom.hom y
        have hu'_ker : u' ∈ resKer Y b m := by
          cases m with
          | zero => trivial
          | succ m' =>
            change (resD Y b m').hom u' = 0
            have hk2 : k + 2 ≤ b := by omega
            have hm' : (b - (k + 2)).toNat = m' := by omega
            have hd_eq := resCpx_d_eq_resD Y b (k + 1) (by omega) m' (by omega)
            have h1 := congrArg (fun φ => φ.hom u') hd_eq
            have hinv : (eqToHom (resCpx_X_eq Y b (k + 1) hklt (m' + 1) hm).symm).hom u' = -u :=
              congrArg (fun φ => φ.hom (-u)) em.hom_inv_id
            have h0 : (P.d (k + 1) (k + 1 + 1)).hom (-u) = 0 := by
              have : k + 1 + 1 = k + 2 := by omega
              rw [this, map_neg, hdu, neg_zero]
            change (eqToHom (resCpx_X_eq Y b (k + 1 + 1) (by omega) m' (by omega))).hom
              ((P.d (k + 1) (k + 1 + 1)).hom
                ((eqToHom (resCpx_X_eq Y b (k + 1) hklt (m' + 1) hm).symm).hom u')) =
              (resD Y b m').hom u' at h1
            rw [hinv, h0] at h1
            rw [← h1]
            exact map_zero _
        have hpu' : (resP Y b m).hom u' = (Y.d (b - ((m + 1 : ℕ) : ℤ)) (b - (m : ℤ))).hom y' := by
          have hp_eq := resMap_f_eq_resP Y b hb (k + 1) hklt m hm
          have hd_eq := eqToHom_d_eqToHom Y hbk hbk1
          suffices h : (eqToHom (congrArg Y.X hbk1)).hom ((resP Y b m).hom u') =
              (eqToHom (congrArg Y.X hbk1)).hom
                ((Y.d (b - ((m + 1 : ℕ) : ℤ)) (b - (m : ℤ))).hom (eYk.hom.hom y)) by
            have h' := congrArg (eqToHom (congrArg Y.X hbk1).symm).hom h
            have hc : ∀ (x : Y.X (b - (m : ℤ))),
                (eqToHom (congrArg Y.X hbk1).symm).hom ((eqToHom (congrArg Y.X hbk1)).hom x) = x := by
              intro x
              exact congrArg (fun φ => φ.hom x) (by rw [eqToHom_trans, eqToHom_refl] :
                eqToHom (congrArg Y.X hbk1) ≫ eqToHom (congrArg Y.X hbk1).symm = 𝟙 _)
            rwa [hc, hc] at h'
          have h1 := congrArg (fun φ => φ.hom u') hp_eq
          have hinv : (eqToHom (resCpx_X_eq Y b (k + 1) hklt m hm).symm).hom u' = -u :=
            congrArg (fun φ => φ.hom (-u)) em.hom_inv_id
          have h2 := congrArg (fun φ => φ.hom y) hd_eq
          change (p.f (k + 1)).hom ((eqToHom (resCpx_X_eq Y b (k + 1) hklt m hm).symm).hom u') =
            (eqToHom (congrArg Y.X hbk1)).hom ((resP Y b m).hom u') at h1
          change (eqToHom (congrArg Y.X hbk1)).hom
              ((Y.d (b - ((m + 1 : ℕ) : ℤ)) (b - (m : ℤ))).hom (eYk.hom.hom y)) =
            (Y.d k (k + 1)).hom y at h2
          rw [hinv] at h1
          rw [← h1, hpu, ← h2]
        let s : resS Y b (m + 1) := ⟨(u', y'), ⟨hu'_ker, hpu'⟩⟩
        refine hlift (em1.inv.hom (Finsupp.single s 1)) ?_ ?_
        · have hd1 : em1.inv ≫ P.d k (k + 1) = resD Y b m ≫ em.inv := by
            rw [Iso.eq_comp_inv, Category.assoc]
            exact resCpx_d_eq_resD Y b k hklt m hm
          have h1 := congrArg (fun φ => φ.hom (Finsupp.single s (1 : R))) hd1
          dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
          rw [h1]
          have h2 : (resD Y b m).hom (Finsupp.single s 1) = u' := by
            dsimp only [resD]
            rw [ModuleCat.hom_ofHom, Finsupp.linearCombination_single, one_smul]
          rw [h2]
          exact congrArg (fun φ => φ.hom (-u)) em.hom_inv_id
        · have hp1 : em1.inv ≫ p.f k = resP Y b (m + 1) ≫ eYk.inv :=
            resMap_f_eq_resP Y b hb k hkle (m + 1) hm1
          have h1 := congrArg (fun φ => φ.hom (Finsupp.single s (1 : R))) hp1
          dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
          rw [h1]
          have h2 : (resP Y b (m + 1)).hom (Finsupp.single s 1) = y' := by
            change Finsupp.linearCombination R (fun z : resS Y b (m + 1) => z.1.2)
              (Finsupp.single s 1) = y'
            rw [Finsupp.linearCombination_single, one_smul]
          rw [h2]
          exact congrArg (fun φ => φ.hom y) eYk.hom_inv_id
      exact hstep_m (b - (k + 1)).toNat rfl

/-- Strict lifting of a map from a bounded-above degreewise-free complex into `resCpx Y b`. -/
private structure LiftStep (Q Y : Cpx R) (b : ℤ) (f : Q ⟶ Y) (m : ℕ) where
  g : Q.X (b - m) ⟶ resM Y b m
  hp : g ≫ resP Y b m = f.f (b - m)
  hker : ∀ x : Q.X (b - ((m + 1 : ℕ) : ℤ)),
    g.hom ((Q.d (b - ((m + 1 : ℕ) : ℤ)) (b - m)).hom x) ∈ resKer Y b m

private noncomputable def liftStepBuild (Q Y : Cpx R) (b : ℤ) (hfree : DegreewiseFree Q)
    (f : Q ⟶ Y) : (m : ℕ) → LiftStep Q Y b f m
  | 0 =>
    let S := (hfree b).choose
    let eS : Q.X b ≅ ModuleCat.of R (S →₀ R) := (hfree b).choose_spec.some
    let g0 : Q.X (b - (0 : ℕ)) ⟶ resM Y b 0 :=
      eqToHom (by simp) ≫ eS.hom ≫
        ModuleCat.ofHom (Finsupp.linearCombination R
          (fun s : S => Finsupp.single ((f.f b).hom (eS.inv.hom (Finsupp.single s 1))) 1))
    { g := g0
      hp := by
        have h0 : (b - (0 : ℕ) : ℤ) = b := by simp
        rw [← cancel_epi (eS.inv ≫ eqToHom (congrArg Q.X h0.symm))]
        apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
        have hlhs : (eS.inv ≫ eqToHom (congrArg Q.X h0.symm)) ≫ g0 ≫ resP Y b 0 =
            (ModuleCat.ofHom (Finsupp.linearCombination R
              (fun s : S => Finsupp.single ((f.f b).hom (eS.inv.hom (Finsupp.single s 1))) 1)) :
                ModuleCat.of R (S →₀ R) ⟶ resM Y b 0) ≫ resP Y b 0 := by
          dsimp only [g0]
          rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom (congrArg Q.X h0.symm)),
            eqToHom_trans, eqToHom_refl, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
        have hrhs : (eS.inv ≫ eqToHom (congrArg Q.X h0.symm)) ≫ f.f (b - (0 : ℕ)) =
            eS.inv ≫ f.f b ≫ eqToHom (by simp) := by
          rw [Category.assoc]; congr 1
          have hsub : ∀ (k' : ℤ) (hk' : k' = b),
              eqToHom (congrArg Q.X hk'.symm) ≫ f.f k' = f.f b ≫ eqToHom (congrArg Y.X hk'.symm) := by
            rintro _ rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact hsub (b - (0 : ℕ)) h0
        rw [hlhs, hrhs]
        change (eqToHom (by simp : Y.X b = Y.X (b - (0 : ℕ)))).hom
            (Finsupp.linearCombination R (id : Y.X b → Y.X b)
              (Finsupp.linearCombination R
                (fun s : S => Finsupp.single ((f.f b).hom (eS.inv.hom (Finsupp.single s 1))) 1)
                (Finsupp.single s 1))) =
          (eqToHom (by simp : Y.X b = Y.X (b - (0 : ℕ)))).hom
            ((f.f b).hom (eS.inv.hom (Finsupp.single s 1)))
        rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
        rfl
      hker := fun _ => trivial }
  | m + 1 =>
    let prev := liftStepBuild Q Y b hfree f m
    let k : ℤ := b - ((m + 1 : ℕ) : ℤ)
    let S := (hfree k).choose
    let eS : Q.X k ≅ ModuleCat.of R (S →₀ R) := (hfree k).choose_spec.some
    let zfun : S → resS Y b (m + 1) := fun s =>
      let q_s := eS.inv.hom (Finsupp.single s 1)
      let u := prev.g.hom ((Q.d k (b - m)).hom q_s)
      let y := (f.f k).hom q_s
      ⟨(u, y), ⟨prev.hker q_s, by
        have h1 := congrArg (fun φ => φ.hom ((Q.d k (b - m)).hom q_s)) prev.hp
        have h2 := congrArg (fun φ => φ.hom q_s) (f.comm k (b - m))
        dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
        rw [h1, h2]⟩⟩
    let g1 : Q.X k ⟶ resM Y b (m + 1) :=
      eS.hom ≫ ModuleCat.ofHom (Finsupp.linearCombination R (fun s : S => Finsupp.single (zfun s) 1))
    have hcomm : g1 ≫ resD Y b m = Q.d k (b - m) ≫ prev.g := by
      rw [← cancel_epi eS.inv]
      apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
      dsimp only [g1, resD]
      rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
      rfl
    { g := g1
      hp := by
        rw [← cancel_epi eS.inv]
        apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
        change Finsupp.linearCombination R (fun z : resS Y b (m + 1) => z.1.2)
            (Finsupp.linearCombination R (fun s : S => Finsupp.single (zfun s) 1)
              ((eS.inv ≫ eS.hom).hom (Finsupp.single s 1))) =
          (f.f k).hom (eS.inv.hom (Finsupp.single s 1))
        rw [Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply,
          Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
      hker := fun x => by
        change (resD Y b m).hom (g1.hom ((Q.d (b - ((m + 2 : ℕ) : ℤ)) k).hom x)) = 0
        have h1 := congrArg (fun φ => φ.hom ((Q.d (b - ((m + 2 : ℕ) : ℤ)) k).hom x)) hcomm
        dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
        rw [h1]
        have h2 := congrArg (fun φ => prev.g.hom (φ.hom x))
          (Q.d_comp_d (b - ((m + 2 : ℕ) : ℤ)) k (b - m))
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply, map_zero] using h2 }

private lemma liftStepBuild_comm (Q Y : Cpx R) (b : ℤ) (hfree : DegreewiseFree Q)
    (f : Q ⟶ Y) (m : ℕ) :
    (liftStepBuild Q Y b hfree f (m + 1)).g ≫ resD Y b m =
      Q.d (b - ((m + 1 : ℕ) : ℤ)) (b - m) ≫ (liftStepBuild Q Y b hfree f m).g := by
  let k : ℤ := b - ((m + 1 : ℕ) : ℤ)
  let S := (hfree k).choose
  let eS : Q.X k ≅ ModuleCat.of R (S →₀ R) := (hfree k).choose_spec.some
  rw [← cancel_epi eS.inv]
  apply ModuleCat.hom_ext; apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  change (resD Y b m).hom
      (Finsupp.linearCombination R _ ((eS.inv ≫ eS.hom).hom (Finsupp.single s 1))) =
    (liftStepBuild Q Y b hfree f m).g.hom ((Q.d k (b - m)).hom (eS.inv.hom (Finsupp.single s 1)))
  rw [Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply,
    Finsupp.linearCombination_single, one_smul]
  exact (Finsupp.linearCombination_single R (1 : R) _).trans (one_smul R _)

noncomputable def strictLift (Q Y : Cpx R) (b : ℤ) (hfree : DegreewiseFree Q)
    (_hbQ : BoundedAbove Q b) (f : Q ⟶ Y) : Q ⟶ resCpx Y b where
  f k :=
    if hk : k ≤ b then
      eqToHom (congrArg Q.X (by omega : k = b - ((b - k).toNat : ℤ))) ≫
        (liftStepBuild Q Y b hfree f (b - k).toNat).g ≫
        eqToHom (resCpx_X_eq Y b k hk (b - k).toNat rfl).symm
    else 0
  comm' i j (hij : i + 1 = j) := by
    by_cases hj : j ≤ b
    · have hi : i ≤ b := by omega
      rw [dif_pos hi, dif_pos hj]
      dsimp only [resCpx]
      rw [dif_pos hi, dif_pos hj, dif_pos hij]
      have haux : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂)
          (p₁ : i = b - (m₁ : ℤ)) (p₂ : i = b - (m₂ : ℤ))
          (q₁ : (if i ≤ b then resM Y b (b - i).toNat else ModuleCat.of R PUnit) = resM Y b m₁)
          (q₂ : (if i ≤ b then resM Y b (b - i).toNat else ModuleCat.of R PUnit) = resM Y b m₂),
          eqToHom (congrArg Q.X p₁) ≫ (liftStepBuild Q Y b hfree f m₁).g ≫ eqToHom q₁.symm =
          eqToHom (congrArg Q.X p₂) ≫ (liftStepBuild Q Y b hfree f m₂).g ≫ eqToHom q₂.symm := by
        rintro _ _ rfl _ _ _ _; rfl
      set m := (b - j).toNat
      have hm : (b - i).toNat = m + 1 := by omega
      have hbi : b - ((m + 1 : ℕ) : ℤ) = i := by omega
      have hbj : b - (m : ℤ) = j := by omega
      have hdQ : ∀ (i' j' : ℤ) (hi' : i' = i) (hj' : j' = j),
          Q.d i j ≫ eqToHom (congrArg Q.X hj'.symm) =
            eqToHom (congrArg Q.X hi'.symm) ≫ Q.d i' j' := by
        rintro _ _ rfl rfl; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      symm
      calc Q.d i j ≫ eqToHom (congrArg Q.X hbj.symm) ≫ (liftStepBuild Q Y b hfree f m).g ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl).symm
          = eqToHom (congrArg Q.X hbi.symm) ≫
              (Q.d (b - ((m + 1 : ℕ) : ℤ)) (b - (m : ℤ)) ≫ (liftStepBuild Q Y b hfree f m).g) ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl).symm := by
              rw [← Category.assoc (Q.d i j), hdQ _ _ hbi hbj, Category.assoc, Category.assoc]
        _ = eqToHom (congrArg Q.X hbi.symm) ≫
              ((liftStepBuild Q Y b hfree f (m + 1)).g ≫ resD Y b m) ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl).symm := by
              rw [liftStepBuild_comm]
        _ = (eqToHom (congrArg Q.X hbi.symm) ≫ (liftStepBuild Q Y b hfree f (m + 1)).g ≫
              eqToHom (resCpx_X_eq Y b i hi (m + 1) hm).symm) ≫
              eqToHom (resCpx_X_eq Y b i hi (m + 1) hm) ≫ resD Y b m ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl).symm := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        _ = (eqToHom (congrArg Q.X (by omega : i = b - ((b - i).toNat : ℤ))) ≫
              (liftStepBuild Q Y b hfree f (b - i).toNat).g ≫
              eqToHom (resCpx_X_eq Y b i hi (b - i).toNat rfl).symm) ≫
              eqToHom (resCpx_X_eq Y b i hi (m + 1) hm) ≫ resD Y b m ≫
              eqToHom (resCpx_X_eq Y b j hj m rfl).symm := by
              exact congrArg (· ≫ _) (haux (m + 1) (b - i).toNat hm.symm hbi.symm (by omega)
                (resCpx_X_eq Y b i hi (m + 1) hm) (resCpx_X_eq Y b i hi (b - i).toNat rfl))
    · have hz : IsZero ((resCpx Y b).X j) := resCpx_boundedAbove Y b j (by omega)
      exact hz.eq_of_tgt _ _

lemma strictLift_comp_resMap (Q Y : Cpx R) (b : ℤ) (hfree : DegreewiseFree Q)
    (hbQ : BoundedAbove Q b) (hbY : BoundedAbove Y b) (f : Q ⟶ Y) :
    strictLift Q Y b hfree hbQ f ≫ resMap Y b hbY = f := by
  apply HomologicalComplex.hom_ext; intro k
  dsimp only [HomologicalComplex.comp_f, strictLift, resMap]
  by_cases hk : k ≤ b
  · rw [dif_pos hk, dif_pos hk]
    set m := (b - k).toNat
    have hbk : b - (m : ℤ) = k := by omega
    have haux : ∀ (k' : ℤ) (h : k' = k),
        eqToHom (congrArg Q.X h.symm) ≫ f.f k' ≫ eqToHom (congrArg Y.X h) = f.f k := by
      rintro _ rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    calc eqToHom (congrArg Q.X hbk.symm) ≫ (liftStepBuild Q Y b hfree f m).g ≫
            eqToHom (resCpx_X_eq Y b k hk m rfl).symm ≫
            eqToHom (resCpx_X_eq Y b k hk m rfl) ≫ resP Y b m ≫ eqToHom (congrArg Y.X hbk)
        = eqToHom (congrArg Q.X hbk.symm) ≫ ((liftStepBuild Q Y b hfree f m).g ≫ resP Y b m) ≫
            eqToHom (congrArg Y.X hbk) := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = eqToHom (congrArg Q.X hbk.symm) ≫ f.f (b - (m : ℤ)) ≫ eqToHom (congrArg Y.X hbk) := by
            rw [(liftStepBuild Q Y b hfree f m).hp]
      _ = f.f k := haux _ hbk
  · exact (hbQ k (by omega)).eq_of_src _ _

/-- Build a sequential functor `SeqIdx ⥤ Cpx R` from objects `A n` and step maps `A n ⟶ A (n + 1)`. -/
private def seqMap (A : ℕ → Cpx R) (step : ∀ n, A n ⟶ A (n + 1)) :
    ∀ {m n : ℕ}, m ≤ n → (A m ⟶ A n)
  | m, 0, h => eqToHom (congrArg A (Nat.le_zero.mp h))
  | m, n + 1, h =>
    if hlt : m ≤ n then seqMap A step hlt ≫ step n
    else eqToHom (congrArg A (by omega))

private lemma seqMap_refl (A : ℕ → Cpx R) (step : ∀ n, A n ⟶ A (n + 1)) (n : ℕ) :
    seqMap A step (le_refl n) = 𝟙 (A n) := by
  cases n with
  | zero => simp [seqMap]
  | succ n => simp [seqMap]

private lemma seqMap_trans (A : ℕ → Cpx R) (step : ∀ n, A n ⟶ A (n + 1))
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    seqMap A step hlm ≫ seqMap A step hmn = seqMap A step (hlm.trans hmn) := by
  induction n with
  | zero =>
    have hl : l = 0 := by omega
    have hm : m = 0 := by omega
    subst hl; subst hm; simp [seqMap]
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · have hln' : l ≤ n := hlm.trans hmn'
      simp only [seqMap, dif_pos hmn', dif_pos hln', ← Category.assoc, ih hmn']
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      simp only [seqMap, dif_neg (Nat.not_succ_le_self n), eqToHom_refl, Category.comp_id]

private def seqFunctor (A : ℕ → Cpx R) (step : ∀ n, A n ⟶ A (n + 1)) : SeqIdx.{u} ⥤ Cpx R where
  obj n := A n.down
  map {_ _} h := seqMap A step (ULift.up_le.mp (leOfHom h))
  map_id _ := seqMap_refl A step _
  map_comp _ _ := (seqMap_trans A step _ _).symm

/-- Every cochain complex of `R`-modules admits a K-flat resolution `q : Q ⟶ F`. -/
lemma exists_kFlat_resolution (F : Cpx R) :
    ∃ (Q : Cpx R) (q : Q ⟶ F), IsKFlat R Q ∧ QuasiIso q := by
  let T : ℕ → Cpx R := fun n => subCpx F (canonTruncLEPred F n) (canonTruncLEPred_closed F n)
  have hTb : ∀ n : ℕ, BoundedAbove (T n) (n : ℤ) := fun n k hk =>
    subCpx_isZero_of_bot F (canonTruncLEPred F n) (canonTruncLEPred_closed F n) (by
      dsimp [canonTruncLEPred]; rw [if_neg (by omega), if_neg (by omega)])
  let incl : ∀ n : ℕ, T n ⟶ T (n + 1) := fun n =>
    subCpxMono F (canonTruncLEPred_closed F n) (canonTruncLEPred_closed F (n + 1))
      (canonTruncLEPred_mono F (Nat.le_succ n))
  let Q : ℕ → Cpx R := fun n => resCpx (T n) (n : ℤ)
  let q : ∀ n : ℕ, Q n ⟶ T n := fun n => resMap (T n) (n : ℤ) (hTb n)
  let step : ∀ n : ℕ, Q n ⟶ Q (n + 1) := fun n =>
    strictLift (Q n) (T (n + 1)) ((n + 1 : ℕ) : ℤ) (resCpx_free (T n) (n : ℤ))
      (fun k hk => resCpx_boundedAbove (T n) (n : ℤ) k (by omega)) (q n ≫ incl n)
  have hstep : ∀ n : ℕ, step n ≫ q (n + 1) = q n ≫ incl n := fun n =>
    strictLift_comp_resMap (Q n) (T (n + 1)) ((n + 1 : ℕ) : ℤ) (resCpx_free (T n) (n : ℤ))
      (fun k hk => resCpx_boundedAbove (T n) (n : ℤ) k (by omega)) (hTb (n + 1)) (q n ≫ incl n)
  let D_Q : SeqIdx.{u} ⥤ Cpx R := seqFunctor Q step
  let D_T : SeqIdx.{u} ⥤ Cpx R :=
    subCpxDiagram F (canonTruncLEPred F) (canonTruncLEPred_closed F) (canonTruncLEPred_mono F)
  have hnat_aux : ∀ {m n : ℕ} (h : m ≤ n),
      seqMap Q step h ≫ q n = q m ≫
        subCpxMono F (canonTruncLEPred_closed F m) (canonTruncLEPred_closed F n)
          (canonTruncLEPred_mono F h) := by
    intro m n h
    induction n with
    | zero =>
      have hm : m = 0 := Nat.le_zero.mp h
      subst hm
      simp only [seqMap, eqToHom_refl, Category.id_comp]
      have hid : subCpxMono F (canonTruncLEPred_closed F 0) (canonTruncLEPred_closed F 0)
          (canonTruncLEPred_mono F le_rfl) = 𝟙 (T 0) := by
        apply HomologicalComplex.hom_ext; intro k; ext ⟨x, hx⟩; rfl
      rw [hid, Category.comp_id]
    | succ n ih =>
      by_cases hmn : m ≤ n
      · calc seqMap Q step h ≫ q (n + 1)
            = seqMap Q step hmn ≫ step n ≫ q (n + 1) := by
                simp only [seqMap, dif_pos hmn, Category.assoc]
          _ = (seqMap Q step hmn ≫ q n) ≫ incl n := by rw [hstep n]; exact (Category.assoc _ _ _).symm
          _ = q m ≫ subCpxMono F (canonTruncLEPred_closed F m) (canonTruncLEPred_closed F n)
                (canonTruncLEPred_mono F hmn) ≫ incl n := by rw [ih hmn, Category.assoc]
          _ = q m ≫ subCpxMono F (canonTruncLEPred_closed F m) (canonTruncLEPred_closed F (n + 1))
                (canonTruncLEPred_mono F h) := by
                congr 1
      · have hm : m = n + 1 := by omega
        subst hm
        simp only [seqMap, dif_neg hmn, eqToHom_refl, Category.id_comp]
        have hid : subCpxMono F (canonTruncLEPred_closed F (n + 1)) (canonTruncLEPred_closed F (n + 1))
            (canonTruncLEPred_mono F le_rfl) = 𝟙 (T (n + 1)) := by
          apply HomologicalComplex.hom_ext; intro k; ext ⟨x, hx⟩; rfl
        rw [hid, Category.comp_id]
  let α : D_Q ⟶ D_T :=
    { app := fun n => q n.down
      naturality := fun m n h => hnat_aux (ULift.up_le.mp (leOfHom h)) }
  have eF : colimit D_T ≅ F :=
    subCpxColimitIso F (canonTruncLEPred F) (canonTruncLEPred_closed F) (canonTruncLEPred_mono F)
      (fun k => ⟨(k + 1).toNat, fun n hn => by dsimp [canonTruncLEPred]; rw [if_pos (by omega)]⟩)
  refine ⟨colimit D_Q, colimMap α ≫ eF.hom, ?_, ?_⟩
  · exact isKFlat_colimit D_Q (fun n => resCpx_isKFlat (T n.down) (n.down : ℤ))
  · have hqcol : QuasiIso (colimMap α) :=
      quasiIso_colimMap α (fun n => resMap_quasiIso (T n.down) (n.down : ℤ) (hTb n.down))
    exact quasiIso_comp (colimMap α) eF.hom

/-! ### Section 5: Main theorem via trivial square-zero extensions -/

lemma main_proof (F : Cpx R)
    (hF : ∀ (A : Type u) [CommRing A] [Algebra R A]
      [GradedObject.HasTensor F.X (algebraComplex R A).X],
      IsLeftAcyclicForTensor R F (algebraComplex R A)) :
    IsKFlat R F := by
  obtain ⟨Q, q, hQflat, hqqiso⟩ := exists_kFlat_resolution F
  -- Step 1: For every R-algebra A, `q ⊗ 𝟙 (algebraComplex R A)` is a quasi-iso.
  have hAlg : ∀ (A : Type u) [CommRing A] [Algebra R A],
      QuasiIso (q ⊗ₘ 𝟙 (algebraComplex R A)) := by
    intro A _ _
    obtain ⟨P, p, hPflat, hpqiso⟩ := exists_kFlat_resolution (algebraComplex R A)
    have h1 : QuasiIso (𝟙 F ⊗ₘ p) := hF A P hPflat p hpqiso
    have h2 : QuasiIso (𝟙 Q ⊗ₘ p) := quasiIso_tensorLeft_of_isKFlat hQflat p hpqiso
    have h3 : QuasiIso (q ⊗ₘ 𝟙 P) := quasiIso_tensorRight_of_isKFlat hPflat q hqqiso
    have hcomp1 : (q ⊗ₘ 𝟙 P) ≫ (𝟙 F ⊗ₘ p) = (𝟙 Q ⊗ₘ p) ≫ (q ⊗ₘ 𝟙 (algebraComplex R A)) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
    have hcomp_qiso : QuasiIso ((𝟙 Q ⊗ₘ p) ≫ (q ⊗ₘ 𝟙 (algebraComplex R A))) := by
      rw [← hcomp1]
      exact quasiIso_comp (q ⊗ₘ 𝟙 P) (𝟙 F ⊗ₘ p)
    exact quasiIso_of_comp_left (𝟙 Q ⊗ₘ p) (q ⊗ₘ 𝟙 (algebraComplex R A))
  -- Step 2: For every R-module M, `q ⊗ 𝟙 (single 0 M)` is a quasi-iso via `TrivSqZeroExt R M`.
  have hSingle0 : ∀ (M : Mod R),
      QuasiIso (q ⊗ₘ 𝟙 ((CochainComplex.singleFunctor (Mod R) 0).obj M)) := by
    intro M
    let : Module Rᵐᵒᵖ M :=
      { smul := fun r m => r.unop • m
        one_smul := one_smul R
        mul_smul := fun r s m => by
          change (r * s).unop • m = r.unop • s.unop • m
          rw [MulOpposite.unop_mul, mul_comm, mul_smul]
        smul_zero := fun r => smul_zero r.unop
        smul_add := fun r => smul_add r.unop
        add_smul := fun r s => add_smul r.unop s.unop
        zero_smul := zero_smul R }
    have : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
    let A := TrivSqZeroExt R M
    have : QuasiIso (q ⊗ₘ 𝟙 (algebraComplex R A)) := hAlg A
    let iM : M ⟶ ModuleCat.of R A := ModuleCat.ofHom (TrivSqZeroExt.inrHom R M)
    let rM : ModuleCat.of R A ⟶ M := ModuleCat.ofHom (TrivSqZeroExt.sndHom R M)
    have hir : iM ≫ rM = 𝟙 M := by ext x; rfl
    let Si : (CochainComplex.singleFunctor (Mod R) 0).obj M ⟶ algebraComplex R A :=
      (CochainComplex.singleFunctor (Mod R) 0).map iM
    let Sr : algebraComplex R A ⟶ (CochainComplex.singleFunctor (Mod R) 0).obj M :=
      (CochainComplex.singleFunctor (Mod R) 0).map rM
    have hSir : Si ≫ Sr = 𝟙 _ := by
      dsimp only [Si, Sr, algebraComplex]; rw [← CategoryTheory.Functor.map_comp, hir, CategoryTheory.Functor.map_id]
    have hret : RetractArrow (q ⊗ₘ 𝟙 ((CochainComplex.singleFunctor (Mod R) 0).obj M))
        (q ⊗ₘ 𝟙 (algebraComplex R A)) :=
      { i := Arrow.homMk (𝟙 Q ⊗ₘ Si) (𝟙 F ⊗ₘ Si) (by
          dsimp only [Arrow.mk_hom]
          rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp])
        r := Arrow.homMk (𝟙 Q ⊗ₘ Sr) (𝟙 F ⊗ₘ Sr) (by
          dsimp only [Arrow.mk_hom]
          rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp])
        retract := by
          apply Arrow.hom_ext
          · change (𝟙 Q ⊗ₘ Si) ≫ (𝟙 Q ⊗ₘ Sr) = 𝟙 _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hSir,
              MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
          · change (𝟙 F ⊗ₘ Si) ≫ (𝟙 F ⊗ₘ Sr) = 𝟙 _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hSir,
              MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight] }
    exact quasiIso_of_retractArrow hret
  let K := CochainComplex.mappingCone q
  have hCone : ∀ C : Cpx R, QuasiIso (q ⊗ₘ 𝟙 C) ↔ (K ⊗ C).Acyclic := fun C => by
    rw [quasiIso_of_iso_square (q ⊗ₘ 𝟙 C) (𝟙 C ⊗ₘ q) (tensorFlipIso Q C) (tensorFlipIso F C)
      (tensorFlipIso_hom_naturality q (𝟙 C)).symm, quasiIso_iff_acyclic_mappingCone]
    exact ⟨fun h => acyclic_of_iso ((tensorMappingConeIso C q).symm ≪≫ tensorFlipIso C K) h,
      fun h => acyclic_of_iso (tensorFlipIso K C ≪≫ tensorMappingConeIso C q) h⟩
  have hKSingle : ∀ (d : ℤ) (M : Mod R),
      (K ⊗ (CochainComplex.singleFunctor (Mod R) d).obj M).Acyclic := fun d M => by
    have h0 : (K ⊗ (CochainComplex.singleFunctor (Mod R) 0).obj M).Acyclic :=
      (hCone _).mp (hSingle0 M)
    exact acyclic_of_iso
      ((tensorShift₂Iso K _ (-d)).symm ≪≫ (Iso.refl K ⊗ᵢ (singleShiftIso M d).symm))
      (acyclic_shift h0 (-d))
  intro C _ hC
  have hqC : QuasiIso (q ⊗ₘ 𝟙 C) := (hCone C).mpr (acyclic_tensorRight_of_all K hKSingle C)
  intro n
  exact (exactAt_iff_of_quasiIsoAt (q ⊗ₘ 𝟙 C) n).mp (hQflat C hC n)

end

end MO490726

theorem OMA.solution : type_of% @OMA.S_mo_490726.main := by
  intro R _ F hF
  exact MO490726.main_proof F hF
