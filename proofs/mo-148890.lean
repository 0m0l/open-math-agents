import OMAStatements.S_mo_148890

open OMA.S_mo_148890

namespace OMA.P_mo_148890

open CategoryTheory Limits

universe u

lemma qis_f {S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ)} (hS : S.ShortExact)
    (h3 : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have z1 := (S.X₃.exactAt_iff_isZero_homology (n - 1)).mp (h3 (n - 1))
  have z2 := (S.X₃.exactAt_iff_isZero_homology n).mp (h3 n)
  have hm : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n - 1) n (by simp)).mono_g (z1.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f (z2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma qis_g {S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ)} (hS : S.ShortExact)
    (h1 : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have z1 := (S.X₁.exactAt_iff_isZero_homology n).mp (h1 n)
  have z2 := (S.X₁.exactAt_iff_isZero_homology (n + 1)).mp (h1 (n + 1))
  have hm : Mono (HomologicalComplex.homologyMap S.g n) :=
    (hS.homology_exact₂ n).mono_g (z1.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.g n) :=
    (hS.homology_exact₃ n (n + 1) (by simp)).epi_f (z2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma h10 : (ComplexShape.up ℤ).Rel (-1) 0 := by simp

lemma hne : (-1 : ℤ) ≠ 0 := by decide

lemma acyc_dbl (X : AddCommGrpCat.{u}) : (HomologicalComplex.double (𝟙 X) h10).Acyclic := by
  intro k
  by_cases hk1 : k = -1
  · subst hk1
    rw [HomologicalComplex.exactAt_iff' _ (-2) (-1) 0
      ((ComplexShape.up ℤ).prev_eq' (by simp)) ((ComplexShape.up ℤ).next_eq' h10)]
    rw [ShortComplex.exact_iff_mono _
      (HomologicalComplex.double_d_eq_zero₀ (𝟙 X) h10 (-2) (-1) (by decide))]
    show Mono ((HomologicalComplex.double (𝟙 X) h10).d (-1) 0)
    rw [HomologicalComplex.double_d (𝟙 X) h10 hne]
    infer_instance
  · by_cases hk0 : k = 0
    · subst hk0
      rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1
        ((ComplexShape.up ℤ).prev_eq' h10) ((ComplexShape.up ℤ).next_eq' (by simp))]
      rw [ShortComplex.exact_iff_epi _
        (HomologicalComplex.double_d_eq_zero₀ (𝟙 X) h10 0 1 hne.symm)]
      show Epi ((HomologicalComplex.double (𝟙 X) h10).d (-1) 0)
      rw [HomologicalComplex.double_d (𝟙 X) h10 hne]
      infer_instance
    · exact HomologicalComplex.ExactAt.of_isZero
        (HomologicalComplex.isZero_double_X (𝟙 X) h10 k hk1 hk0)

noncomputable def Eh (X : AddCommGrpCat.{u}) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of ((CharacterModule X) → ULift.{u} (AddCircle (1 : ℚ)))

noncomputable instance (X : AddCommGrpCat.{u}) : DivisibleBy (Eh X) ℤ := by
  unfold Eh
  infer_instance

noncomputable def ιE (X : AddCommGrpCat.{u}) : X ⟶ Eh X :=
  AddCommGrpCat.ofHom ⟨⟨fun a i ↦ ULift.up (i a), by aesop⟩, by aesop⟩

instance (X : AddCommGrpCat.{u}) : Mono (ιE X) :=
  (AddCommGrpCat.mono_iff_injective _).mpr <| (injective_iff_map_eq_zero _).mpr
    fun _ h0 ↦ CharacterModule.eq_zero_of_character_apply (congr_arg ULift.down <| congr_fun h0 ·)

lemma mono_of_isZero_src {X Y : AddCommGrpCat.{u}} (h : IsZero X) (f : X ⟶ Y) : Mono f :=
  ⟨fun _ _ _ => h.eq_of_tgt _ _⟩

lemma epi_of_isZero_tgt {X Y : AddCommGrpCat.{u}} (h : IsZero Y) (f : X ⟶ Y) : Epi f :=
  ⟨fun _ _ _ => h.eq_of_src _ _⟩


section
variable (M : CochainComplex AddCommGrpCat.{u} ℤ)

noncomputable abbrev D1 := HomologicalComplex.double (𝟙 (M.X (-1))) h10
noncomputable abbrev D2 := HomologicalComplex.double (𝟙 (Eh (M.X (-1)))) h10

noncomputable def u1 : D1 M ⟶ M :=
  HomologicalComplex.mkHomFromDouble h10 hne (𝟙 _) (M.d (-1) 0) (by simp)
    (fun _ _ => M.d_comp_d _ _ _)

noncomputable def u2 : D1 M ⟶ D2 M :=
  HomologicalComplex.mkHomFromDouble h10 hne
    (ιE _ ≫ (HomologicalComplex.doubleXIso₀ _ h10).inv)
    (ιE _ ≫ (HomologicalComplex.doubleXIso₁ _ h10 hne).inv)
    (by simp [HomologicalComplex.double_d _ _ hne])
    (fun k _ => by simp [HomologicalComplex.double_d_eq_zero₀ _ h10 0 k hne.symm])

lemma u2_mono : Mono (u2 M) := by
  apply HomologicalComplex.mono_of_mono_f
  intro k
  by_cases hk1 : k = -1
  · subst hk1
    simp only [u2, HomologicalComplex.mkHomFromDouble_f₀]
    infer_instance
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [u2, HomologicalComplex.mkHomFromDouble_f₁]
      infer_instance
    · exact mono_of_isZero_src (HomologicalComplex.isZero_double_X _ h10 k hk1 hk0) _

lemma sq : CategoryTheory.IsPushout (u1 M) (u2 M) (pushout.inl (u1 M) (u2 M))
    (pushout.inr (u1 M) (u2 M)) :=
  CategoryTheory.IsPushout.of_hasPushout _ _

lemma sesI : (sq M).shortComplex.ShortExact := by
  refine ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (sq M).isColimitCokernelCofork) ?_
    (sq M).epi_shortComplex_g
  have hfac : (sq M).shortComplex.f ≫ (-biprod.snd) = u2 M := by
    simp [CommSq.shortComplex]
  have hm : Mono ((sq M).shortComplex.f ≫ (-biprod.snd)) := by
    rw [hfac]; exact u2_mono M
  exact mono_of_mono _ (-biprod.snd)

lemma qis_a : QuasiIso (pushout.inl (u1 M) (u2 M)) := by
  have h1 : QuasiIso (sq M).shortComplex.g := qis_g (sesI M) (acyc_dbl _)
  have h2 : QuasiIso (biprod.inl : M ⟶ M ⊞ D2 M) :=
    qis_f (ShortComplex.Splitting.ofHasBinaryBiproduct M (D2 M)).shortExact (acyc_dbl _)
  have : pushout.inl (u1 M) (u2 M) = biprod.inl ≫ (sq M).shortComplex.g :=
    (biprod.inl_desc _ _).symm
  rw [this]
  exact quasiIso_comp (hφ := h2) (hφ' := h1) _ _

end

noncomputable def toDbl {K : CochainComplex AddCommGrpCat.{u} ℤ} {B : AddCommGrpCat.{u}}
    (a : K.X (-1) ⟶ B) (b : K.X 0 ⟶ B) (hab : K.d (-1) 0 ≫ b = a)
    (ha : K.d (-2) (-1) ≫ a = 0) : K ⟶ HomologicalComplex.double (𝟙 B) h10 where
  f k := if h1 : k = -1 then (K.XIsoOfEq h1).hom ≫ a ≫
      (HomologicalComplex.doubleXIso₀ (𝟙 B) h10).inv ≫ eqToHom (by rw [h1])
    else if h0 : k = 0 then (K.XIsoOfEq h0).hom ≫ b ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 B) h10 hne).inv ≫ eqToHom (by rw [h0])
    else 0
  comm' i j hij := by
    have hj : j = i + 1 := hij.symm
    subst hj
    by_cases h2 : i = -2
    · subst h2
      have ha' : ∀ (Z : AddCommGrpCat.{u}) (h : B ⟶ Z), K.d (-2) (-1) ≫ a ≫ h = 0 := by
        intro Z h; rw [← Category.assoc, ha, zero_comp]
      simp [ha']
    · by_cases h1 : i = -1
      · subst h1
        simp [HomologicalComplex.double_d _ h10 hne, ← hab]
      · by_cases h0 : i = 0
        · subst h0
          simp [HomologicalComplex.double_d_eq_zero₀ _ h10 0 1 hne.symm]
        · have e1 : i + 1 ≠ -1 := by omega
          have e2 : i + 1 ≠ 0 := by omega
          simp [h1, h0, e1, e2]

lemma toDbl_f1 {K : CochainComplex AddCommGrpCat.{u} ℤ} {B : AddCommGrpCat.{u}}
    (a : K.X (-1) ⟶ B) (b : K.X 0 ⟶ B) (hab : K.d (-1) 0 ≫ b = a)
    (ha : K.d (-2) (-1) ≫ a = 0) :
    (toDbl a b hab ha).f (-1) = a ≫ (HomologicalComplex.doubleXIso₀ (𝟙 B) h10).inv := by
  simp [toDbl]

lemma toDbl_f0 {K : CochainComplex AddCommGrpCat.{u} ℤ} {B : AddCommGrpCat.{u}}
    (a : K.X (-1) ⟶ B) (b : K.X 0 ⟶ B) (hab : K.d (-1) 0 ≫ b = a)
    (ha : K.d (-2) (-1) ≫ a = 0) :
    (toDbl a b hab ha).f 0 = b ≫ (HomologicalComplex.doubleXIso₁ (𝟙 B) h10 hne).inv := by
  simp [toDbl]

lemma key2 (K : CochainComplex AddCommGrpCat.{u} ℤ) [Injective (image (K.d (-1) 0))] :
    ∃ N : CochainComplex AddCommGrpCat.{u} ℤ, N.d (-1) 0 = 0 ∧
      ∃ b : N ⟶ K, QuasiIso b := by
  let dI := K.d (-1) 0
  let r : K.X 0 ⟶ image dI := Injective.factorThru (𝟙 _) (image.ι dI)
  have hr : image.ι dI ≫ r = 𝟙 _ := Injective.comp_factorThru _ _
  have hab : dI ≫ r = factorThruImage dI := by
    calc dI ≫ r = (factorThruImage dI ≫ image.ι dI) ≫ r := by rw [image.fac]
      _ = factorThruImage dI := by rw [Category.assoc, hr, Category.comp_id]
  have ha : K.d (-2) (-1) ≫ factorThruImage dI = 0 := by
    rw [← cancel_mono (image.ι dI), Category.assoc, image.fac, zero_comp]
    exact K.d_comp_d _ _ _
  let φ := toDbl (factorThruImage dI) r hab ha
  have hepi : Epi φ := by
    apply HomologicalComplex.epi_of_epi_f
    intro k
    by_cases hk1 : k = -1
    · subst hk1
      rw [toDbl_f1]
      infer_instance
    · by_cases hk0 : k = 0
      · subst hk0
        rw [toDbl_f0]
        have : IsSplitEpi r := IsSplitEpi.mk' ⟨image.ι dI, hr⟩
        infer_instance
      · exact epi_of_isZero_tgt (HomologicalComplex.isZero_double_X _ h10 k hk1 hk0) _
  let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (kernelIsKernel φ)) inferInstance hepi
  refine ⟨kernel φ, ?_, kernel.ι φ, qis_f hS (acyc_dbl _)⟩
  have m0 : Mono ((kernel.ι φ).f 0) := inferInstance
  rw [← cancel_mono ((kernel.ι φ).f 0), zero_comp, ← HomologicalComplex.Hom.comm]
  have hk : (kernel.ι φ).f (-1) ≫ φ.f (-1) = 0 := by
    rw [← HomologicalComplex.comp_f, kernel.condition, HomologicalComplex.zero_f]
  rw [toDbl_f1, ← Category.assoc] at hk
  have hk2 : (kernel.ι φ).f (-1) ≫ factorThruImage dI = 0 := by
    rw [← cancel_mono (HomologicalComplex.doubleXIso₀ (𝟙 (image dI)) h10).inv, hk, zero_comp]
  change (kernel.ι φ).f (-1) ≫ dI = 0
  calc (kernel.ι φ).f (-1) ≫ dI = (kernel.ι φ).f (-1) ≫ (factorThruImage dI ≫ image.ι dI) := by
        rw [image.fac]
    _ = 0 := by rw [← Category.assoc, hk2, zero_comp]

lemma inj_img (M : CochainComplex AddCommGrpCat.{u} ℤ) :
    Injective (image ((pushout (u1 M) (u2 M)).d (-1) 0)) := by
  let dI := (pushout (u1 M) (u2 M)).d (-1) 0
  have hpo := (sq M).map (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) (-1))
  have h1 : Epi ((HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) (-1)).map
      (u1 M)) := by
    change Epi ((u1 M).f (-1))
    simp only [u1, HomologicalComplex.mkHomFromDouble_f₀]
    infer_instance
  have h2 : Epi ((pushout.inr (u1 M) (u2 M)).f (-1)) :=
    PushoutCocone.epi_inr_of_is_pushout_of_epi hpo.isColimit
  let B : AddCommGrpCat.{u} := image dI
  let g : Eh (M.X (-1)) ⟶ B :=
    (HomologicalComplex.doubleXIso₀ _ h10).inv ≫ (pushout.inr (u1 M) (u2 M)).f (-1) ≫
      factorThruImage dI
  have hg : Epi g := by
    dsimp only [g]
    infer_instance
  have hs : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).mp hg
  letI : DivisibleBy B ℤ :=
    Function.Surjective.divisibleBy (⇑g) hs (fun x n => map_zsmul g.hom n x)
  exact AddCommGrpCat.injective_of_divisible B

lemma key (M : CochainComplex AddCommGrpCat.{u} ℤ) :
    ∃ N : CochainComplex AddCommGrpCat.{u} ℤ, N.d (-1) 0 = 0 ∧
      ∃ (I : CochainComplex AddCommGrpCat.{u} ℤ) (a : M ⟶ I) (b : N ⟶ I),
        QuasiIso a ∧ QuasiIso b := by
  have := inj_img M
  obtain ⟨N, hN, b, hb⟩ := key2 (pushout (u1 M) (u2 M))
  exact ⟨N, hN, _, pushout.inl (u1 M) (u2 M), b, qis_a M, hb⟩

theorem sol : type_of% @OMA.S_mo_148890.main.{u} := by
  intro M
  obtain ⟨N, hN, I, a, b, ha, hb⟩ := OMA.P_mo_148890.key M
  refine ⟨CategoryTheory.Discrete PUnit.{u+1}, inferInstance, ?_⟩
  intro W WJ lim
  have hInit : CategoryTheory.Limits.IsInitial (⟨⟨⟩⟩ : CategoryTheory.Discrete PUnit.{u+1}) :=
    CategoryTheory.Limits.IsInitial.ofUniqueHom
      (fun Y => CategoryTheory.Discrete.eqToHom (Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _)
  have hinv : WJ.IsInvertedBy (lim ⋙ W.Q) := by
    intro F G f hf
    have hW : W (lim.map f) := by
      have := CategoryTheory.Limits.isIso_π_of_isInitial hInit F
      have := CategoryTheory.Limits.isIso_π_of_isInitial hInit G
      have hq : QuasiIso (f.app ⟨⟨⟩⟩) := hf _
      have e : lim.map f = CategoryTheory.Limits.limit.π F ⟨⟨⟩⟩ ≫ f.app ⟨⟨⟩⟩ ≫
          CategoryTheory.inv (CategoryTheory.Limits.limit.π G ⟨⟨⟩⟩) := by
        rw [← CategoryTheory.cancel_mono (CategoryTheory.Limits.limit.π G ⟨⟨⟩⟩)]
        simp [lim]
      change QuasiIso (lim.map f)
      rw [e]
      infer_instance
    exact CategoryTheory.Localization.inverts W.Q W _ hW
  refine ⟨(CategoryTheory.Functor.const _).obj N, fun _ => hN,
    CategoryTheory.Localization.lift (lim ⋙ W.Q) hinv WJ.Q,
    (CategoryTheory.Localization.fac (lim ⋙ W.Q) hinv WJ.Q).inv, inferInstance, ⟨?_⟩⟩
  have := CategoryTheory.Limits.isIso_π_of_isInitial hInit
    ((CategoryTheory.Functor.const (CategoryTheory.Discrete PUnit.{u+1})).obj N)
  exact CategoryTheory.Localization.isoOfHom W.Q W a ha ≪≫
    (CategoryTheory.Localization.isoOfHom W.Q W b hb).symm ≪≫
    (W.Q.mapIso (CategoryTheory.asIso (CategoryTheory.Limits.limit.π
      ((CategoryTheory.Functor.const (CategoryTheory.Discrete PUnit.{u+1})).obj N) ⟨⟨⟩⟩))).symm ≪≫
    ((CategoryTheory.Localization.fac (lim ⋙ W.Q) hinv WJ.Q).app _).symm

end OMA.P_mo_148890

theorem OMA.solution : type_of% @OMA.S_mo_148890.main := OMA.P_mo_148890.sol
