import OMAStatements.S_mo_349737

open OMA.S_mo_349737

namespace OMA.P_mo_349737

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

section Helpers

variable {X U : Scheme.{u}} [IsIntegral U] [IsIntegral X] (i : U ⟶ X) [IsOpenImmersion i]

noncomputable def functionFieldIso : X.functionField ≅ U.functionField :=
  X.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion i).symm) ≪≫
    asIso (i.stalkMap (genericPoint U))

lemma SpecMap_functionFieldIso_fromSpecStalk :
    Spec.map (functionFieldIso i).hom ≫ X.fromSpecStalk (genericPoint X) =
      U.fromSpecStalk (genericPoint U) ≫ i := by
  simp only [functionFieldIso, Iso.trans_hom, asIso_hom, Spec.map_comp, Category.assoc]
  have h : (X.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion i).symm)).hom =
      X.presheaf.stalkSpecializes
        (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion i)).specializes := rfl
  rw [h, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

noncomputable def stalkToFunctionField (x : X) : X.presheaf.stalk x ⟶ U.functionField :=
  X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) ≫ (functionFieldIso i).hom

lemma SpecMap_stalkToFunctionField_fromSpecStalk (x : X) :
    Spec.map (stalkToFunctionField i x) ≫ X.fromSpecStalk x =
      U.fromSpecStalk (genericPoint U) ≫ i := by
  simp only [stalkToFunctionField, Spec.map_comp, Category.assoc]
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, SpecMap_functionFieldIso_fromSpecStalk]

lemma stalkToFunctionField_injective (x : X) :
    Function.Injective (stalkToFunctionField i x).hom := by
  have h1 : Function.Injective
      (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom :=
    IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  have h2 : Function.Injective (functionFieldIso i).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (functionFieldIso i).hom).1
  exact h2.comp h1

lemma isIntegrallyClosed_stalk (hX : HaveNormalAffineRings X) (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  let V : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange (X.affineCover.f _)
  have hxV : x ∈ V := X.affineCover.covers x
  have hne : Nonempty V := ⟨⟨x, hxV⟩⟩
  haveI : IsIntegrallyClosed Γ(X, V) := hX V hV hne
  let M := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
  haveI := hV.isLocalization_stalk ⟨x, hxV⟩
  exact isIntegrallyClosed_of_isLocalization (X.presheaf.stalk x) M
    (Ideal.primeCompl_le_nonZeroDivisors _)

noncomputable def ringEquivRange {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Injective f) : A ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

noncomputable def stalkLocalSubring (x : X) : LocalSubring (U.functionField : Type u) where
  toSubring := (stalkToFunctionField i x).hom.range
  isLocalRing :=
    (ringEquivRange (stalkToFunctionField i x).hom
      (stalkToFunctionField_injective i x)).isLocalRing

lemma isIntegrallyClosedIn_stalkLocalSubring (hX : HaveNormalAffineRings X) (x : X) :
    IsIntegrallyClosedIn (stalkLocalSubring i x).toSubring (U.functionField : Type u) := by
  rw [Subring.isIntegrallyClosedIn_iff]
  intro z hz
  have : IsIntegrallyClosed (X.presheaf.stalk x) := isIntegrallyClosed_stalk hX x
  let e : X.functionField ≃+* U.functionField :=
    RingEquiv.ofBijective (functionFieldIso i).hom.hom
      (ConcreteCategory.bijective_of_isIso (functionFieldIso i).hom)
  let z' : X.functionField := e.symm z
  have hz' : IsIntegral (X.presheaf.stalk x) z' := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    let φ : (stalkLocalSubring i x).toSubring ≃+* X.presheaf.stalk x :=
      (ringEquivRange (stalkToFunctionField i x).hom
        (stalkToFunctionField_injective i x)).symm
    refine ⟨p.map φ.toRingHom, hp_monic.map φ.toRingHom, ?_⟩
    have hcomp :
        (algebraMap (X.presheaf.stalk x) X.functionField).comp φ.toRingHom =
          e.symm.toRingHom.comp (stalkLocalSubring i x).toSubring.subtype := by
      ext ⟨y, hy⟩
      obtain ⟨a, ha⟩ := hy
      have hφ : φ ⟨y, ⟨a, ha⟩⟩ = a := by
        apply (ringEquivRange (stalkToFunctionField i x).hom
          (stalkToFunctionField_injective i x)).injective
        erw [RingEquiv.apply_symm_apply]
        exact Subtype.ext ha.symm
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hφ,
        Subring.coe_subtype]
      rw [← ha]
      exact (e.symm_apply_apply (algebraMap (X.presheaf.stalk x) X.functionField a)).symm
    rw [Polynomial.eval₂_map, hcomp]
    change Polynomial.eval₂ (e.symm.toRingHom.comp _) (e.symm.toRingHom z) p = 0
    rw [← Polynomial.hom_eval₂]
    change e.symm (Polynomial.eval₂ (algebraMap (stalkLocalSubring i x).toSubring U.functionField) z p) = 0
    rw [hp_eval, map_zero]
  have : IsIntegrallyClosedIn (X.presheaf.stalk x) X.functionField :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn X.functionField).mp inferInstance
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hz'
  refine ⟨a, ?_⟩
  change e (algebraMap (X.presheaf.stalk x) X.functionField a) = z
  rw [ha]
  exact e.apply_symm_apply z

lemma isDominant_of_isOpenImmersion_of_nonempty : IsDominant i := by
  refine ⟨?_⟩
  have hne : (Set.range i).Nonempty := Set.range_nonempty i
  exact i.isOpenEmbedding.isOpen_range.dense hne

end Helpers

section MainSteps

variable {S U X Y : Scheme.{u}} [IsAffine S] [Subsingleton S]
  [IsIntegral U] [IsIntegral X] [IsIntegral Y]
  (a : X ⟶ S) (b : Y ⟶ S) [IsProper a] [IsProper b]
  (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]

lemma stalkSubring_le_of_proper
    (hX : HaveNormalAffineRings X)
    (hab : i ≫ a = j ≫ b)
    (p : S ⟶ X) (q : S ⟶ Y)
    (hi_range : Set.range i = (Set.range p)ᶜ)
    (hj_range : Set.range j = (Set.range q)ᶜ)
    (s₀ : S) :
    (stalkLocalSubring j (q s₀)).toSubring ≤ (stalkLocalSubring i (p s₀)).toSubring := by
  haveI : IsIntegrallyClosedIn (stalkLocalSubring i (p s₀)).toSubring (U.functionField : Type u) :=
    isIntegrallyClosedIn_stalkLocalSubring i hX (p s₀)
  rw [LocalSubring.eq_iInf_of_isIntegrallyClosedIn (R := stalkLocalSubring i (p s₀))]
  refine le_iInf fun ⟨V, hRV⟩ ↦ ?_
  let K := (U.functionField : Type u)
  let hle : (stalkLocalSubring i (p s₀)).toSubring ≤ V.toSubring := hRV.1
  let eX : X.presheaf.stalk (p s₀) ≃+* (stalkLocalSubring i (p s₀)).toSubring :=
    ringEquivRange (stalkToFunctionField i (p s₀)).hom
      (stalkToFunctionField_injective i (p s₀))
  let φX_hom : X.presheaf.stalk (p s₀) →+* V :=
    (Subring.inclusion hle).comp eX.toRingHom
  have : IsLocalHom (Subring.inclusion hle) := hRV.2
  have : IsLocalHom eX.toRingHom := ⟨fun _ hu ↦ by simpa using hu.map eX.symm.toRingHom⟩
  have : IsLocalHom φX_hom := inferInstance
  let φX : X.presheaf.stalk (p s₀) ⟶ CommRingCat.of V := CommRingCat.ofHom φX_hom
  have hφX_comp : φX ≫ CommRingCat.ofHom (algebraMap V K) = stalkToFunctionField i (p s₀) := by
    ext z
    rfl
  let fX : Spec (CommRingCat.of V) ⟶ X := Spec.map φX ≫ X.fromSpecStalk (p s₀)
  have hfX_closed : fX (IsLocalRing.closedPoint V) = p s₀ := by
    change X.fromSpecStalk (p s₀) (PrimeSpectrum.comap φX_hom (IsLocalRing.closedPoint V)) = p s₀
    rw [IsLocalRing.comap_closedPoint φX_hom, X.fromSpecStalk_closedPoint]
  have hfX_K : Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ fX =
      U.fromSpecStalk (genericPoint U) ≫ i := by
    simp only [fX, ← Spec.map_comp_assoc, hφX_comp]
    exact SpecMap_stalkToFunctionField_fromSpecStalk i (p s₀)
  have hsq : CommSq (U.fromSpecStalk (genericPoint U) ≫ j)
      (Spec.map (CommRingCat.ofHom (algebraMap V K))) b (fX ≫ a) := ⟨by
    rw [Category.assoc, ← hab, ← Category.assoc, ← hfX_K, Category.assoc]
    rfl⟩
  let sq : ValuativeCommSq b := {
    R := V
    K := K
    i₁ := U.fromSpecStalk (genericPoint U) ≫ j
    i₂ := fX ≫ a
    commSq := hsq
  }
  have hValB : ValuativeCriterion b := by
    have hb : IsProper b := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hb
    exact hb.1.1.1
  obtain ⟨fY, hfY₁, hfY₂⟩ := (hValB sq).some.default
  dsimp [sq] at hfY₁ hfY₂
  have hfY_closed : fY (IsLocalRing.closedPoint V) = q s₀ := by
    by_contra hne
    have hmem : fY (IsLocalRing.closedPoint V) ∈ Set.range j := by
      rw [hj_range, Set.mem_compl_iff]
      rintro ⟨s, hs⟩
      exact hne (by rw [← hs, Subsingleton.elim s s₀])
    have hrange : Set.range fY ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      have hspec : z ⤳ IsLocalRing.closedPoint V := IsLocalRing.specializes_closedPoint z
      exact (hspec.map fY.continuous).mem_open j.isOpenEmbedding.isOpen_range hmem
    let fU : Spec (CommRingCat.of V) ⟶ U := IsOpenImmersion.lift j fY hrange
    have hfU : fU ≫ j = fY := IsOpenImmersion.lift_fac j fY hrange
    have hfU_K : Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ fU =
        U.fromSpecStalk (genericPoint U) := by
      rw [← cancel_mono j, Category.assoc, hfU, hfY₁]
    let fX' : Spec (CommRingCat.of V) ⟶ X := fU ≫ i
    have hsqA : CommSq (U.fromSpecStalk (genericPoint U) ≫ i)
        (Spec.map (CommRingCat.ofHom (algebraMap V K))) a (fX ≫ a) := ⟨by
      rw [← hfX_K, Category.assoc]
      rfl⟩
    let sqA : ValuativeCommSq a := {
      R := V
      K := K
      i₁ := U.fromSpecStalk (genericPoint U) ≫ i
      i₂ := fX ≫ a
      commSq := hsqA
    }
    have huniq : Subsingleton sqA.commSq.LiftStruct := IsSeparated.valuativeCriterion a sqA
    let l₁ : sqA.commSq.LiftStruct := ⟨fX, hfX_K, rfl⟩
    let l₂ : sqA.commSq.LiftStruct := ⟨fX',
      by dsimp [sqA, fX']; rw [← Category.assoc, hfU_K],
      by dsimp [sqA, fX']; rw [Category.assoc, hab, ← Category.assoc, hfU, hfY₂]⟩
    have hl : fX = fX' := congrArg CommSq.LiftStruct.l (Subsingleton.elim l₁ l₂)
    have hmemX : p s₀ ∈ Set.range i := by
      rw [← hfX_closed, hl]
      exact ⟨fU (IsLocalRing.closedPoint V), rfl⟩
    rw [hi_range, Set.mem_compl_iff] at hmemX
    exact hmemX ⟨s₀, rfl⟩
  let φY : Y.presheaf.stalk (q s₀) ⟶ CommRingCat.of V :=
    Y.presheaf.stalkSpecializes (Inseparable.of_eq hfY_closed).specializes ≫
      Scheme.stalkClosedPointTo fY
  have hSpecφY : Spec.map φY ≫ Y.fromSpecStalk (q s₀) = fY := by
    simp only [φY, Spec.map_comp, Category.assoc]
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hφY_comp : φY ≫ CommRingCat.ofHom (algebraMap V K) = stalkToFunctionField j (q s₀) := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk (q s₀))]
    rw [Spec.map_comp, Category.assoc, hSpecφY, hfY₁,
      SpecMap_stalkToFunctionField_fromSpecStalk j (q s₀)]
  rintro _ ⟨y, rfl⟩
  have : stalkToFunctionField j (q s₀) y = algebraMap V K (φY y) := by
    rw [← hφY_comp]
    rfl
  rw [this]
  exact (φY y).2

lemma exists_hom_extending
    (hX : HaveNormalAffineRings X) (hY : HaveNormalAffineRings Y)
    (hab : i ≫ a = j ≫ b)
    (p : S ⟶ X) (q : S ⟶ Y)
    (hi_range : Set.range i = (Set.range p)ᶜ)
    (hj_range : Set.range j = (Set.range q)ᶜ)
    (s₀ : S) :
    ∃ f : X ⟶ Y, f ≫ b = a ∧ i ≫ f = j := by
  have heq : (stalkLocalSubring i (p s₀)).toSubring = (stalkLocalSubring j (q s₀)).toSubring :=
    le_antisymm
      (stalkSubring_le_of_proper b a j i hY hab.symm q p hj_range hi_range s₀)
      (stalkSubring_le_of_proper a b i j hX hab p q hi_range hj_range s₀)
  let eX : X.presheaf.stalk (p s₀) ≃+* (stalkLocalSubring i (p s₀)).toSubring :=
    ringEquivRange (stalkToFunctionField i (p s₀)).hom
      (stalkToFunctionField_injective i (p s₀))
  let eY : Y.presheaf.stalk (q s₀) ≃+* (stalkLocalSubring j (q s₀)).toSubring :=
    ringEquivRange (stalkToFunctionField j (q s₀)).hom
      (stalkToFunctionField_injective j (q s₀))
  let eXY : (stalkLocalSubring j (q s₀)).toSubring ≃+* (stalkLocalSubring i (p s₀)).toSubring :=
    RingEquiv.subringCongr heq.symm
  let ψ : Y.presheaf.stalk (q s₀) ⟶ X.presheaf.stalk (p s₀) :=
    CommRingCat.ofHom ((eX.symm.trans (RingEquiv.refl _)).toRingHom.comp
      (eXY.toRingHom.comp eY.toRingHom))
  have hψ_comp : ψ ≫ stalkToFunctionField i (p s₀) = stalkToFunctionField j (q s₀) := by
    ext y
    change (stalkToFunctionField i (p s₀)).hom (eX.symm (eXY (eY y))) =
      (stalkToFunctionField j (q s₀)).hom y
    have h1 : (stalkToFunctionField i (p s₀)).hom (eX.symm (eXY (eY y))) = (eXY (eY y)).1 := by
      have := eX.apply_symm_apply (eXY (eY y))
      exact congrArg Subtype.val this
    rw [h1]
    rfl
  let φ : Spec (X.presheaf.stalk (p s₀)) ⟶ Y := Spec.map ψ ≫ Y.fromSpecStalk (q s₀)
  have hφ_K : Spec.map (stalkToFunctionField i (p s₀)) ≫ φ =
      U.fromSpecStalk (genericPoint U) ≫ j := by
    simp only [φ, ← Spec.map_comp_assoc, hψ_comp]
    exact SpecMap_stalkToFunctionField_fromSpecStalk j (q s₀)
  have hφ_S : φ ≫ b = X.fromSpecStalk (p s₀) ≫ a := by
    have hK : Spec.map (stalkToFunctionField i (p s₀)) ≫ (φ ≫ b) =
        Spec.map (stalkToFunctionField i (p s₀)) ≫ (X.fromSpecStalk (p s₀) ≫ a) := by
      rw [← Category.assoc, hφ_K, Category.assoc, ← hab, ← Category.assoc,
        ← SpecMap_stalkToFunctionField_fromSpecStalk i (p s₀), Category.assoc]
    have happ : (φ ≫ b).appTop ≫ (Spec.map (stalkToFunctionField i (p s₀))).appTop =
        (X.fromSpecStalk (p s₀) ≫ a).appTop ≫ (Spec.map (stalkToFunctionField i (p s₀))).appTop := by
      simpa only [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop hK
    have : Mono (stalkToFunctionField i (p s₀)) :=
      ConcreteCategory.mono_of_injective _ (stalkToFunctionField_injective i (p s₀))
    have hmono : Mono (Spec.map (stalkToFunctionField i (p s₀))).appTop := by
      have hsq := (Scheme.ΓSpecIso_naturality (stalkToFunctionField i (p s₀)))
      rw [← Iso.eq_comp_inv] at hsq
      rw [hsq]
      infer_instance
    have happ' : (φ ≫ b).appTop = (X.fromSpecStalk (p s₀) ≫ a).appTop :=
      (cancel_mono _).mp happ
    rw [← cancel_mono S.isoSpec.hom]
    simp only [Scheme.isoSpec, asIso_hom, Scheme.toSpecΓ_naturality, happ']
  obtain ⟨V, hx₀V, fV, hfV₁, hfV₂⟩ := spread_out_of_isGermInjective' a b φ hφ_S
  let 𝒰 : X.OpenCover := {
    I₀ := Bool
    X := fun c ↦ match c with | false => U | true => V.toScheme
    f := fun c ↦ match c with | false => i | true => V.ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ?_, fun c ↦ by cases c <;> infer_instance⟩
      by_cases hx : x = p s₀
      · refine ⟨true, ⟨x, hx ▸ hx₀V⟩, rfl⟩
      · have hmem : x ∈ Set.range i := by
          rw [hi_range, Set.mem_compl_iff]
          rintro ⟨s, hs⟩
          exact hx (by rw [← hs, Subsingleton.elim s s₀])
        obtain ⟨u, hu⟩ := hmem
        exact ⟨false, u, hu⟩
  }
  let g : ∀ c : Bool, 𝒰.X c ⟶ Y := fun c ↦ match c with | false => j | true => fV
  have hglue_ft : pullback.fst i V.ι ≫ j = pullback.snd i V.ι ≫ fV := by
    have : IsReduced (pullback i V.ι) := isReduced_of_isOpenImmersion (pullback.fst i V.ι)
    let η : Spec U.functionField ⟶ pullback i V.ι :=
      pullback.lift (U.fromSpecStalk (genericPoint U))
        (Spec.map (stalkToFunctionField i (p s₀)) ≫ V.fromSpecStalkOfMem (p s₀) hx₀V)
        (by
          rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
            SpecMap_stalkToFunctionField_fromSpecStalk])
    have : IsDominant η := by
      refine ⟨?_⟩
      change Dense (Set.range η)
      rw [dense_iff_inter_open]
      intro W hW hWne
      obtain ⟨w, hw⟩ := hWne
      let e := pullback.fst i V.ι
      have he_open : IsOpen (e '' W) := e.isOpenEmbedding.isOpenMap W hW
      have he_ne : (e '' W).Nonempty := ⟨e w, w, hw, rfl⟩
      have hgen : genericPoint U ∈ e '' W :=
        ((genericPoint_spec U).mem_open_set_iff he_open).mpr (by simpa using he_ne)
      obtain ⟨w', hw', hew'⟩ := hgen
      have hη_pt : e (η (IsLocalRing.closedPoint U.functionField)) = genericPoint U := by
        change (η ≫ pullback.fst i V.ι) (IsLocalRing.closedPoint U.functionField) = genericPoint U
        rw [pullback.lift_fst, U.fromSpecStalk_closedPoint]
      have hweq : η (IsLocalRing.closedPoint U.functionField) = w' :=
        e.isOpenEmbedding.injective (hη_pt.trans hew'.symm)
      exact ⟨w', hw', ⟨IsLocalRing.closedPoint U.functionField, hweq⟩⟩
    apply ext_of_isDominant_of_isSeparated b _ η
    · rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_snd,
        Category.assoc, ← hfV₁, hφ_K]
    · rw [Category.assoc, ← hab, Category.assoc, hfV₂, ← Category.assoc, ← Category.assoc,
        pullback.condition]
  have hglue : ∀ c₁ c₂ : Bool, pullback.fst (𝒰.f c₁) (𝒰.f c₂) ≫ g c₁ =
      pullback.snd (𝒰.f c₁) (𝒰.f c₂) ≫ g c₂ := by
    intro c₁ c₂
    cases c₁ <;> cases c₂
    · have : pullback.fst i i = pullback.snd i i := by
        rw [← cancel_mono i, pullback.condition]
      exact congrArg (· ≫ j) this
    · exact hglue_ft
    · have := congrArg ((pullbackSymmetry V.ι i).hom ≫ ·) hglue_ft.symm
      simpa only [Category.assoc, pullbackSymmetry_hom_comp_fst_assoc,
        pullbackSymmetry_hom_comp_snd_assoc] using this
    · have : pullback.fst V.ι V.ι = pullback.snd V.ι V.ι := by
        rw [← cancel_mono V.ι, pullback.condition]
      exact congrArg (· ≫ fV) this
  let f : X ⟶ Y := 𝒰.glueMorphisms g hglue
  refine ⟨f, ?_, ?_⟩
  · apply 𝒰.hom_ext
    intro c
    cases c
    · rw [← Category.assoc, 𝒰.ι_glueMorphisms]
      exact hab.symm
    · rw [← Category.assoc, 𝒰.ι_glueMorphisms]
      exact hfV₂
  · exact 𝒰.ι_glueMorphisms g hglue false

end MainSteps

end OMA.P_mo_349737

theorem OMA.solution : type_of% @OMA.S_mo_349737.main := by
  intro S U X Y _ _ _ _ _ _ a b _ _ hX hY i j _ _ hab p q hpa hqb hi_range hj_range
  open AlgebraicGeometry CategoryTheory OMA.P_mo_349737 in
  have : Nonempty S := Nonempty.map a inferInstance
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨f, hfb, hif⟩ := exists_hom_extending a b i j hX hY hab p q hi_range hj_range s₀
  obtain ⟨f', hf'a, hjf'⟩ := exists_hom_extending b a j i hY hX hab.symm q p hj_range hi_range s₀
  have : IsDominant i := isDominant_of_isOpenImmersion_of_nonempty i
  have : IsDominant j := isDominant_of_isOpenImmersion_of_nonempty j
  have hff' : f ≫ f' = 𝟙 X := by
    apply ext_of_isDominant_of_isSeparated a _ i
    · rw [← Category.assoc, hif, hjf', Category.comp_id]
    · rw [Category.assoc, hf'a, hfb, Category.id_comp]
  have hf'f : f' ≫ f = 𝟙 Y := by
    apply ext_of_isDominant_of_isSeparated b _ j
    · rw [← Category.assoc, hjf', hif, Category.comp_id]
    · rw [Category.assoc, hfb, hf'a, Category.id_comp]
  refine ⟨⟨f, f', hff', hf'f⟩, ⟨hfb, hif⟩, ?_⟩
  rintro iso ⟨hiso_b, hiso_i⟩
  apply Iso.ext
  apply ext_of_isDominant_of_isSeparated b _ i
  · exact hiso_i.trans hif.symm
  · exact hiso_b.trans hfb.symm
