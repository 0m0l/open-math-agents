import OMAReductions.R_mo_501788_R1

/-!
# Binary gluing for proper birational contractions with disjoint exceptional loci

We prove `OMA.R_mo_501788_R1.H2`: given proper birational morphisms `p : X ⟶ Y` and
`q : X ⟶ Z` of normal integral proper complex varieties over `Spec ℂ` with disjoint
exceptional loci `E_p` and `E_q`, we glue the open subschemes `U_Y = Y \ p(E_q)` and
`U_Z = Z \ q(E_p)` along their common open subscheme `U_{YZ} = X \ (E_p ∪ E_q)` via a
locally directed pushout (`WidePushoutShape Bool`). This produces a normal integral
proper complex variety `W` with proper birational morphisms `a : Y ⟶ W` and `b : Z ⟶ W`
forming a pushout square with `p` and `q`, satisfying the required exceptional-locus
identities and closed-immersion preservation.
-/

namespace MO501788H2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open OMA.S_mo_501788 OMA.R_mo_501788_R1

universe u

noncomputable section

/- ## General categorical and scheme-theoretic helpers -/

/-- Canonical isomorphism between equal open subschemes. -/
def opensIsoOfEq {X : Scheme.{u}} {U V : X.Opens} (h : U = V) : U.toScheme ≅ V.toScheme :=
  eqToIso (congrArg Scheme.Opens.toScheme h)

lemma opensIsoOfEq_hom_ι {X : Scheme.{u}} {U V : X.Opens} (h : U = V) :
    (opensIsoOfEq h).hom ≫ V.ι = U.ι := by
  subst h
  simp [opensIsoOfEq]

/-- Stalk maps of open immersions are isomorphisms. -/
lemma isIso_stalkMap_of_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : IsIso (f.stalkMap x) :=
  inferInstance

/-- An isomorphism on the restriction of `f` to an open `U` gives an isomorphism on any
smaller open `V ≤ U`. -/
lemma isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (hVU : V ≤ U) [IsIso (f ∣_ U)] : IsIso (f ∣_ V) := by
  have h1 : IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme)
      (inferInstance : IsIso (f ∣_ U)) (U.ι ⁻¹ᵁ V)
  have h2 : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
    exact hVU
  have h3 := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))).mp h1
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictEq f h2)).mp h3

/-- The union of all opens in `Y` over which `f : X ⟶ Y` restricts to an isomorphism. -/
def isoOpen {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Opens :=
  ⨆ (U : {U : Y.Opens // IsIso (f ∣_ U)}), U.1

/-- `f` restricts to an isomorphism over `isoOpen f`. -/
lemma isIso_restrict_isoOpen {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsIso (f ∣_ isoOpen f) := by
  let W := isoOpen f
  let cov : {U : Y.Opens // IsIso (f ∣_ U)} → W.toScheme.Opens :=
    fun U => W.ι ⁻¹ᵁ U.1
  have hsup : iSup cov = ⊤ := by
    apply Opens.ext
    ext ⟨y, hy⟩
    rw [Opens.coe_iSup, Opens.coe_top]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hy' : y ∈ (W : Set Y) := hy
    simp only [W, isoOpen, Opens.coe_iSup, Set.mem_iUnion] at hy'
    obtain ⟨U, hU⟩ := hy'
    exact Set.mem_iUnion.mpr ⟨U, hU⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    cov hsup fun U => ?_
  have hle : U.1 ≤ W := le_iSup (fun V : {V : Y.Opens // IsIso (f ∣_ V)} => V.1) U
  have himg : W.ι ''ᵁ cov U = U.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
    exact hle
  have h1 : IsIso (f ∣_ (W.ι ''ᵁ cov U)) := by
    rw [himg]; exact U.2
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictRestrict f W (cov U))).mpr h1

/-- Membership in `exceptionalLocus f` is equivalent to mapping outside `isoOpen f`. -/
lemma mem_exceptionalLocus_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    x ∈ exceptionalLocus f ↔ f x ∉ (isoOpen f : Set Y) := by
  simp only [exceptionalLocus, Set.mem_ofPred_eq, isoOpen, Opens.coe_iSup, Set.mem_iUnion,
    Subtype.exists, SetLike.mem_coe]
  exact not_congr ⟨fun ⟨U, h1, h2⟩ => ⟨U, h2, h1⟩, fun ⟨U, h2, h1⟩ => ⟨U, h1, h2⟩⟩

/-- The exceptional locus of any morphism is closed. -/
lemma isClosed_exceptionalLocus {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsClosed (exceptionalLocus f) := by
  have heq : exceptionalLocus f = (f ⁻¹' (isoOpen f : Set Y))ᶜ := by
    ext x; exact mem_exceptionalLocus_iff f x
  rw [heq]
  exact ((isoOpen f).2.preimage f.continuous).isClosed_compl

/-- If `i₁ : U₁ ⟶ W` and `i₂ : U₂ ⟶ W` are open immersions and `j₁ : V ⟶ U₁`,
`j₂ : V ⟶ U₂` satisfy `j₁ ≫ i₁ = j₂ ≫ i₂` with `IsOpenImmersion j₁` and
`Set.range (j₁ ≫ i₁) = Set.range i₁ ∩ Set.range i₂`, then they form a pullback square. -/
lemma isPullback_of_isOpenImmersion_range_eq_inter {V U₁ U₂ W : Scheme.{u}}
    (j₁ : V ⟶ U₁) (j₂ : V ⟶ U₂) (i₁ : U₁ ⟶ W) (i₂ : U₂ ⟶ W)
    [IsOpenImmersion i₁] [IsOpenImmersion i₂] [IsOpenImmersion j₁]
    (hw : j₁ ≫ i₁ = j₂ ≫ i₂)
    (hrange : Set.range (j₁ ≫ i₁) = Set.range i₁ ∩ Set.range i₂) :
    IsPullback j₁ j₂ i₁ i₂ := by
  have hsub (s : PullbackCone i₁ i₂) :
      Set.range (s.fst ≫ i₁) ⊆ Set.range (j₁ ≫ i₁) := by
    rintro _ ⟨t, rfl⟩
    rw [hrange]
    refine ⟨⟨s.fst t, rfl⟩, ⟨s.snd t, ?_⟩⟩
    change (s.snd ≫ i₂) t = (s.fst ≫ i₁) t
    rw [s.condition]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => IsOpenImmersion.lift (j₁ ≫ i₁) (s.fst ≫ i₁) (hsub s)) ?_ ?_ ?_⟩⟩
  · intro s
    rw [← cancel_mono i₁, Category.assoc]
    exact IsOpenImmersion.lift_fac (j₁ ≫ i₁) (s.fst ≫ i₁) (hsub s)
  · intro s
    rw [← cancel_mono i₂, Category.assoc, ← hw]
    exact (IsOpenImmersion.lift_fac (j₁ ≫ i₁) (s.fst ≫ i₁) (hsub s)).trans s.condition
  · intro s m hm₁ _
    rw [← cancel_mono j₁, hm₁, ← cancel_mono i₁, Category.assoc]
    exact (IsOpenImmersion.lift_fac (j₁ ≫ i₁) (s.fst ≫ i₁) (hsub s)).symm

/-- Pullback square criterion when `i : U ⟶ Y` and `j : V ⟶ W` are open immersions
and `f ⁻¹' Set.range j = Set.range i`. -/
lemma isPullback_of_preimage_range_eq {U V Y W : Scheme.{u}}
    (g : U ⟶ V) (i : U ⟶ Y) (j : V ⟶ W) (f : Y ⟶ W)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hw : g ≫ j = i ≫ f)
    (hpre : f ⁻¹' Set.range j = Set.range i) :
    IsPullback g i j f := by
  have hsub (s : PullbackCone j f) : Set.range s.snd ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    rw [← hpre]
    exact ⟨s.fst t, by
      change (s.fst ≫ j) t = (s.snd ≫ f) t
      exact congrArg (fun h : s.pt ⟶ W => h t) s.condition⟩
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => IsOpenImmersion.lift i s.snd (hsub s)) ?_ ?_ ?_⟩⟩
  · intro s
    rw [← cancel_mono j, Category.assoc, hw, ← Category.assoc,
      IsOpenImmersion.lift_fac i s.snd (hsub s), s.condition]
  · intro s
    exact IsOpenImmersion.lift_fac i s.snd (hsub s)
  · intro s m _ hm₂
    rw [← cancel_mono i, hm₂]
    exact (IsOpenImmersion.lift_fac i s.snd (hsub s)).symm

/-- A `Bool`-indexed open cover from two open sets whose union is `⊤`. -/
def openCoverOfTwoOpens {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤) :
    X.OpenCover where
  I₀ := Bool
  X b := Bool.rec U.toScheme V.toScheme b
  f b := Bool.rec U.ι V.ι b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => by cases b <;> infer_instance⟩
    have hx : x ∈ (U ⊔ V : X.Opens) := by rw [hUV]; trivial
    rcases hx with hU | hV
    · exact ⟨false, ⟨x, hU⟩, rfl⟩
    · exact ⟨true, ⟨x, hV⟩, rfl⟩

/-- Transport `IsIntegrallyClosed` across a ring equivalence between integral domains. -/
lemma isIntegrallyClosed_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed R] (e : R ≃+* S) :
    IsIntegrallyClosed S := by
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  let fK : FractionRing R ≃+* FractionRing S :=
    IsLocalization.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) e
      (MulEquivClass.map_nonZeroDivisors e)
  have hcomm : ∀ r : R, fK (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (e r) :=
    IsLocalization.ringEquivOfRingEquiv_eq _
  have hinv_comm : ∀ s : S, fK.symm (algebraMap S (FractionRing S) s) =
      algebraMap R (FractionRing R) (e.symm s) := by
    intro s
    apply fK.injective
    rw [fK.apply_symm_apply, hcomm, e.apply_symm_apply]
  have hx' : IsIntegral R (fK.symm x) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hx
    refine ⟨p.map e.symm.toRingHom, hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hhom : (algebraMap R (FractionRing R)).comp e.symm.toRingHom =
        fK.symm.toRingHom.comp (algebraMap S (FractionRing S)) := by
      ext s
      exact (hinv_comm s).symm
    rw [hhom]
    change Polynomial.eval₂ (fK.symm.toRingHom.comp (algebraMap S (FractionRing S)))
      (fK.symm.toRingHom x) p = 0
    rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp ‹IsIntegrallyClosed R› hx'
  refine ⟨e r, ?_⟩
  apply fK.symm.injective
  rw [hinv_comm, e.symm_apply_apply]
  exact hr

/-- If `IsPullback g₁ g₂ f₁ f₂` and `P` respects isomorphisms, then `P g₂` gives
`P (pullback.snd f₁ f₂)`. -/
lemma morphismProperty_pullback_snd_of_isPullback {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] {A B C D : Scheme.{u}} {g₁ : A ⟶ B} {g₂ : A ⟶ C}
    {f₁ : B ⟶ D} {f₂ : C ⟶ D} (hp : IsPullback g₁ g₂ f₁ f₂) (hg₂ : P g₂) :
    P (pullback.snd f₁ f₂) :=
  (MorphismProperty.arrow_mk_iso_iff P
    (Arrow.isoMk hp.isoPullback (Iso.refl C) (by simp))).mp hg₂

/-- If `IsPullback g₁ g₂ f₁ f₂` and `IsPullback h₁ h₂ f₁ f₂` and `P` respects isomorphisms,
then `P g₁` implies `P h₁`. -/
lemma morphismProperty_fst_of_isPullback {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] {A A' B C D : Scheme.{u}}
    {g₁ : A ⟶ B} {g₂ : A ⟶ C} {h₁ : A' ⟶ B} {h₂ : A' ⟶ C}
    {f₁ : B ⟶ D} {f₂ : C ⟶ D}
    (hp₁ : IsPullback g₁ g₂ f₁ f₂) (hp₂ : IsPullback h₁ h₂ f₁ f₂) (hg₁ : P g₁) :
    P h₁ := by
  let e : A ≅ A' := hp₁.isoPullback.trans hp₂.isoPullback.symm
  have he : e.hom ≫ h₁ = g₁ := by
    dsimp only [e]
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom]
    have hA : hp₂.isoPullback.inv ≫ h₁ = pullback.fst f₁ f₂ := by simp
    have hB : hp₁.isoPullback.hom ≫ pullback.fst f₁ f₂ = g₁ := by simp
    rw [hA, hB]
  exact (MorphismProperty.arrow_mk_iso_iff P
    (Arrow.isoMk e (Iso.refl B) (by simp [he]))).mp hg₁

/-- If `j : V ⟶ W` is an open immersion and `O : W.Opens` lies inside `j.opensRange`,
then `j ∣_ O` is an isomorphism. -/
lemma isIso_morphismRestrict_of_isOpenImmersion_le {V W : Scheme.{u}} (j : V ⟶ W)
    [IsOpenImmersion j] {O : W.Opens} (hO : O ≤ j.opensRange) : IsIso (j ∣_ O) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun ⟨w, hw⟩ => ?_⟩⟩
  obtain ⟨v, hv⟩ := hO hw
  let u : (j ⁻¹ᵁ O).toScheme := ⟨v, by change j v ∈ O; rwa [hv]⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change (j ∣_ O ≫ O.ι) u = w
  rw [morphismRestrict_ι]
  exact hv

/-- If `IsPullback g i j f` with `j : V ⟶ W` an open immersion and `O : W.Opens` satisfies
`O ≤ j.opensRange` and `IsIso (f ∣_ O)`, then `IsIso (g ∣_ (j ⁻¹ᵁ O))`. -/
lemma isIso_restrict_of_isPullback_open {U V Y W : Scheme.{u}}
    {g : U ⟶ V} {i : U ⟶ Y} {j : V ⟶ W} {f : Y ⟶ W}
    [IsOpenImmersion j] (hpb : IsPullback g i j f)
    {O : W.Opens} (hO : O ≤ j.opensRange) [IsIso (f ∣_ O)] :
    IsIso (g ∣_ (j ⁻¹ᵁ O)) := by
  have : IsIso (j ∣_ O) := isIso_morphismRestrict_of_isOpenImmersion_le j hO
  have hpb_left := isPullback_morphismRestrict g (j ⁻¹ᵁ O)
  have hpb_all : IsPullback (g ∣_ (j ⁻¹ᵁ O)) ((g ⁻¹ᵁ (j ⁻¹ᵁ O)).ι ≫ i) ((j ⁻¹ᵁ O).ι ≫ j) f :=
    hpb_left.paste_vert hpb
  have hpb_O := isPullback_morphismRestrict f O
  have hpb_all' : IsPullback ((g ∣_ (j ⁻¹ᵁ O)) ≫ (j ∣_ O)) ((g ⁻¹ᵁ (j ⁻¹ᵁ O)).ι ≫ i) O.ι f := by
    refine ⟨⟨by rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]; exact hpb_all.w⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s => hpb_all.lift (s.fst ≫ inv (j ∣_ O)) s.snd
          (by rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]; exact s.condition))
        ?_ ?_ ?_⟩⟩
    · intro s
      rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · intro s
      exact hpb_all.lift_snd _ _ _
    · intro s m hm1 hm2
      apply hpb_all.hom_ext
      · rw [IsPullback.lift_fst, ← cancel_mono (j ∣_ O), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, hm1]
      · rw [IsPullback.lift_snd, hm2]
  have hIsoComp : IsIso ((g ∣_ (j ⁻¹ᵁ O)) ≫ (j ∣_ O)) :=
    morphismProperty_fst_of_isPullback (P := MorphismProperty.isomorphisms Scheme)
      hpb_O hpb_all' inferInstance
  exact IsIso.of_isIso_comp_right (g ∣_ (j ⁻¹ᵁ O)) (j ∣_ O)

/-- For a proper birational morphism `f : X ⟶ Y` from an integral scheme `X`,
the generic point of `X` does not lie in `exceptionalLocus f`. -/
lemma genericPoint_notMem_exceptionalLocus {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X] [IsProper f] (hbir : birationalMorphism f) :
    genericPoint X ∉ exceptionalLocus f := by
  classical
  obtain ⟨e, he⟩ := hbir
  have hsrc_ne : (e.source : Set X).Nonempty := e.dense_source.nonempty
  have hη_src : genericPoint X ∈ e.source :=
    ((genericPoint_spec X).mem_open_set_iff e.source.isOpen).mpr (by simpa using hsrc_ne)
  let Z0 : Set X := (e.source : Set X)ᶜ
  have hZ0_closed : IsClosed Z0 := e.source.2.isClosed_compl
  have hfZ0_closed : IsClosed (f '' Z0) := f.isClosedMap Z0 hZ0_closed
  have hη_not_img : f (genericPoint X) ∉ f '' Z0 := by
    rintro ⟨z, hz, hfz⟩
    have hiso_η : IsIso (f.stalkMap (genericPoint X)) := by
      let ηs : e.source.toScheme := ⟨genericPoint X, hη_src⟩
      have h1 : IsIso ((e.source.ι ≫ f).stalkMap ηs) := by
        rw [he, Scheme.Hom.stalkMap_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _
          (isIso_stalkMap_of_openImmersion e.target.ι (e.iso.hom ηs))
          (isIso_stalkMap_of_openImmersion e.iso.hom ηs)
      rw [Scheme.Hom.stalkMap_comp] at h1
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
        (isIso_stalkMap_of_openImmersion e.source.ι ηs) h1
    have hspec : genericPoint X ⤳ z := (genericPoint_spec X).specializes (Set.mem_univ z)
    have hspecY : f (genericPoint X) ⤳ f z := by rw [hfz]
    have hcomm :
        f.stalkMap z ≫ X.presheaf.stalkSpecializes hspec =
          Y.presheaf.stalkSpecializes hspecY ≫ f.stalkMap (genericPoint X) := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro V hV
      rw [Scheme.Hom.germ_stalkMap_assoc,
        TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      congr 1
      exact TopCat.Presheaf.germ_stalkSpecializes X.presheaf hV hspec
    have hspecY_iso : IsIso (Y.presheaf.stalkSpecializes hspecY) := by
      have : (Y.presheaf.stalkCongr (Inseparable.of_eq hfz)).hom =
          Y.presheaf.stalkSpecializes hspecY :=
        TopCat.Presheaf.stalkCongr_hom Y.presheaf (Inseparable.of_eq hfz)
      rw [← this]
      infer_instance
    have hsurj : Function.Surjective (X.presheaf.stalkSpecializes hspec) := by
      have hcomp_surj : Function.Surjective (f.stalkMap z ≫ X.presheaf.stalkSpecializes hspec) := by
        rw [hcomm]
        exact (ConcreteCategory.bijective_of_isIso _).2
      exact Function.Surjective.of_comp hcomp_surj
    have hinj : Function.Injective (X.presheaf.stalkSpecializes hspec) :=
      IsFractionRing.injective (X.presheaf.stalk z) X.functionField
    let eField : X.presheaf.stalk z ≃+* X.functionField :=
      RingEquiv.ofBijective (X.presheaf.stalkSpecializes hspec).hom ⟨hinj, hsurj⟩
    have hField_func : IsField X.functionField :=
      isField_stalk_of_closure_mem_irreducibleComponents X (genericPoint X)
        (by rw [genericPoint_spec X, irreducibleComponents_eq_singleton]; rfl)
    have hField_z : IsField (X.presheaf.stalk z) := eField.toMulEquiv.isField hField_func
    let U : X.Opens := (X.affineCover.f (X.affineCover.idx z)).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange (X.affineCover.f _)
    let zU : U := ⟨z, X.affineCover.covers z⟩
    have : Nonempty U := ⟨zU⟩
    have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨z, trivial, X.affineCover.covers z⟩
    have hloc := hU.isLocalization_stalk zU
    have hprime_bot : (hU.primeIdealOf zU).asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      let : Algebra Γ(X, U) (X.presheaf.stalk z) :=
        (X.presheaf.germ U z zU.2).hom.toAlgebra
      have hnu : ¬ IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk z) r) := by
        intro hu
        have hmem := (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk z)
          (hU.primeIdealOf zU).asIdeal r).mp hu
        exact hmem hr
      have hzero : algebraMap Γ(X, U) (X.presheaf.stalk z) r = 0 := by
        by_contra hne
        obtain ⟨u, hu⟩ := hField_z.mul_inv_cancel hne
        exact hnu (isUnit_iff_exists_inv.mpr ⟨u, hu⟩)
      have hinjU : Function.Injective (algebraMap Γ(X, U) (X.presheaf.stalk z)) := by
        intro a b hab
        apply X.germToFunctionField_injective U
        change X.presheaf.germ U (genericPoint X) hηU a = X.presheaf.germ U (genericPoint X) hηU b
        rw [← TopCat.Presheaf.germ_stalkSpecializes X.presheaf zU.2 hspec]
        exact congrArg (X.presheaf.stalkSpecializes hspec) hab
      exact hinjU (hzero.trans (map_zero _).symm)
    have hprime_eq : hU.primeIdealOf zU = hU.primeIdealOf ⟨genericPoint X, hηU⟩ := by
      apply PrimeSpectrum.ext
      rw [hprime_bot, hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
      rfl
    have hz_eq_η : z = genericPoint X := by
      have hsub := congrArg hU.fromSpec hprime_eq
      rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at hsub
      exact hsub
    exact hz (hz_eq_η ▸ hη_src)
  let U0 : Y.Opens := e.target ⊓ ⟨(f '' Z0)ᶜ, hfZ0_closed.isOpen_compl⟩
  have hη_U0 : f (genericPoint X) ∈ U0 := by
    refine ⟨?_, hη_not_img⟩
    have h1 : f (genericPoint X) = e.target.ι (e.iso.hom ⟨genericPoint X, hη_src⟩) := by
      change (e.source.ι ≫ f) ⟨genericPoint X, hη_src⟩ =
        (e.iso.hom ≫ e.target.ι) ⟨genericPoint X, hη_src⟩
      rw [he]
    rw [h1]
    exact (e.iso.hom ⟨genericPoint X, hη_src⟩).2
  have hiso_U0 : IsIso (f ∣_ U0) := by
    have hpre_sub : f ⁻¹ᵁ U0 ≤ e.source := by
      intro x hx
      by_contra hns
      exact hx.2 ⟨x, hns, rfl⟩
    let j : (f ⁻¹ᵁ U0).toScheme ⟶ e.source.toScheme := X.homOfLE hpre_sub
    let k : U0.toScheme ⟶ e.target.toScheme := Y.homOfLE inf_le_left
    have hsq : (f ∣_ U0) ≫ k = j ≫ e.iso.hom := by
      rw [← cancel_mono e.target.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        morphismRestrict_ι, ← he, Scheme.homOfLE_ι_assoc]
    have hlift_sub : Set.range (k ≫ e.iso.inv ≫ e.source.ι) ⊆ Set.range (f ⁻¹ᵁ U0).ι := by
      rintro _ ⟨u, rfl⟩
      rw [Scheme.Opens.range_ι]
      change f (e.source.ι (e.iso.inv (k u))) ∈ U0
      have h1 : f (e.source.ι (e.iso.inv (k u))) = U0.ι u := by
        change (k ≫ e.iso.inv ≫ e.source.ι ≫ f) u = U0.ι u
        rw [he, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
      rw [h1]
      exact u.2
    let inv0 : U0.toScheme ⟶ (f ⁻¹ᵁ U0).toScheme :=
      IsOpenImmersion.lift (f ⁻¹ᵁ U0).ι (k ≫ e.iso.inv ≫ e.source.ι) hlift_sub
    have hinv0_fac : inv0 ≫ (f ⁻¹ᵁ U0).ι = k ≫ e.iso.inv ≫ e.source.ι :=
      IsOpenImmersion.lift_fac _ _ hlift_sub
    refine ⟨⟨inv0, ?_, ?_⟩⟩
    · rw [← cancel_mono (f ⁻¹ᵁ U0).ι, Category.assoc, Category.id_comp, hinv0_fac,
        ← Category.assoc, hsq, Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
    · rw [← cancel_mono U0.ι, Category.assoc, Category.id_comp, morphismRestrict_ι,
        ← Category.assoc, hinv0_fac, Category.assoc, Category.assoc, he,
        Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
  rw [mem_exceptionalLocus_iff]
  intro hmem
  exact hmem (Opens.mem_iSup.mpr ⟨⟨U0, hiso_U0⟩, hη_U0⟩)

/- ## Binary gluing construction for `mo-501788.R1.H2` -/

section Gluing

/-- Functor `WidePushoutShape Bool ⥤ Scheme.{0}` gluing `UY` and `UZ` along `UYZ`. -/
def glueSpanFunctor {UYZ UY UZ : Scheme.{0}} (pYZ : UYZ ⟶ UY) (qYZ : UYZ ⟶ UZ) :
    WidePushoutShape Bool ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan UYZ (fun b => Bool.rec UY UZ b) (fun b => Bool.rec pYZ qYZ b)

instance glueSpanFunctor_isOpenImmersion {UYZ UY UZ : Scheme.{0}}
    (pYZ : UYZ ⟶ UY) (qYZ : UYZ ⟶ UZ)
    [IsOpenImmersion pYZ] [IsOpenImmersion qYZ] :
    ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
      IsOpenImmersion ((glueSpanFunctor pYZ qYZ).map f) := by
  intro i j f
  rcases f with _ | b
  · change IsOpenImmersion (𝟙 _); infer_instance
  · cases b
    · change IsOpenImmersion pYZ; infer_instance
    · change IsOpenImmersion qYZ; infer_instance

instance : Quiver.IsThin (WidePushoutShape Bool) :=
  fun i j => ⟨fun (f g : WidePushoutShape.Hom i j) => by cases f <;> cases g <;> rfl⟩

/-- If `IsIso (f ∣_ V)` and `W = f ⁻¹ᵁ (U ⊓ V)`, then `f.resLE U W hle` is an open immersion. -/
lemma isOpenImmersion_resLE_of_isIso_restrict {A B : Scheme.{u}} (f : A ⟶ B)
    (V U : B.Opens) (W : A.Opens) [IsIso (f ∣_ V)]
    (hW : W = f ⁻¹ᵁ (U ⊓ V)) (hle : W ≤ f ⁻¹ᵁ U) :
    IsOpenImmersion (f.resLE U W hle) := by
  have hUV_le : U ⊓ V ≤ V := inf_le_right
  have : IsIso (f ∣_ (U ⊓ V)) := isIso_morphismRestrict_of_le f hUV_le
  have hfac : f.resLE U W hle =
      (opensIsoOfEq hW).hom ≫ (f ∣_ (U ⊓ V)) ≫ B.homOfLE inf_le_left := by
    rw [← cancel_mono U.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, morphismRestrict_ι, ← Category.assoc, opensIsoOfEq_hom_ι]
  rw [hfac]
  infer_instance

/-- Pullback of `pullback.diagonal ω` along `pullback.map ... ι ι (𝟙 S)` is `pullback.diagonal`
when `ι` is a monomorphism. -/
lemma isPullback_diagonal_of_mono {U W S : Scheme.{u}}
    (ι : U ⟶ W) (ω : W ⟶ S) [Mono ι] :
    IsPullback ι (pullback.diagonal (ι ≫ ω)) (pullback.diagonal ω)
      (pullback.map (ι ≫ ω) (ι ≫ ω) ω ω ι ι (𝟙 S) (by simp) (by simp)) := by
  have hw : ι ≫ pullback.diagonal ω =
      pullback.diagonal (ι ≫ ω) ≫
        pullback.map (ι ≫ ω) (ι ≫ ω) ω ω ι ι (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.assoc, pullback.lift_fst, pullback.diagonal_fst_assoc]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.assoc, pullback.lift_snd, pullback.diagonal_snd_assoc]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ pullback.fst _ _) ?_ ?_ ?_⟩⟩
  · intro s
    have h1 := congrArg (· ≫ pullback.fst ω ω) s.condition
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id,
      pullback.lift_fst] at h1
    exact h1.symm
  · intro s
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      have h1 := congrArg (· ≫ pullback.fst ω ω) s.condition
      have h2 := congrArg (· ≫ pullback.snd ω ω) s.condition
      simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
        Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h1 h2
      rw [← cancel_mono ι]
      exact (Category.assoc _ _ _).trans (h1.symm.trans (h2.trans (Category.assoc _ _ _).symm))
  · intro s m _ hm₂
    have := congrArg (· ≫ pullback.fst (ι ≫ ω) (ι ≫ ω)) hm₂
    simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id] using this

/-- Pullback of `pullback.diagonal ω` along `pullback.map ... ι₁ ι₂ (𝟙 S)` is the lift
`(j₁, j₂)` when `IsPullback j₁ j₂ ι₁ ι₂`. -/
lemma isPullback_diagonal_of_isPullback {V U₁ U₂ W S : Scheme.{u}}
    (j₁ : V ⟶ U₁) (j₂ : V ⟶ U₂) (ι₁ : U₁ ⟶ W) (ι₂ : U₂ ⟶ W) (ω : W ⟶ S)
    (hp : IsPullback j₁ j₂ ι₁ ι₂) :
    IsPullback (j₁ ≫ ι₁)
      (pullback.lift j₁ j₂ (by rw [← Category.assoc, hp.w, Category.assoc]))
      (pullback.diagonal ω)
      (pullback.map (ι₁ ≫ ω) (ι₂ ≫ ω) ω ω ι₁ ι₂ (𝟙 S) (by simp) (by simp)) := by
  have hw : (j₁ ≫ ι₁) ≫ pullback.diagonal ω =
      pullback.lift j₁ j₂ (by rw [← Category.assoc, hp.w, Category.assoc]) ≫
        pullback.map (ι₁ ≫ ω) (ι₂ ≫ ω) ω ω ι₁ ι₂ (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hp.w]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => hp.lift (s.snd ≫ pullback.fst _ _) (s.snd ≫ pullback.snd _ _) ?_) ?_ ?_ ?_⟩⟩
  · have h1 := congrArg (· ≫ pullback.fst ω ω) s.condition
    have h2 := congrArg (· ≫ pullback.snd ω ω) s.condition
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
      Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h1 h2
    exact (Category.assoc _ _ _).trans (h1.symm.trans (h2.trans (Category.assoc _ _ _).symm))
  · intro s
    have h1 := congrArg (· ≫ pullback.fst ω ω) s.condition
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id,
      pullback.lift_fst] at h1
    rw [← Category.assoc, hp.lift_fst]
    exact (Category.assoc _ _ _).trans h1.symm
  · intro s
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, hp.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd, hp.lift_snd]
  · intro s m _ hm₂
    apply hp.hom_ext
    · rw [hp.lift_fst]
      have := congrArg (· ≫ pullback.fst (ι₁ ≫ ω) (ι₂ ≫ ω)) hm₂
      simpa only [Category.assoc, pullback.lift_fst] using this
    · rw [hp.lift_snd]
      have := congrArg (· ≫ pullback.snd (ι₁ ≫ ω) (ι₂ ≫ ω)) hm₂
      simpa only [Category.assoc, pullback.lift_snd] using this

/-- Main theorem proving `OMA.R_mo_501788_R1.H2`. -/
theorem proof_H2 : OMA.R_mo_501788_R1.H2 := by
  intro X Y Z π υ ζ p q normalX normalY normalZ properπ properυ properζ hpπ hqπ
    properp properq birp birq hdisj
  have : AlgebraicGeometry.IsIntegral X := normalX.1
  have : AlgebraicGeometry.IsIntegral Y := normalY.1
  have : AlgebraicGeometry.IsIntegral Z := normalZ.1
  have : IsProper π := properπ
  have : IsProper υ := properυ
  have : IsProper ζ := properζ
  have : IsProper p := properp
  have : IsProper q := properq
  let S := Spec (CommRingCat.of ℂ)
  -- Step 1: Target isomorphism opens `VY`, `VZ` and their complements `Ep`, `Eq`.
  let VY : Y.Opens := isoOpen p
  let VZ : Z.Opens := isoOpen q
  have hIsoP : IsIso (p ∣_ VY) := isIso_restrict_isoOpen p
  have hIsoQ : IsIso (q ∣_ VZ) := isIso_restrict_isoOpen q
  let Ep : Set X := exceptionalLocus p
  let Eq : Set X := exceptionalLocus q
  have hEp_closed : IsClosed Ep := isClosed_exceptionalLocus p
  have hEq_closed : IsClosed Eq := isClosed_exceptionalLocus q
  have hp_surj : Function.Surjective p := properBirational_surjective p birp
  have hq_surj : Function.Surjective q := properBirational_surjective q birq
  have hp_inj_VY : ∀ {x₁ x₂ : X}, p x₁ ∈ VY → p x₂ ∈ VY → p x₁ = p x₂ → x₁ = x₂ := by
    intro x₁ x₂ h1 h2 heq
    let u₁ : (p ⁻¹ᵁ VY).toScheme := ⟨x₁, h1⟩
    let u₂ : (p ⁻¹ᵁ VY).toScheme := ⟨x₂, h2⟩
    have hmap : (p ∣_ VY) u₁ = (p ∣_ VY) u₂ := by
      apply Subtype.ext
      change VY.ι ((p ∣_ VY) u₁) = VY.ι ((p ∣_ VY) u₂)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact heq
    exact congrArg Subtype.val ((TopCat.homeoOfIso (asIso (p ∣_ VY).base)).injective hmap)
  have hq_inj_VZ : ∀ {x₁ x₂ : X}, q x₁ ∈ VZ → q x₂ ∈ VZ → q x₁ = q x₂ → x₁ = x₂ := by
    intro x₁ x₂ h1 h2 heq
    let u₁ : (q ⁻¹ᵁ VZ).toScheme := ⟨x₁, h1⟩
    let u₂ : (q ⁻¹ᵁ VZ).toScheme := ⟨x₂, h2⟩
    have hmap : (q ∣_ VZ) u₁ = (q ∣_ VZ) u₂ := by
      apply Subtype.ext
      change VZ.ι ((q ∣_ VZ) u₁) = VZ.ι ((q ∣_ VZ) u₂)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact heq
    exact congrArg Subtype.val ((TopCat.homeoOfIso (asIso (q ∣_ VZ).base)).injective hmap)
  have hp_pre_Eq : p ⁻¹' (p '' Eq) = Eq := by
    ext x
    constructor
    · rintro ⟨x', hx', heq⟩
      have hx'_not_Ep : x' ∉ Ep := Set.disjoint_right.mp hdisj hx'
      have hx'_VY : p x' ∈ VY := by
        by_contra h
        exact hx'_not_Ep ((mem_exceptionalLocus_iff p x').mpr h)
      have hx_VY : p x ∈ VY := by rwa [← heq]
      have : x = x' := hp_inj_VY hx_VY hx'_VY heq.symm
      rwa [this]
    · intro hx; exact ⟨x, hx, rfl⟩
  have hq_pre_Ep : q ⁻¹' (q '' Ep) = Ep := by
    ext x
    constructor
    · rintro ⟨x', hx', heq⟩
      have hx'_not_Eq : x' ∉ Eq := Set.disjoint_left.mp hdisj hx'
      have hx'_VZ : q x' ∈ VZ := by
        by_contra h
        exact hx'_not_Eq ((mem_exceptionalLocus_iff q x').mpr h)
      have hx_VZ : q x ∈ VZ := by rwa [← heq]
      have : x = x' := hq_inj_VZ hx_VZ hx'_VZ heq.symm
      rwa [this]
    · intro hx; exact ⟨x, hx, rfl⟩
  let UY : Y.Opens := ⟨(p '' Eq)ᶜ, (p.isClosedMap Eq hEq_closed).isOpen_compl⟩
  let UZ : Z.Opens := ⟨(q '' Ep)ᶜ, (q.isClosedMap Ep hEp_closed).isOpen_compl⟩
  let UYZ : X.Opens := (p ⁻¹ᵁ VY) ⊓ (q ⁻¹ᵁ VZ)
  have hp_pre_UY : p ⁻¹ᵁ UY = q ⁻¹ᵁ VZ := by
    apply Opens.ext; ext x
    change p x ∉ p '' Eq ↔ q x ∈ VZ
    have h1 : p x ∉ p '' Eq ↔ x ∉ p ⁻¹' (p '' Eq) := Iff.rfl
    rw [h1, hp_pre_Eq]
    dsimp only [Eq]
    rw [mem_exceptionalLocus_iff, not_not]
    rfl
  have hq_pre_UZ : q ⁻¹ᵁ UZ = p ⁻¹ᵁ VY := by
    apply Opens.ext; ext x
    change q x ∉ q '' Ep ↔ p x ∈ VY
    have h1 : q x ∉ q '' Ep ↔ x ∉ q ⁻¹' (q '' Ep) := Iff.rfl
    rw [h1, hq_pre_Ep]
    dsimp only [Ep]
    rw [mem_exceptionalLocus_iff, not_not]
    rfl
  have hUY_sup_VY : UY ⊔ VY = ⊤ := by
    apply Opens.ext; ext y
    rw [Opens.coe_sup, Opens.coe_top]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h : y ∈ (VY : Set Y)
    · exact Or.inr h
    · left
      obtain ⟨x, rfl⟩ := hp_surj y
      have hxEp : x ∈ Ep := (mem_exceptionalLocus_iff p x).mpr h
      have hx_not_Eq : x ∉ Eq := Set.disjoint_left.mp hdisj hxEp
      rw [← hp_pre_Eq] at hx_not_Eq
      exact hx_not_Eq
  have hUZ_sup_VZ : UZ ⊔ VZ = ⊤ := by
    apply Opens.ext; ext z
    rw [Opens.coe_sup, Opens.coe_top]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h : z ∈ (VZ : Set Z)
    · exact Or.inr h
    · left
      obtain ⟨x, rfl⟩ := hq_surj z
      have hxEq : x ∈ Eq := (mem_exceptionalLocus_iff q x).mpr h
      have hx_not_Ep : x ∉ Ep := Set.disjoint_right.mp hdisj hxEq
      rw [← hq_pre_Ep] at hx_not_Ep
      exact hx_not_Ep
  have hp_pre_UYZ : UYZ = p ⁻¹ᵁ (UY ⊓ VY) := by
    apply Opens.ext; ext x
    change (p x ∈ VY ∧ q x ∈ VZ) ↔ (p x ∈ UY ∧ p x ∈ VY)
    have h1 : p x ∈ UY ↔ q x ∈ VZ := eq_iff_iff.mp (congrArg (fun O : X.Opens => x ∈ O) hp_pre_UY)
    tauto
  have hq_pre_UYZ : UYZ = q ⁻¹ᵁ (UZ ⊓ VZ) := by
    apply Opens.ext; ext x
    change (p x ∈ VY ∧ q x ∈ VZ) ↔ (q x ∈ UZ ∧ q x ∈ VZ)
    have h1 : q x ∈ UZ ↔ p x ∈ VY := eq_iff_iff.mp (congrArg (fun O : X.Opens => x ∈ O) hq_pre_UZ)
    tauto
  -- Step 2: Open immersions `pYZ : UYZ ⟶ UY` and `qYZ : UYZ ⟶ UZ`, and gluing `W`.
  have hUYZ_le_pUY : UYZ ≤ p ⁻¹ᵁ UY := by rw [hp_pre_UY]; exact inf_le_right
  have hUYZ_le_qUZ : UYZ ≤ q ⁻¹ᵁ UZ := by rw [hq_pre_UZ]; exact inf_le_left
  let pYZ : UYZ.toScheme ⟶ UY.toScheme := p.resLE UY UYZ hUYZ_le_pUY
  let qYZ : UYZ.toScheme ⟶ UZ.toScheme := q.resLE UZ UYZ hUYZ_le_qUZ
  have : IsOpenImmersion pYZ := isOpenImmersion_resLE_of_isIso_restrict p VY UY UYZ hp_pre_UYZ hUYZ_le_pUY
  have : IsOpenImmersion qYZ := isOpenImmersion_resLE_of_isIso_restrict q VZ UZ UYZ hq_pre_UYZ hUYZ_le_qUZ
  let F : WidePushoutShape Bool ⥤ Scheme.{0} := glueSpanFunctor pYZ qYZ
  have : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j), IsOpenImmersion (F.map f) :=
    glueSpanFunctor_isOpenImmersion pYZ qYZ
  let W : Scheme.{0} := colimit F
  let ιY : UY.toScheme ⟶ W := colimit.ι F (some false)
  let ιZ : UZ.toScheme ⟶ W := colimit.ι F (some true)
  let ιYZ : UYZ.toScheme ⟶ W := colimit.ι F none
  have hcovF_open : ∀ i : WidePushoutShape Bool, IsOpenImmersion (colimit.ι F i) :=
    ((Scheme.presieve₀_mem_precoverage_iff
      (E := (Scheme.IsLocallyDirected.openCover F).toPreZeroHypercover)).mp
      (Scheme.IsLocallyDirected.openCover F).mem₀).2
  have : IsOpenImmersion ιY := hcovF_open (some false)
  have : IsOpenImmersion ιZ := hcovF_open (some true)
  have : IsOpenImmersion ιYZ := hcovF_open none
  have hwY : pYZ ≫ ιY = ιYZ := colimit.w F (WidePushoutShape.Hom.init false)
  have hwZ : qYZ ≫ ιZ = ιYZ := colimit.w F (WidePushoutShape.Hom.init true)
  have hW_cover_pts : ∀ w : W, (∃ y : UY, ιY y = w) ∨ (∃ z : UZ, ιZ z = w) := by
    intro w
    obtain ⟨j, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F w
    cases j with
    | none =>
      left
      refine ⟨pYZ x, ?_⟩
      change (pYZ ≫ ιY) x = ιYZ x
      rw [hwY]
    | some b =>
      cases b
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
  let 𝒰W : W.OpenCover :=
    { I₀ := Bool
      X := fun b => Bool.rec UY.toScheme UZ.toScheme b
      f := fun b => Bool.rec ιY ιZ b
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun w => ?_, fun b => by cases b <;> infer_instance⟩
        rcases hW_cover_pts w with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · exact ⟨false, y, rfl⟩
        · exact ⟨true, z, rfl⟩ }
  have hrange_ιYZ : Set.range ιYZ = Set.range ιY ∩ Set.range ιZ := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨pYZ x, by rw [← Scheme.Hom.comp_apply, hwY]⟩,
             ⟨qYZ x, by rw [← Scheme.Hom.comp_apply, hwZ]⟩⟩
    · rintro ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
      have heq := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hz.symm
      obtain ⟨k, fi, fj, x, hfi, hfj⟩ := heq
      change WidePushoutShape.Hom k (some false) at fi
      change WidePushoutShape.Hom k (some true) at fj
      cases k with
      | none =>
        cases fi with
        | init =>
          refine ⟨x, ?_⟩
          rw [← hwY]
          change ιY (pYZ x) = ιY y
          exact congrArg ιY hfi
      | some b =>
        cases b
        · cases fj
        · cases fi
  have hisPb_ιY_ιZ : IsPullback pYZ qYZ ιY ιZ :=
    isPullback_of_isOpenImmersion_range_eq_inter pYZ qYZ ιY ιZ
      (hwY.trans hwZ.symm) (by rw [hwY]; exact hrange_ιYZ)
  -- Step 3: Gluing morphisms `a : Y ⟶ W`, `b : Z ⟶ W`, and `ω : W ⟶ S`.
  let 𝒰Y : Y.OpenCover := openCoverOfTwoOpens UY VY hUY_sup_VY
  let 𝒰Z : Z.OpenCover := openCoverOfTwoOpens UZ VZ hUZ_sup_VZ
  let q_on_pVY : (p ⁻¹ᵁ VY).toScheme ⟶ UZ.toScheme := q.resLE UZ (p ⁻¹ᵁ VY) (le_of_eq hq_pre_UZ.symm)
  let p_on_qVZ : (q ⁻¹ᵁ VZ).toScheme ⟶ UY.toScheme := p.resLE UY (q ⁻¹ᵁ VZ) (le_of_eq hp_pre_UY.symm)
  let aV : VY.toScheme ⟶ W := inv (p ∣_ VY) ≫ q_on_pVY ≫ ιZ
  let bV : VZ.toScheme ⟶ W := inv (q ∣_ VZ) ≫ p_on_qVZ ≫ ιY
  have ha_compat : ∀ i j : 𝒰Y.I₀,
      pullback.fst (𝒰Y.f i) (𝒰Y.f j) ≫ (Bool.rec ιY aV i : 𝒰Y.X i ⟶ W) =
      pullback.snd (𝒰Y.f i) (𝒰Y.f j) ≫ (Bool.rec ιY aV j : 𝒰Y.X j ⟶ W) := by
    have hUV : pullback.fst UY.ι VY.ι ≫ ιY = pullback.snd UY.ι VY.ι ≫ aV := by
      have hsq : pYZ ≫ UY.ι = (X.homOfLE inf_le_left ≫ (p ∣_ VY)) ≫ VY.ι := by
        rw [Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
      have hrange : Set.range (pYZ ≫ UY.ι) = Set.range UY.ι ∩ Set.range VY.ι := by
        ext y
        simp only [Set.mem_inter_iff, Scheme.Opens.range_ι]
        constructor
        · rintro ⟨x, rfl⟩
          have hx1 : p x.1 ∈ UY := hUYZ_le_pUY x.2
          have hx2 : p x.1 ∈ VY := x.2.1
          change (pYZ ≫ UY.ι) x ∈ _ ∧ (pYZ ≫ UY.ι) x ∈ _
          rw [Scheme.Hom.resLE_comp_ι]
          exact ⟨hx1, hx2⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨x, rfl⟩ := hp_surj y
          have hx : x ∈ UYZ := by rw [hp_pre_UYZ]; exact ⟨h1, h2⟩
          refine ⟨⟨x, hx⟩, ?_⟩
          change (pYZ ≫ UY.ι) ⟨x, hx⟩ = p x
          rw [Scheme.Hom.resLE_comp_ι]; rfl
      have hpb := isPullback_of_isOpenImmersion_range_eq_inter
        pYZ (X.homOfLE inf_le_left ≫ (p ∣_ VY)) UY.ι VY.ι hsq hrange
      rw [← cancel_epi hpb.isoPullback.hom]
      have h1 : hpb.isoPullback.hom ≫ pullback.fst UY.ι VY.ι = pYZ := by simp
      have h2 : hpb.isoPullback.hom ≫ pullback.snd UY.ι VY.ι = X.homOfLE inf_le_left ≫ (p ∣_ VY) := by simp
      rw [← Category.assoc, h1, ← Category.assoc, h2]
      dsimp only [aV]
      rw [Category.assoc, IsIso.hom_inv_id_assoc, hwY, ← hwZ, ← Category.assoc]
      congr 1
      rw [← cancel_mono UZ.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
    intro i j
    cases i <;> cases j
    · dsimp only [𝒰Y, openCoverOfTwoOpens]
      have heq : pullback.fst UY.ι UY.ι = pullback.snd UY.ι UY.ι :=
        (cancel_mono UY.ι).mp pullback.condition
      rw [heq]
    · exact hUV
    · dsimp only [𝒰Y, openCoverOfTwoOpens]
      rw [← cancel_epi (pullbackSymmetry UY.ι VY.ι).hom,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact hUV.symm
    · dsimp only [𝒰Y, openCoverOfTwoOpens]
      have heq : pullback.fst VY.ι VY.ι = pullback.snd VY.ι VY.ι :=
        (cancel_mono VY.ι).mp pullback.condition
      rw [heq]
  have hb_compat : ∀ i j : 𝒰Z.I₀,
      pullback.fst (𝒰Z.f i) (𝒰Z.f j) ≫ (Bool.rec ιZ bV i : 𝒰Z.X i ⟶ W) =
      pullback.snd (𝒰Z.f i) (𝒰Z.f j) ≫ (Bool.rec ιZ bV j : 𝒰Z.X j ⟶ W) := by
    have hUV : pullback.fst UZ.ι VZ.ι ≫ ιZ = pullback.snd UZ.ι VZ.ι ≫ bV := by
      have hsq : qYZ ≫ UZ.ι = (X.homOfLE inf_le_right ≫ (q ∣_ VZ)) ≫ VZ.ι := by
        rw [Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
      have hrange : Set.range (qYZ ≫ UZ.ι) = Set.range UZ.ι ∩ Set.range VZ.ι := by
        ext z
        simp only [Set.mem_inter_iff, Scheme.Opens.range_ι]
        constructor
        · rintro ⟨x, rfl⟩
          have hx1 : q x.1 ∈ UZ := hUYZ_le_qUZ x.2
          have hx2 : q x.1 ∈ VZ := x.2.2
          change (qYZ ≫ UZ.ι) x ∈ _ ∧ (qYZ ≫ UZ.ι) x ∈ _
          rw [Scheme.Hom.resLE_comp_ι]
          exact ⟨hx1, hx2⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨x, rfl⟩ := hq_surj z
          have hx : x ∈ UYZ := by rw [hq_pre_UYZ]; exact ⟨h1, h2⟩
          refine ⟨⟨x, hx⟩, ?_⟩
          change (qYZ ≫ UZ.ι) ⟨x, hx⟩ = q x
          rw [Scheme.Hom.resLE_comp_ι]; rfl
      have hpb := isPullback_of_isOpenImmersion_range_eq_inter
        qYZ (X.homOfLE inf_le_right ≫ (q ∣_ VZ)) UZ.ι VZ.ι hsq hrange
      rw [← cancel_epi hpb.isoPullback.hom]
      have h1 : hpb.isoPullback.hom ≫ pullback.fst UZ.ι VZ.ι = qYZ := by simp
      have h2 : hpb.isoPullback.hom ≫ pullback.snd UZ.ι VZ.ι = X.homOfLE inf_le_right ≫ (q ∣_ VZ) := by simp
      rw [← Category.assoc, h1, ← Category.assoc, h2]
      dsimp only [bV]
      rw [Category.assoc, IsIso.hom_inv_id_assoc, hwZ, ← hwY, ← Category.assoc]
      congr 1
      rw [← cancel_mono UY.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
    intro i j
    cases i <;> cases j
    · dsimp only [𝒰Z, openCoverOfTwoOpens]
      have heq : pullback.fst UZ.ι UZ.ι = pullback.snd UZ.ι UZ.ι :=
        (cancel_mono UZ.ι).mp pullback.condition
      rw [heq]
    · exact hUV
    · dsimp only [𝒰Z, openCoverOfTwoOpens]
      rw [← cancel_epi (pullbackSymmetry UZ.ι VZ.ι).hom,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact hUV.symm
    · dsimp only [𝒰Z, openCoverOfTwoOpens]
      have heq : pullback.fst VZ.ι VZ.ι = pullback.snd VZ.ι VZ.ι :=
        (cancel_mono VZ.ι).mp pullback.condition
      rw [heq]
  let a : Y ⟶ W := 𝒰Y.glueMorphisms (fun b => Bool.rec ιY aV b) ha_compat
  let b : Z ⟶ W := 𝒰Z.glueMorphisms (fun b => Bool.rec ιZ bV b) hb_compat
  have haU : UY.ι ≫ a = ιY := 𝒰Y.ι_glueMorphisms _ ha_compat false
  have haV : VY.ι ≫ a = aV := 𝒰Y.ι_glueMorphisms _ ha_compat true
  have hbU : UZ.ι ≫ b = ιZ := 𝒰Z.ι_glueMorphisms _ hb_compat false
  have hbV : VZ.ι ≫ b = bV := 𝒰Z.ι_glueMorphisms _ hb_compat true
  -- Verify `p ≫ a = q ≫ b`.
  have hX_cover : (p ⁻¹ᵁ VY) ⊔ (q ⁻¹ᵁ VZ) = ⊤ := by
    apply Opens.ext; ext x
    rw [Opens.coe_sup, Opens.coe_top]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h : x ∈ Ep
    · right
      have h2 : x ∉ Eq := Set.disjoint_left.mp hdisj h
      by_contra hq
      exact h2 ((mem_exceptionalLocus_iff q x).mpr hq)
    · left
      by_contra hp
      exact h ((mem_exceptionalLocus_iff p x).mpr hp)
  let 𝒰X : X.OpenCover := openCoverOfTwoOpens (p ⁻¹ᵁ VY) (q ⁻¹ᵁ VZ) hX_cover
  have hpa_eq_qb : p ≫ a = q ≫ b := by
    apply 𝒰X.hom_ext
    intro i
    cases i
    · change (p ⁻¹ᵁ VY).ι ≫ p ≫ a = (p ⁻¹ᵁ VY).ι ≫ q ≫ b
      rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, haV]
      dsimp only [aV]
      rw [IsIso.hom_inv_id_assoc, ← hbU, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    · change (q ⁻¹ᵁ VZ).ι ≫ p ≫ a = (q ⁻¹ᵁ VZ).ι ≫ q ≫ b
      rw [← Category.assoc (q ⁻¹ᵁ VZ).ι q b, ← morphismRestrict_ι q VZ, Category.assoc, hbV]
      dsimp only [bV]
      rw [IsIso.hom_inv_id_assoc, ← haU, Scheme.Hom.resLE_comp_ι_assoc]
  -- Define `ω : W ⟶ S` via `colimit.desc F`.
  let coconeS : Cocone F :=
    { pt := S
      ι :=
        { app := fun
            | none => UYZ.ι ≫ π
            | some false => UY.ι ≫ υ
            | some true => UZ.ι ≫ ζ
          naturality := fun {i j} f => by
            rcases f with _ | bb
            · simp
            · cases bb
              · change pYZ ≫ UY.ι ≫ υ = (UYZ.ι ≫ π) ≫ 𝟙 S
                rw [Category.comp_id, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hpπ]
              · change qYZ ≫ UZ.ι ≫ ζ = (UYZ.ι ≫ π) ≫ 𝟙 S
                rw [Category.comp_id, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hqπ] } }
  let ω : W ⟶ S := colimit.desc F coconeS
  have hωY : ιY ≫ ω = UY.ι ≫ υ := colimit.ι_desc coconeS (some false)
  have hωZ : ιZ ≫ ω = UZ.ι ≫ ζ := colimit.ι_desc coconeS (some true)
  have haω : a ≫ ω = υ := by
    apply 𝒰Y.hom_ext
    intro i
    cases i
    · change UY.ι ≫ a ≫ ω = UY.ι ≫ υ
      rw [← Category.assoc, haU, hωY]
    · change VY.ι ≫ a ≫ ω = VY.ι ≫ υ
      rw [← Category.assoc, haV]
      dsimp only [aV]
      rw [Category.assoc, Category.assoc, hωZ, Scheme.Hom.resLE_comp_ι_assoc,
        hqπ, ← hpπ, ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
  have hbω : b ≫ ω = ζ := by
    apply 𝒰Z.hom_ext
    intro i
    cases i
    · change UZ.ι ≫ b ≫ ω = UZ.ι ≫ ζ
      rw [← Category.assoc, hbU, hωZ]
    · change VZ.ι ≫ b ≫ ω = VZ.ι ≫ ζ
      rw [← Category.assoc, hbV]
      dsimp only [bV]
      rw [Category.assoc, Category.assoc, hωY, Scheme.Hom.resLE_comp_ι_assoc,
        hpπ, ← hqπ, ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
  -- Step 4: Four key pullback squares for `a` and `b` over `ιY` and `ιZ`.
  have ha_pre_ιY : a ⁻¹' Set.range ιY = Set.range UY.ι := by
    ext y
    constructor
    · rintro ⟨u, hu⟩
      by_cases hy : y ∈ UY
      · exact ⟨⟨y, hy⟩, rfl⟩
      · have hyV : y ∈ VY := by
          have : y ∈ (UY ⊔ VY : Y.Opens) := by rw [hUY_sup_VY]; trivial
          exact this.resolve_left hy
        let yV : VY := ⟨y, hyV⟩
        have hay : a y = ιZ (q_on_pVY (inv (p ∣_ VY) yV)) := by
          change (VY.ι ≫ a) yV = _
          rw [haV]; rfl
        have hmem : a y ∈ Set.range ιY ∩ Set.range ιZ := ⟨⟨u, hu⟩, ⟨_, hay.symm⟩⟩
        rw [← hrange_ιYZ] at hmem
        obtain ⟨x0, hx0⟩ := hmem
        have hqeq : q_on_pVY (inv (p ∣_ VY) yV) = qYZ x0 :=
          ιZ.isOpenEmbedding.injective (hay.symm.trans (hx0.symm.trans (by rw [← Scheme.Hom.comp_apply, hwZ])))
        have hqx : q ((p ⁻¹ᵁ VY).ι (inv (p ∣_ VY) yV)) = q x0.1 := by
          have := congrArg UZ.ι hqeq
          change (q_on_pVY ≫ UZ.ι) _ = (qYZ ≫ UZ.ι) x0 at this
          rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι] at this
          exact this
        have hq_in_VZ : q ((p ⁻¹ᵁ VY).ι (inv (p ∣_ VY) yV)) ∈ VZ := by
          rw [hqx]; exact x0.2.2
        have hpx : p ((p ⁻¹ᵁ VY).ι (inv (p ∣_ VY) yV)) = y := by
          change (inv (p ∣_ VY) ≫ (p ⁻¹ᵁ VY).ι ≫ p) yV = VY.ι yV
          rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
        have hy_in_UY : y ∈ UY := by
          rw [← hpx]
          have : (p ⁻¹ᵁ VY).ι (inv (p ∣_ VY) yV) ∈ p ⁻¹ᵁ UY := by
            rw [hp_pre_UY]; exact hq_in_VZ
          exact this
        exact ⟨⟨y, hy_in_UY⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, by change ιY u = (UY.ι ≫ a) u; rw [haU]⟩
  have ha_pre_ιZ : a ⁻¹' Set.range ιZ = Set.range VY.ι := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      by_cases hy : y ∈ VY
      · exact ⟨⟨y, hy⟩, rfl⟩
      · have hyU : y ∈ UY := by
          have : y ∈ (UY ⊔ VY : Y.Opens) := by rw [hUY_sup_VY]; trivial
          exact this.resolve_right hy
        have hay : a y = ιY ⟨y, hyU⟩ := by
          change (UY.ι ≫ a) ⟨y, hyU⟩ = _
          rw [haU]
        have hmem : a y ∈ Set.range ιY ∩ Set.range ιZ := ⟨⟨⟨y, hyU⟩, hay.symm⟩, ⟨z, hz⟩⟩
        rw [← hrange_ιYZ] at hmem
        obtain ⟨x0, hx0⟩ := hmem
        have hpeq : (⟨y, hyU⟩ : UY) = pYZ x0 :=
          ιY.isOpenEmbedding.injective (hay.symm.trans (hx0.symm.trans (by rw [← Scheme.Hom.comp_apply, hwY])))
        have hpy : y = p x0.1 := by
          have := congrArg UY.ι hpeq
          change y = (pYZ ≫ UY.ι) x0 at this
          rw [Scheme.Hom.resLE_comp_ι] at this
          exact this
        exact ⟨⟨y, by rw [hpy]; exact x0.2.1⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨q_on_pVY (inv (p ∣_ VY) v), by
        change (inv (p ∣_ VY) ≫ q_on_pVY ≫ ιZ) v = (VY.ι ≫ a) v
        rw [haV]⟩
  have hb_pre_ιZ : b ⁻¹' Set.range ιZ = Set.range UZ.ι := by
    ext z
    constructor
    · rintro ⟨u, hu⟩
      by_cases hz : z ∈ UZ
      · exact ⟨⟨z, hz⟩, rfl⟩
      · have hzV : z ∈ VZ := by
          have : z ∈ (UZ ⊔ VZ : Z.Opens) := by rw [hUZ_sup_VZ]; trivial
          exact this.resolve_left hz
        let zV : VZ := ⟨z, hzV⟩
        have hbz : b z = ιY (p_on_qVZ (inv (q ∣_ VZ) zV)) := by
          change (VZ.ι ≫ b) zV = _
          rw [hbV]; rfl
        have hmem : b z ∈ Set.range ιY ∩ Set.range ιZ := ⟨⟨_, hbz.symm⟩, ⟨u, hu⟩⟩
        rw [← hrange_ιYZ] at hmem
        obtain ⟨x0, hx0⟩ := hmem
        have hpeq : p_on_qVZ (inv (q ∣_ VZ) zV) = pYZ x0 :=
          ιY.isOpenEmbedding.injective (hbz.symm.trans (hx0.symm.trans (by rw [← Scheme.Hom.comp_apply, hwY])))
        have hpx : p ((q ⁻¹ᵁ VZ).ι (inv (q ∣_ VZ) zV)) = p x0.1 := by
          have := congrArg UY.ι hpeq
          change (p_on_qVZ ≫ UY.ι) _ = (pYZ ≫ UY.ι) x0 at this
          rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι] at this
          exact this
        have hp_in_VY : p ((q ⁻¹ᵁ VZ).ι (inv (q ∣_ VZ) zV)) ∈ VY := by
          rw [hpx]; exact x0.2.1
        have hqz : q ((q ⁻¹ᵁ VZ).ι (inv (q ∣_ VZ) zV)) = z := by
          change (inv (q ∣_ VZ) ≫ (q ⁻¹ᵁ VZ).ι ≫ q) zV = VZ.ι zV
          rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
        have hz_in_UZ : z ∈ UZ := by
          rw [← hqz]
          have : (q ⁻¹ᵁ VZ).ι (inv (q ∣_ VZ) zV) ∈ q ⁻¹ᵁ UZ := by
            rw [hq_pre_UZ]; exact hp_in_VY
          exact this
        exact ⟨⟨z, hz_in_UZ⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, by change ιZ u = (UZ.ι ≫ b) u; rw [hbU]⟩
  have hb_pre_ιY : b ⁻¹' Set.range ιY = Set.range VZ.ι := by
    ext z
    constructor
    · rintro ⟨y, hy⟩
      by_cases hz : z ∈ VZ
      · exact ⟨⟨z, hz⟩, rfl⟩
      · have hzU : z ∈ UZ := by
          have : z ∈ (UZ ⊔ VZ : Z.Opens) := by rw [hUZ_sup_VZ]; trivial
          exact this.resolve_right hz
        have hbz : b z = ιZ ⟨z, hzU⟩ := by
          change (UZ.ι ≫ b) ⟨z, hzU⟩ = _
          rw [hbU]
        have hmem : b z ∈ Set.range ιY ∩ Set.range ιZ := ⟨⟨y, hy⟩, ⟨⟨z, hzU⟩, hbz.symm⟩⟩
        rw [← hrange_ιYZ] at hmem
        obtain ⟨x0, hx0⟩ := hmem
        have hqeq : (⟨z, hzU⟩ : UZ) = qYZ x0 :=
          ιZ.isOpenEmbedding.injective (hbz.symm.trans (hx0.symm.trans (by rw [← Scheme.Hom.comp_apply, hwZ])))
        have hqz : z = q x0.1 := by
          have := congrArg UZ.ι hqeq
          change z = (qYZ ≫ UZ.ι) x0 at this
          rw [Scheme.Hom.resLE_comp_ι] at this
          exact this
        exact ⟨⟨z, by rw [hqz]; exact x0.2.2⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨p_on_qVZ (inv (q ∣_ VZ) v), by
        change (inv (q ∣_ VZ) ≫ p_on_qVZ ≫ ιY) v = (VZ.ι ≫ b) v
        rw [hbV]⟩
  have hpb_aY : IsPullback (𝟙 UY.toScheme) UY.ι ιY a :=
    isPullback_of_preimage_range_eq (𝟙 _) UY.ι ιY a (by rw [Category.id_comp, haU]) ha_pre_ιY
  have hpb_aZ : IsPullback (inv (p ∣_ VY) ≫ q_on_pVY) VY.ι ιZ a :=
    isPullback_of_preimage_range_eq (inv (p ∣_ VY) ≫ q_on_pVY) VY.ι ιZ a
      (by rw [Category.assoc]; exact haV.symm) ha_pre_ιZ
  have hpb_bZ : IsPullback (𝟙 UZ.toScheme) UZ.ι ιZ b :=
    isPullback_of_preimage_range_eq (𝟙 _) UZ.ι ιZ b (by rw [Category.id_comp, hbU]) hb_pre_ιZ
  have hpb_bY : IsPullback (inv (q ∣_ VZ) ≫ p_on_qVZ) VZ.ι ιY b :=
    isPullback_of_preimage_range_eq (inv (q ∣_ VZ) ≫ p_on_qVZ) VZ.ι ιY b
      (by rw [Category.assoc]; exact hbV.symm) hb_pre_ιY
  -- Step 5: `IsPushout p q a b`.
  have hPushout : IsPushout p q a b := by
    let descC (s : PushoutCocone p q) : Cocone F :=
      { pt := s.pt
        ι :=
          { app := fun
              | none => UYZ.ι ≫ p ≫ s.inl
              | some false => UY.ι ≫ s.inl
              | some true => UZ.ι ≫ s.inr
            naturality := fun {i j} f => by
              rcases f with _ | bb
              · simp
              · cases bb
                · change pYZ ≫ UY.ι ≫ s.inl = (UYZ.ι ≫ p ≫ s.inl) ≫ 𝟙 s.pt
                  rw [Category.comp_id, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
                · change qYZ ≫ UZ.ι ≫ s.inr = (UYZ.ι ≫ p ≫ s.inl) ≫ 𝟙 s.pt
                  rw [Category.comp_id, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
                    ← s.condition] } }
    refine ⟨⟨hpa_eq_qb⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => colimit.desc F (descC s)) ?_ ?_ ?_⟩⟩
    · intro s
      apply 𝒰Y.hom_ext
      intro i
      cases i
      · change UY.ι ≫ a ≫ colimit.desc F (descC s) = UY.ι ≫ s.inl
        rw [← Category.assoc, haU]
        exact colimit.ι_desc (descC s) (some false)
      · change VY.ι ≫ a ≫ colimit.desc F (descC s) = VY.ι ≫ s.inl
        rw [← Category.assoc, haV]
        dsimp only [aV]
        have hdt : ιZ ≫ colimit.desc F (descC s) = UZ.ι ≫ s.inr :=
          colimit.ι_desc (descC s) (some true)
        rw [Category.assoc, Category.assoc, hdt, Scheme.Hom.resLE_comp_ι_assoc,
          ← s.condition, ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
    · intro s
      apply 𝒰Z.hom_ext
      intro i
      cases i
      · change UZ.ι ≫ b ≫ colimit.desc F (descC s) = UZ.ι ≫ s.inr
        rw [← Category.assoc, hbU]
        exact colimit.ι_desc (descC s) (some true)
      · change VZ.ι ≫ b ≫ colimit.desc F (descC s) = VZ.ι ≫ s.inr
        rw [← Category.assoc, hbV]
        dsimp only [bV]
        have hdf : ιY ≫ colimit.desc F (descC s) = UY.ι ≫ s.inl :=
          colimit.ι_desc (descC s) (some false)
        rw [Category.assoc, Category.assoc, hdf, Scheme.Hom.resLE_comp_ι_assoc,
          s.condition, ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
    · intro s m hml hmr
      apply 𝒰W.hom_ext
      intro i
      cases i
      · change ιY ≫ m = ιY ≫ colimit.desc F (descC s)
        rw [← haU, Category.assoc, hml, haU]
        exact (colimit.ι_desc (descC s) (some false)).symm
      · change ιZ ≫ m = ιZ ≫ colimit.desc F (descC s)
        rw [← hbU, Category.assoc, hmr, hbU]
        exact (colimit.ι_desc (descC s) (some true)).symm
  -- Step 6: `IsProper a` and `IsProper b`.
  have hfac_q_on_pVY : q_on_pVY = (opensIsoOfEq hq_pre_UZ.symm).hom ≫ (q ∣_ UZ) := by
    rw [← cancel_mono UZ.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, opensIsoOfEq_hom_ι]
  have hfac_p_on_qVZ : p_on_qVZ = (opensIsoOfEq hp_pre_UY.symm).hom ≫ (p ∣_ UY) := by
    rw [← cancel_mono UY.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, opensIsoOfEq_hom_ι]
  have hProper_q_on_pVY : IsProper q_on_pVY := by rw [hfac_q_on_pVY]; infer_instance
  have hProper_p_on_qVZ : IsProper p_on_qVZ := by rw [hfac_p_on_qVZ]; infer_instance
  have hProper_a : IsProper a := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) 𝒰W fun i => ?_
    cases i
    · exact morphismProperty_pullback_snd_of_isPullback (P := @IsProper) hpb_aY.flip inferInstance
    · have : IsProper (inv (p ∣_ VY) ≫ q_on_pVY) := inferInstance
      exact morphismProperty_pullback_snd_of_isPullback (P := @IsProper) hpb_aZ.flip inferInstance
  have hProper_b : IsProper b := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) 𝒰W fun i => ?_
    cases i
    · have : IsProper (inv (q ∣_ VZ) ≫ p_on_qVZ) := inferInstance
      exact morphismProperty_pullback_snd_of_isPullback (P := @IsProper) hpb_bY.flip inferInstance
    · exact morphismProperty_pullback_snd_of_isPullback (P := @IsProper) hpb_bZ.flip inferInstance
  -- Step 7: `IsProper ω` (universally closed + locally of finite type + separated).
  have ha_surj : Function.Surjective a := by
    intro w
    rcases hW_cover_pts w with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨UY.ι y, by change (UY.ι ≫ a) y = ιY y; rw [haU]⟩
    · obtain ⟨x, hx⟩ := hq_surj z.1
      refine ⟨p x, ?_⟩
      change (p ≫ a) x = ιZ z
      rw [hpa_eq_qb, Scheme.Hom.comp_apply, hx]
      change (UZ.ι ≫ b) z = ιZ z
      rw [hbU]
  have : Surjective (p ≫ a) := ⟨ha_surj.comp hp_surj⟩
  have hUnivClosed_ω : UniversallyClosed ω := by
    have : UniversallyClosed ((p ≫ a) ≫ ω) := by
      rw [Category.assoc, haω, hpπ]
      infer_instance
    exact UniversallyClosed.of_comp_surjective (p ≫ a) ω
  have hLFT_ω : LocallyOfFiniteType ω := by
    have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{0}) 𝒰W fun i => ?_
    cases i
    · change LocallyOfFiniteType (ιY ≫ ω)
      rw [hωY]; infer_instance
    · change LocallyOfFiniteType (ιZ ≫ ω)
      rw [hωZ]; infer_instance
  have hSep_ω : IsSeparated ω := by
    constructor
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
      (Scheme.Pullback.openCoverOfLeftRight 𝒰W 𝒰W ω ω) fun ij => ?_
    rcases ij with ⟨i, j⟩
    have hCross_eq : pYZ ≫ (ιY ≫ ω) = qYZ ≫ (ιZ ≫ ω) := by
      rw [← Category.assoc, hwY, ← hwZ, Category.assoc]
    have hCross : IsClosedImmersion (pullback.lift pYZ qYZ hCross_eq) := by
      let pq : X ⟶ pullback υ ζ := pullback.lift p q (hpπ.trans hqπ.symm)
      have hProper_pq : IsProper pq := by
        have : IsProper (pq ≫ pullback.fst υ ζ) := by
          rw [pullback.lift_fst]; infer_instance
        exact IsProper.of_comp pq (pullback.fst υ ζ)
      let openProd : pullback (ιY ≫ ω) (ιZ ≫ ω) ⟶ pullback υ ζ :=
        pullback.map (ιY ≫ ω) (ιZ ≫ ω) υ ζ UY.ι UZ.ι (𝟙 S)
          (by rw [Category.comp_id, hωY]) (by rw [Category.comp_id, hωZ])
      let pqYZ : UYZ.toScheme ⟶ pullback (ιY ≫ ω) (ιZ ≫ ω) :=
        pullback.lift pYZ qYZ hCross_eq
      have hsq_pq : pqYZ ≫ openProd = UYZ.ι ≫ pq := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.assoc, pullback.lift_fst, Scheme.Hom.resLE_comp_ι]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.assoc, pullback.lift_snd, Scheme.Hom.resLE_comp_ι]
      have hpb_pq : IsPullback pqYZ UYZ.ι openProd pq := by
        have hsub (s : PullbackCone openProd pq) : Set.range s.snd ⊆ Set.range UYZ.ι := by
          rintro _ ⟨t, rfl⟩
          rw [Scheme.Opens.range_ι]
          have h1 := congrArg (fun f : s.pt ⟶ pullback υ ζ => (f ≫ pullback.fst υ ζ) t) s.condition
          have h2 := congrArg (fun f : s.pt ⟶ pullback υ ζ => (f ≫ pullback.snd υ ζ) t) s.condition
          simp only [Category.assoc, openProd, pq, pullback.lift_fst, pullback.lift_snd] at h1 h2
          have hp_in : p (s.snd t) ∈ UY := by
            change (s.snd ≫ p) t ∈ UY
            rw [← h1]
            exact ((s.fst ≫ pullback.fst _ _) t).2
          have hq_in : q (s.snd t) ∈ UZ := by
            change (s.snd ≫ q) t ∈ UZ
            rw [← h2]
            exact ((s.fst ≫ pullback.snd _ _) t).2
          have hmem1 : s.snd t ∈ p ⁻¹ᵁ VY := by rw [← hq_pre_UZ]; exact hq_in
          have hmem2 : s.snd t ∈ q ⁻¹ᵁ VZ := by rw [← hp_pre_UY]; exact hp_in
          exact ⟨hmem1, hmem2⟩
        refine ⟨⟨hsq_pq⟩, ⟨PullbackCone.IsLimit.mk _
          (fun s => IsOpenImmersion.lift UYZ.ι s.snd (hsub s)) ?_ ?_ ?_⟩⟩
        · intro s
          apply pullback.hom_ext
          · rw [← cancel_mono UY.ι, Category.assoc, Category.assoc]
            change IsOpenImmersion.lift UYZ.ι s.snd (hsub s) ≫
              (pullback.lift pYZ qYZ hCross_eq ≫ pullback.fst _ _) ≫ UY.ι = _
            rw [pullback.lift_fst, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
              IsOpenImmersion.lift_fac]
            have h1 := congrArg (· ≫ pullback.fst υ ζ) s.condition
            simp only [Category.assoc, openProd, pq, pullback.lift_fst] at h1
            exact h1.symm
          · rw [← cancel_mono UZ.ι, Category.assoc, Category.assoc]
            change IsOpenImmersion.lift UYZ.ι s.snd (hsub s) ≫
              (pullback.lift pYZ qYZ hCross_eq ≫ pullback.snd _ _) ≫ UZ.ι = _
            rw [pullback.lift_snd, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
              IsOpenImmersion.lift_fac]
            have h2 := congrArg (· ≫ pullback.snd υ ζ) s.condition
            simp only [Category.assoc, openProd, pq, pullback.lift_snd] at h2
            exact h2.symm
        · intro s
          exact IsOpenImmersion.lift_fac UYZ.ι s.snd (hsub s)
        · intro s m _ hm₂
          rw [← cancel_mono UYZ.ι, hm₂, IsOpenImmersion.lift_fac]
      have hProper_pqYZ : IsProper pqYZ :=
        MorphismProperty.of_isPullback hpb_pq.flip hProper_pq
      have hClosed_pqYZ : IsClosed (Set.range pqYZ) := pqYZ.isClosedMap.isClosed_range
      have hpb_diag := isPullback_diagonal_of_isPullback pYZ qYZ ιY ιZ ω hisPb_ιY_ιZ
      have hPre_pqYZ : IsPreimmersion pqYZ :=
        MorphismProperty.of_isPullback hpb_diag
          (inferInstance : IsPreimmersion (pullback.diagonal ω))
      exact IsClosedImmersion.of_isPreimmersion pqYZ hClosed_pqYZ
    cases i <;> cases j
    · have hpb := isPullback_diagonal_of_mono ιY ω
      have hsepY : IsSeparated (ιY ≫ ω) := by rw [hωY]; infer_instance
      exact morphismProperty_pullback_snd_of_isPullback (P := @IsClosedImmersion) hpb
        hsepY.isClosedImmersion_diagonal
    · have hpb := isPullback_diagonal_of_isPullback pYZ qYZ ιY ιZ ω hisPb_ιY_ιZ
      exact morphismProperty_pullback_snd_of_isPullback (P := @IsClosedImmersion) hpb hCross
    · have hpb := isPullback_diagonal_of_isPullback qYZ pYZ ιZ ιY ω hisPb_ιY_ιZ.flip
      have hCross_eq' : qYZ ≫ (ιZ ≫ ω) = pYZ ≫ (ιY ≫ ω) := hCross_eq.symm
      have hCross' : IsClosedImmersion (pullback.lift qYZ pYZ hCross_eq') := by
        have hsymm : pullback.lift qYZ pYZ hCross_eq' =
            pullback.lift pYZ qYZ hCross_eq ≫ (pullbackSymmetry (ιY ≫ ω) (ιZ ≫ ω)).hom := by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
          · rw [pullback.lift_snd, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst]
        rw [hsymm]
        have : IsClosedImmersion (pullback.lift pYZ qYZ hCross_eq) := hCross
        infer_instance
      exact morphismProperty_pullback_snd_of_isPullback (P := @IsClosedImmersion) hpb hCross'
    · have hpb := isPullback_diagonal_of_mono ιZ ω
      have hsepZ : IsSeparated (ιZ ≫ ω) := by rw [hωZ]; infer_instance
      exact morphismProperty_pullback_snd_of_isPullback (P := @IsClosedImmersion) hpb
        hsepZ.isClosedImmersion_diagonal
  have hProper_ω : IsProper ω := {}
  -- Step 8: `normalIntegralVariety W` and `birationalMorphism a`.
  have hη_not_Ep : genericPoint X ∉ Ep := genericPoint_notMem_exceptionalLocus p birp
  have hη_not_Eq : genericPoint X ∉ Eq := genericPoint_notMem_exceptionalLocus q birq
  have hη_UYZ : genericPoint X ∈ UYZ := by
    refine ⟨?_, ?_⟩
    · by_contra h; exact hη_not_Ep ((mem_exceptionalLocus_iff p _).mpr h)
    · by_contra h; exact hη_not_Eq ((mem_exceptionalLocus_iff q _).mpr h)
  let ηUYZ : UYZ := ⟨genericPoint X, hη_UYZ⟩
  have hUY_ne : Nonempty UY := ⟨pYZ ηUYZ⟩
  have hUZ_ne : Nonempty UZ := ⟨qYZ ηUYZ⟩
  have hW_ne : Nonempty W := ⟨ιYZ ηUYZ⟩
  have hIrr_W : IrreducibleSpace W := by
    refine { toNonempty := hW_ne, isPreirreducible_univ := ?_ }
    have hpreY : IsPreirreducible (Set.range ιY) := by
      have : AlgebraicGeometry.IsIntegral UY := inferInstance
      have h := (PreirreducibleSpace.isPreirreducible_univ (X := UY)).image ιY ιY.continuous.continuousOn
      simpa [Set.image_univ] using h
    have hpreZ : IsPreirreducible (Set.range ιZ) := by
      have : AlgebraicGeometry.IsIntegral UZ := inferInstance
      have h := (PreirreducibleSpace.isPreirreducible_univ (X := UZ)).image ιZ ιZ.continuous.continuousOn
      simpa [Set.image_univ] using h
    have hunion : Set.range ιY ∪ Set.range ιZ = Set.univ := by
      ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]; exact hW_cover_pts w
    rw [← hunion]
    intro u v hu hv hne_u hne_v
    have hmem_inter : ιYZ ηUYZ ∈ Set.range ιY ∩ Set.range ιZ := by
      rw [← hrange_ιYZ]; exact ⟨ηUYZ, rfl⟩
    have hopenY : IsOpen (Set.range ιY) := ιY.isOpenEmbedding.isOpen_range
    have hopenZ : IsOpen (Set.range ιZ) := ιZ.isOpenEmbedding.isOpen_range
    have huY : (Set.range ιY ∩ u).Nonempty := by
      rcases hne_u with ⟨w, hw, hwu⟩
      rcases hw with hwY | hwZ
      · exact ⟨w, hwY, hwu⟩
      · obtain ⟨w', hw'Z, hw'u, hw'Y⟩ :=
          hpreZ u (Set.range ιY) hu hopenY ⟨w, hwZ, hwu⟩ ⟨ιYZ ηUYZ, hmem_inter.2, hmem_inter.1⟩
        exact ⟨w', hw'Y, hw'u⟩
    have hvY : (Set.range ιY ∩ v).Nonempty := by
      rcases hne_v with ⟨w, hw, hwv⟩
      rcases hw with hwY | hwZ
      · exact ⟨w, hwY, hwv⟩
      · obtain ⟨w', hw'Z, hw'v, hw'Y⟩ :=
          hpreZ v (Set.range ιY) hv hopenY ⟨w, hwZ, hwv⟩ ⟨ιYZ ηUYZ, hmem_inter.2, hmem_inter.1⟩
        exact ⟨w', hw'Y, hw'v⟩
    obtain ⟨w, hwY, hwu, hwv⟩ := hpreY u v hu hv huY hvY
    exact ⟨w, Or.inl hwY, hwu, hwv⟩
  have hRed_W : IsReduced W := by
    have hred : ∀ i : 𝒰W.I₀, IsReduced (𝒰W.X i) := fun i => by
      cases i
      · change IsReduced UY; infer_instance
      · change IsReduced UZ; infer_instance
    exact @IsReduced.of_openCover W 𝒰W hred
  have hInt_W : AlgebraicGeometry.IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have hNormal_W : normalIntegralVariety W := by
    refine ⟨hInt_W, fun w => ?_⟩
    rcases hW_cover_pts w with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · have : IsIso (ιY.stalkMap y) := isIso_stalkMap_of_openImmersion ιY y
      have : IsIso (UY.ι.stalkMap y) := isIso_stalkMap_of_openImmersion UY.ι y
      let e1 : W.presheaf.stalk (ιY y) ≃+* UY.toScheme.presheaf.stalk y :=
        (asIso (ιY.stalkMap y)).commRingCatIsoToRingEquiv
      let e2 : Y.presheaf.stalk (UY.ι y) ≃+* UY.toScheme.presheaf.stalk y :=
        (asIso (UY.ι.stalkMap y)).commRingCatIsoToRingEquiv
      let e : Y.presheaf.stalk (UY.ι y) ≃+* W.presheaf.stalk (ιY y) := e2.trans e1.symm
      have : IsDomain (Y.presheaf.stalk (UY.ι y)) := (normalY.2 (UY.ι y)).1
      have : IsIntegrallyClosed (Y.presheaf.stalk (UY.ι y)) := (normalY.2 (UY.ι y)).2
      have : IsDomain (W.presheaf.stalk (ιY y)) := e.symm.toMulEquiv.isDomain _
      exact ⟨inferInstance, isIntegrallyClosed_of_ringEquiv e⟩
    · have : IsIso (ιZ.stalkMap z) := isIso_stalkMap_of_openImmersion ιZ z
      have : IsIso (UZ.ι.stalkMap z) := isIso_stalkMap_of_openImmersion UZ.ι z
      let e1 : W.presheaf.stalk (ιZ z) ≃+* UZ.toScheme.presheaf.stalk z :=
        (asIso (ιZ.stalkMap z)).commRingCatIsoToRingEquiv
      let e2 : Z.presheaf.stalk (UZ.ι z) ≃+* UZ.toScheme.presheaf.stalk z :=
        (asIso (UZ.ι.stalkMap z)).commRingCatIsoToRingEquiv
      let e : Z.presheaf.stalk (UZ.ι z) ≃+* W.presheaf.stalk (ιZ z) := e2.trans e1.symm
      have : IsDomain (Z.presheaf.stalk (UZ.ι z)) := (normalZ.2 (UZ.ι z)).1
      have : IsIntegrallyClosed (Z.presheaf.stalk (UZ.ι z)) := (normalZ.2 (UZ.ι z)).2
      have : IsDomain (W.presheaf.stalk (ιZ z)) := e.symm.toMulEquiv.isDomain _
      exact ⟨inferInstance, isIntegrallyClosed_of_ringEquiv e⟩
  have hBir_a : birationalMorphism a := by
    have hUY_dense : Dense (UY : Set Y) :=
      UY.isOpen.dense ⟨(pYZ ηUYZ).1, (pYZ ηUYZ).2⟩
    have hιY_dense : Dense (ιY.opensRange : Set W) :=
      ιY.opensRange.isOpen.dense ⟨ιY (pYZ ηUYZ), ⟨pYZ ηUYZ, rfl⟩⟩
    refine ⟨Scheme.PartialIso.mk UY hUY_dense ιY.opensRange hιY_dense ιY.isoOpensRange, ?_⟩
    simp only [haU, Scheme.Hom.isoOpensRange_hom_ι]
  -- Step 9: Exceptional loci identities `p ⁻¹' exceptionalLocus a = Eq` and
  -- `exceptionalLocus (p ≫ a) = Ep ∪ Eq`.
  have ha_iso_ιY : IsIso (a ∣_ ιY.opensRange) := by
    have hsq : (𝟙 UY.toScheme ≫ ιY.isoOpensRange.hom) ≫ ιY.opensRange.ι = UY.ι ≫ a := by
      rw [Category.id_comp, Scheme.Hom.isoOpensRange_hom_ι, haU]
    have hpre : a ⁻¹' Set.range ιY.opensRange.ι = Set.range UY.ι := by
      rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange]; exact ha_pre_ιY
    have hpb := isPullback_of_preimage_range_eq (𝟙 _ ≫ ιY.isoOpensRange.hom) UY.ι ιY.opensRange.ι a hsq hpre
    have hpb' := isPullback_morphismRestrict a ιY.opensRange
    exact morphismProperty_fst_of_isPullback (P := MorphismProperty.isomorphisms Scheme)
      hpb hpb' inferInstance
  have hExc_a : exceptionalLocus a = p '' Eq := by
    ext y
    constructor
    · intro hy
      by_contra hnot
      have hyU : y ∈ UY := hnot
      have hay : a y ∈ ιY.opensRange := ⟨⟨y, hyU⟩, by change ιY ⟨y, hyU⟩ = (UY.ι ≫ a) ⟨y, hyU⟩; rw [haU]⟩
      exact hy ⟨ιY.opensRange, hay, ha_iso_ιY⟩
    · rintro ⟨x, hxEq, rfl⟩
      intro ⟨O, haO, hIsoO⟩
      let O' : W.Opens := O ⊓ ιZ.opensRange
      have hx_not_Ep : x ∉ Ep := Set.disjoint_right.mp hdisj hxEq
      have hpx_VY : p x ∈ VY := by
        by_contra h; exact hx_not_Ep ((mem_exceptionalLocus_iff p x).mpr h)
      have hqx_UZ : q x ∈ UZ := by
        have : x ∈ q ⁻¹ᵁ UZ := by rw [hq_pre_UZ]; exact hpx_VY
        exact this
      have hιZ_eq_apx : ιZ ⟨q x, hqx_UZ⟩ = a (p x) := by
        rw [← hbU]
        change (UZ.ι ≫ b) ⟨q x, hqx_UZ⟩ = (p ≫ a) x
        rw [hpa_eq_qb]; rfl
      have ha_in_ιZ : a (p x) ∈ ιZ.opensRange := ⟨⟨q x, hqx_UZ⟩, hιZ_eq_apx⟩
      have haO' : a (p x) ∈ O' := ⟨haO, ha_in_ιZ⟩
      have hIsoO' : IsIso (a ∣_ O') := isIso_morphismRestrict_of_le a inf_le_left
      let OZ : Z.Opens := UZ.ι ''ᵁ (ιZ ⁻¹ᵁ O')
      have hqx_OZ : q x ∈ OZ := ⟨⟨q x, hqx_UZ⟩, by change ιZ ⟨q x, hqx_UZ⟩ ∈ O'; rwa [hιZ_eq_apx], rfl⟩
      have hIso_qOZ : IsIso (q ∣_ OZ) := by
        have h1 : IsIso ((inv (p ∣_ VY) ≫ q_on_pVY) ∣_ (ιZ ⁻¹ᵁ O')) :=
          isIso_restrict_of_isPullback_open hpb_aZ inf_le_right
        let eIso : VY.toScheme ≅ (q ⁻¹ᵁ UZ).toScheme :=
          (asIso (p ∣_ VY)).symm.trans (opensIsoOfEq hq_pre_UZ.symm)
        have hfac_full : inv (p ∣_ VY) ≫ q_on_pVY = eIso.hom ≫ (q ∣_ UZ) := by
          dsimp only [eIso]
          rw [hfac_q_on_pVY, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
        have h2 : IsIso ((q ∣_ UZ) ∣_ (ιZ ⁻¹ᵁ O')) := by
          have h1' : IsIso ((eIso.hom ≫ (q ∣_ UZ)) ∣_ (ιZ ⁻¹ᵁ O')) := by
            rw [← hfac_full]; exact h1
          have hpb_e' := isPullback_morphismRestrict (eIso.hom ≫ (q ∣_ UZ)) (ιZ ⁻¹ᵁ O')
          have hpb_q' := isPullback_morphismRestrict (q ∣_ UZ) (ιZ ⁻¹ᵁ O')
          have hsq_iso :
              IsPullback ((q ∣_ UZ) ∣_ (ιZ ⁻¹ᵁ O'))
                (((q ∣_ UZ) ⁻¹ᵁ (ιZ ⁻¹ᵁ O')).ι ≫ eIso.inv)
                (ιZ ⁻¹ᵁ O').ι (eIso.hom ≫ (q ∣_ UZ)) := by
            refine ⟨⟨by rw [Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι]⟩,
              ⟨PullbackCone.IsLimit.mk _
                (fun s => hpb_q'.lift s.fst (s.snd ≫ eIso.hom) (by rw [Category.assoc]; exact s.condition))
                ?_ ?_ ?_⟩⟩
            · intro s; exact hpb_q'.lift_fst _ _ _
            · intro s; rw [← Category.assoc, IsPullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
            · intro s m hm1 hm2
              apply hpb_q'.hom_ext
              · rw [IsPullback.lift_fst]; exact hm1
              · rw [IsPullback.lift_snd, ← hm2, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact morphismProperty_fst_of_isPullback (P := MorphismProperty.isomorphisms Scheme)
            hpb_e' hsq_iso h1'
        exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
          (morphismRestrictRestrict q UZ (ιZ ⁻¹ᵁ O'))).mp h2
      exact hxEq ⟨OZ, hqx_OZ, hIso_qOZ⟩
  have hp_pre_Exc_a : p ⁻¹' exceptionalLocus a = Eq := by
    rw [hExc_a]; exact hp_pre_Eq
  have hExc_pa : exceptionalLocus (p ≫ a) = Ep ∪ Eq := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      have hx_not_Ep : x ∉ Ep := fun h => hnot (Or.inl h)
      have hx_not_Eq : x ∉ Eq := fun h => hnot (Or.inr h)
      have hx_UYZ : x ∈ UYZ := by
        refine ⟨?_, ?_⟩
        · by_contra h; exact hx_not_Ep ((mem_exceptionalLocus_iff p x).mpr h)
        · by_contra h; exact hx_not_Eq ((mem_exceptionalLocus_iff q x).mpr h)
      have hpa_in : (p ≫ a) x ∈ ιYZ.opensRange := by
        refine ⟨⟨x, hx_UYZ⟩, ?_⟩
        rw [← hwY, ← haU, ← Category.assoc, Scheme.Hom.resLE_comp_ι]; rfl
      have hpa_pre_ιYZ : (p ≫ a) ⁻¹' Set.range ιYZ = Set.range UYZ.ι := by
        ext x'
        constructor
        · rintro ⟨x0, hx0⟩
          have hmem : (p ≫ a) x' ∈ Set.range ιY ∩ Set.range ιZ := by
            rw [← hrange_ιYZ]; exact ⟨x0, hx0⟩
          have hpx'U : p x' ∈ Set.range UY.ι := by
            rw [← ha_pre_ιY]; exact hmem.1
          have hpx'V : p x' ∈ Set.range VY.ι := by
            rw [← ha_pre_ιZ]; exact hmem.2
          rw [Scheme.Opens.range_ι] at hpx'U hpx'V
          have hx'UYZ : x' ∈ UYZ := by rw [hp_pre_UYZ]; exact ⟨hpx'U, hpx'V⟩
          exact ⟨⟨x', hx'UYZ⟩, rfl⟩
        · rintro ⟨u, rfl⟩
          exact ⟨u, by
            change ιYZ u = (UYZ.ι ≫ p ≫ a) u
            rw [← hwY, ← haU, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]⟩
      have hsq_pa : (𝟙 UYZ.toScheme ≫ ιYZ.isoOpensRange.hom) ≫ ιYZ.opensRange.ι = UYZ.ι ≫ (p ≫ a) := by
        rw [Category.id_comp, Scheme.Hom.isoOpensRange_hom_ι, ← hwY, ← haU, ← Category.assoc,
          Scheme.Hom.resLE_comp_ι, Category.assoc]
      have hpb_pa := isPullback_of_preimage_range_eq (𝟙 _ ≫ ιYZ.isoOpensRange.hom) UYZ.ι
        ιYZ.opensRange.ι (p ≫ a) hsq_pa (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange]; exact hpa_pre_ιYZ)
      have hIso_pa : IsIso ((p ≫ a) ∣_ ιYZ.opensRange) := by
        have hpb' := isPullback_morphismRestrict (p ≫ a) ιYZ.opensRange
        exact morphismProperty_fst_of_isPullback (P := MorphismProperty.isomorphisms Scheme)
          hpb_pa hpb' inferInstance
      exact hx ⟨ιYZ.opensRange, hpa_in, hIso_pa⟩
    · intro hx
      rcases hx with hxEp | hxEq
      · intro ⟨O, hO, hIsoO⟩
        let O' : W.Opens := O ⊓ ιY.opensRange
        have hx_not_Eq : x ∉ Eq := Set.disjoint_left.mp hdisj hxEp
        have hpx_UY : p x ∈ UY := by
          intro hmem
          have : x ∈ p ⁻¹' (p '' Eq) := hmem
          rw [hp_pre_Eq] at this
          exact hx_not_Eq this
        have hιY_eq_pax : ιY ⟨p x, hpx_UY⟩ = (p ≫ a) x := by
          rw [← haU]; rfl
        have hpa_in_ιY : (p ≫ a) x ∈ ιY.opensRange := ⟨⟨p x, hpx_UY⟩, hιY_eq_pax⟩
        have hpaO' : (p ≫ a) x ∈ O' := ⟨hO, hpa_in_ιY⟩
        have hIsoO' : IsIso ((p ≫ a) ∣_ O') := isIso_morphismRestrict_of_le (p ≫ a) inf_le_left
        have hpb_paY : IsPullback (p ∣_ UY) (p ⁻¹ᵁ UY).ι ιY (p ≫ a) := by
          have h1 := (isPullback_morphismRestrict p UY).paste_horiz hpb_aY
          simpa only [Category.comp_id] using h1
        have hIso_pU : IsIso ((p ∣_ UY) ∣_ (ιY ⁻¹ᵁ O')) :=
          isIso_restrict_of_isPullback_open hpb_paY inf_le_right
        let OY : Y.Opens := UY.ι ''ᵁ (ιY ⁻¹ᵁ O')
        have hpx_OY : p x ∈ OY := ⟨⟨p x, hpx_UY⟩, by change ιY ⟨p x, hpx_UY⟩ ∈ O'; rwa [hιY_eq_pax], rfl⟩
        have hIso_pOY : IsIso (p ∣_ OY) :=
          (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
            (morphismRestrictRestrict p UY (ιY ⁻¹ᵁ O'))).mp hIso_pU
        exact hxEp ⟨OY, hpx_OY, hIso_pOY⟩
      · intro ⟨O, hO, hIsoO⟩
        let O' : W.Opens := O ⊓ ιZ.opensRange
        have hx_not_Ep : x ∉ Ep := Set.disjoint_right.mp hdisj hxEq
        have hqx_UZ : q x ∈ UZ := by
          intro hmem
          have : x ∈ q ⁻¹' (q '' Ep) := hmem
          rw [hq_pre_Ep] at this
          exact hx_not_Ep this
        have hιZ_eq_pax : ιZ ⟨q x, hqx_UZ⟩ = (p ≫ a) x := by
          rw [← hbU, hpa_eq_qb]; rfl
        have hqb_in_ιZ : (p ≫ a) x ∈ ιZ.opensRange := ⟨⟨q x, hqx_UZ⟩, hιZ_eq_pax⟩
        have hqbO' : (p ≫ a) x ∈ O' := ⟨hO, hqb_in_ιZ⟩
        have hIsoO' : IsIso ((q ≫ b) ∣_ O') := by
          rw [← hpa_eq_qb]; exact isIso_morphismRestrict_of_le (p ≫ a) inf_le_left
        have hpb_qbZ : IsPullback (q ∣_ UZ) (q ⁻¹ᵁ UZ).ι ιZ (q ≫ b) := by
          have h1 := (isPullback_morphismRestrict q UZ).paste_horiz hpb_bZ
          simpa only [Category.comp_id] using h1
        have hIso_qU : IsIso ((q ∣_ UZ) ∣_ (ιZ ⁻¹ᵁ O')) :=
          isIso_restrict_of_isPullback_open hpb_qbZ inf_le_right
        let OZ : Z.Opens := UZ.ι ''ᵁ (ιZ ⁻¹ᵁ O')
        have hqx_OZ : q x ∈ OZ := ⟨⟨q x, hqx_UZ⟩, by change ιZ ⟨q x, hqx_UZ⟩ ∈ O'; rwa [hιZ_eq_pax], rfl⟩
        have hIso_qOZ : IsIso (q ∣_ OZ) :=
          (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
            (morphismRestrictRestrict q UZ (ιZ ⁻¹ᵁ O'))).mp hIso_qU
        exact hxEq ⟨OZ, hqx_OZ, hIso_qOZ⟩
  -- Step 10: Closed immersion preservation for `j : C ⟶ X` with `Set.range j ⊆ Eq`.
  have hClosedEmb : ∀ (C : Scheme.{0}) (j : C ⟶ X), IsClosedImmersion j →
      Set.range j ⊆ Eq → IsClosedImmersion (j ≫ p) := by
    intro C j hj hsub
    have hsub_VY : Set.range j ⊆ Set.range (p ⁻¹ᵁ VY).ι := by
      intro x hx
      rw [Scheme.Opens.range_ι]
      have hxEq : x ∈ Eq := hsub hx
      have hx_not_Ep : x ∉ Ep := Set.disjoint_right.mp hdisj hxEq
      by_contra h
      exact hx_not_Ep ((mem_exceptionalLocus_iff p x).mpr h)
    let j' : C ⟶ (p ⁻¹ᵁ VY).toScheme := IsOpenImmersion.lift (p ⁻¹ᵁ VY).ι j hsub_VY
    have hj'_fac : j' ≫ (p ⁻¹ᵁ VY).ι = j := IsOpenImmersion.lift_fac _ _ hsub_VY
    have : IsPreimmersion j' := by
      have : IsPreimmersion (j' ≫ (p ⁻¹ᵁ VY).ι) := by rw [hj'_fac]; infer_instance
      exact IsPreimmersion.of_comp j' (p ⁻¹ᵁ VY).ι
    have : IsPreimmersion (j ≫ p) := by
      have heq : j ≫ p = j' ≫ (p ∣_ VY) ≫ VY.ι := by
        rw [morphismRestrict_ι, ← Category.assoc, hj'_fac]
      rw [heq]
      infer_instance
    have hClosed_range : IsClosed (Set.range (j ≫ p)) := by
      have hr : Set.range (j ≫ p) = p '' Set.range j := by
        ext y; simp
      rw [hr]
      exact p.isClosedMap _ j.isClosedEmbedding.isClosed_range
    exact IsClosedImmersion.of_isPreimmersion (j ≫ p) hClosed_range
  exact ⟨W, ω, a, b, hPushout, haω, hNormal_W, hProper_ω, hProper_a, hProper_b,
    hBir_a, hExc_pa, hp_pre_Exc_a, hClosedEmb⟩

end Gluing

end

end MO501788H2

theorem OMA.solution : OMA.R_mo_501788_R1.H2 := MO501788H2.proof_H2
