import OMAStatements.S_mo_342880

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OMA.S_mo_342880

universe u

namespace OMA.Mo342880

@[simp]
lemma projection_fst {S T T' X : Scheme.{u}} (x : X ⟶ S)
    {t : T ⟶ S} {t' : T' ⟶ S} (r : T' ⟶ T) (hr : r ≫ t = t') :
    baseChangeProjection x r hr ≫ pullback.fst x t = pullback.fst x t' := by
  simp only [baseChangeProjection, pullback.map, pullback.lift_fst, Category.comp_id]

@[simp]
lemma projection_snd {S T T' X : Scheme.{u}} (x : X ⟶ S)
    {t : T ⟶ S} {t' : T' ⟶ S} (r : T' ⟶ T) (hr : r ≫ t = t') :
    baseChangeProjection x r hr ≫ pullback.snd x t = pullback.snd x t' ≫ r := by
  simp only [baseChangeProjection, pullback.map, pullback.lift_snd]

lemma restriction_of_fst {S T T' X Y : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S)
    {t : T ⟶ S} {t' : T' ⟶ S} {r : T' ⟶ T} (hr : r ≫ t = t')
    {f : pullback x t' ⟶ pullback y t'} {g : pullback x t ⟶ pullback y t}
    (hf : IsOverBase x y t' f) (hg : IsOverBase x y t g)
    (e : f ≫ pullback.fst y t' = baseChangeProjection x r hr ≫ g ≫ pullback.fst y t) :
    IsRestriction x y t' t f g := by
  refine ⟨r, hr, ?_⟩
  apply pullback.hom_ext
  · simpa only [Category.assoc, projection_fst] using e
  · simp only [IsOverBase] at hf hg
    calc
      (f ≫ baseChangeProjection y r hr) ≫ pullback.snd y t =
          (f ≫ pullback.snd y t') ≫ r := by simp [Category.assoc]
      _ = pullback.snd x t' ≫ r := by rw [hf]
      _ = (baseChangeProjection x r hr ≫ g) ≫ pullback.snd y t := by
        simp only [Category.assoc, hg, projection_snd]


instance liftedDomain : IsDomain (ULift.{u} ℤ) :=
  Function.Injective.isDomain (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) ULift.ringEquiv.injective

abbrev eta : ↥integerSpectrum.{u} :=
  (⊥ : PrimeSpectrum (ULift.{u} ℤ))

lemma primeCompl_map :
    Submonoid.map (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toMonoidHom
      ((⊥ : PrimeSpectrum (ULift.{u} ℤ)).asIdeal.primeCompl) =
        (⊥ : PrimeSpectrum ℤ).asIdeal.primeCompl := by
  let e : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  ext z
  change (∃ w, w ∉ (⊥ : PrimeSpectrum (ULift.{u} ℤ)).asIdeal ∧ e w = z) ↔
    z ∉ (⊥ : PrimeSpectrum ℤ).asIdeal
  simp only [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (map_ne_zero_iff e e.injective).2 hw
  · intro hz
    exact ⟨e.symm z, (map_ne_zero_iff e.symm e.symm.injective).2 hz, e.apply_symm_apply z⟩

noncomputable def stalkEquiv :
    (integerSpectrum.{u}.presheaf.stalk eta : Type u) ≃+* ULift.{u} ℚ := by
  letI : IsLocalization (⊥ : PrimeSpectrum ℤ).asIdeal.primeCompl ℚ := by
    simpa only [PrimeSpectrum.asIdeal_bot, Ideal.primeCompl_bot] using
      (inferInstance : IsFractionRing ℤ ℚ)
  let R := ULift.{u} ℤ
  let p : PrimeSpectrum R := ⊥
  let L : Type u := (structurePresheafInCommRingCat R).stalk p
  letI : Algebra R L :=
    StructureSheaf.instAlgebraCarrierStalkCommRingCatStructurePresheafInCommRingCat p
  letI : IsLocalization p.asIdeal.primeCompl L :=
    StructureSheaf.instAtPrimeCarrierStalkCommRingCatStructurePresheafInCommRingCatAsIdeal p
  let e : R ≃+* ℤ := ULift.ringEquiv
  exact (IsLocalization.ringEquivOfRingEquiv (M := p.asIdeal.primeCompl) L
    ℚ e primeCompl_map).trans ULift.ringEquiv.symm

noncomputable def genericIso :
    rationalSpectrum.{u} ≅ Spec (integerSpectrum.{u}.presheaf.stalk eta) :=
  Scheme.Spec.mapIso stalkEquiv.toCommRingCatIso.op

lemma liftedIntHom_ext {A : Type u} [CommRing A] (f g : ULift.{u} ℤ →+* A) : f = g := by
  apply DFunLike.ext
  rintro ⟨n⟩
  let e : ℤ ≃+* ULift.{u} ℤ := ULift.ringEquiv.symm
  have h : f.comp e.toRingHom = g.comp e.toRingHom := Subsingleton.elim _ _
  exact DFunLike.congr_fun h n

lemma genericIso_hom :
    genericIso.{u}.hom ≫ integerSpectrum.{u}.fromSpecStalk eta = S_mo_342880.genericPoint.{u} := by
  let R := CommRingCat.of (ULift.{u} ℤ)
  let Q := CommRingCat.of (ULift.{u} ℚ)
  let p : PrimeSpectrum R := ⊥
  let a := StructureSheaf.toStalk (ULift.{u} ℤ) p
  let e : (structurePresheafInCommRingCat (ULift.{u} ℤ)).stalk p ⟶ Q :=
    CommRingCat.ofHom stalkEquiv.toRingHom
  calc
    _ = Spec.map e ≫ Spec.map a :=
      congrArg (fun m => Spec.map e ≫ m) (Spec.fromSpecStalk_eq' R p)
    _ = Spec.map (a ≫ e) := (Spec.map_comp a e).symm
    _ = _ := congrArg Spec.map (CommRingCat.hom_ext (liftedIntHom_ext _ _))

instance liftedPID : IsPrincipalIdealRing (ULift.{u} ℤ) where
  principal I := by
    let e : ℤ ≃+* ULift.{u} ℤ := ULift.ringEquiv.symm
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (I.comap e.toRingHom)
    refine ⟨⟨e a, ?_⟩⟩
    change I = Ideal.span {e a}
    calc
      I = (I.comap e.toRingHom).map e.toRingHom :=
        (Ideal.map_comap_of_surjective (f := e.toRingHom) e.surjective I).symm
      _ = Ideal.span {e a} := by
        rw [show I.comap e.toRingHom = Ideal.span {a} from ha, Ideal.map_span,
          Set.image_singleton]
        rfl

instance baseLocallyNoetherian : IsLocallyNoetherian integerSpectrum.{u} := by
  unfold integerSpectrum
  infer_instance

lemma affine_open (U : integerSpectrum.{u}.Opens) : IsAffineOpen U := by
  let U' : Opens (PrimeSpectrum (ULift.{u} ℤ)) := U
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus
    (R := ULift.{u} ℤ) ((U' : Set (PrimeSpectrum (ULift.{u} ℤ)))ᶜ)).mp U'.2.isClosed_compl
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (Ideal.span s)
  have he : (U' : Set (PrimeSpectrum (ULift.{u} ℤ)))ᶜ = PrimeSpectrum.zeroLocus {a} := by
    rw [hs, ← PrimeSpectrum.zeroLocus_span, show Ideal.span s = Ideal.span {a} from ha,
      PrimeSpectrum.zeroLocus_span]
  have hU : U' = PrimeSpectrum.basicOpen a := by
    ext p
    have ep := Set.ext_iff.mp he p
    change p ∈ U' ↔ p ∈ PrimeSpectrum.basicOpen a
    simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.zeroLocus] using not_congr ep
  change IsAffineOpen (X := Spec (CommRingCat.of (ULift.{u} ℤ))) U'
  rw [hU]
  exact IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (ULift.{u} ℤ)) a

abbrev Index :=
  OpenNhds (X := integerSpectrum.{u}.carrier) eta.{u}

abbrev Index.region (U : Index.{u}) : integerSpectrum.{u}.Opens := U.1

noncomputable abbrev openDiagram : Index.{u} ⥤ Scheme.{u} where
  obj U := U.region.toScheme
  map f := integerSpectrum.homOfLE (leOfHom f)
  map_id U := by
    apply (cancel_mono U.region.ι).mp
    simp [Scheme.homOfLE_ι]
  map_comp {U V W} f g := by
    apply (cancel_mono W.region.ι).mp
    simp [Category.assoc, Scheme.homOfLE_ι]

noncomputable abbrev ringDiagram : Index.{u}ᵒᵖ ⥤ CommRingCat.{u} :=
  (OpenNhds.inclusion eta).op ⋙ integerSpectrum.presheaf

noncomputable abbrev spectralCone :=
  Cone.whisker (opOpEquivalence Index.{u}).inverse
    (Scheme.Spec.mapCone (colimit.cocone ringDiagram.{u}).op)

noncomputable def spectralConeLimit : IsLimit spectralCone.{u} :=
  (isLimitOfPreserves Scheme.Spec (colimit.isColimit ringDiagram.{u}).op).whiskerEquivalence
    (opOpEquivalence Index.{u}).symm

noncomputable def diagramIso : openDiagram.{u} ≅
    (opOpEquivalence Index.{u}).inverse ⋙ (ringDiagram.{u}.op ⋙ Scheme.Spec) :=
  NatIso.ofComponents (fun U => (affine_open U.region).isoSpec) (by
    intro U V f
    exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map U.region V.region (leOfHom f)).symm)

noncomputable abbrev baseCone : Cone openDiagram.{u} where
  pt := rationalSpectrum
  π :=
    { app U := genericIso.hom ≫ U.region.fromSpecStalkOfMem eta U.2
      naturality {U V} f := by
        apply (cancel_mono V.region.ι).mp
        change (𝟙 _ ≫ _) ≫ _ = (_ ≫ integerSpectrum.homOfLE (leOfHom f)) ≫ _
        simp only [Category.id_comp, Category.assoc, Scheme.homOfLE_ι,
          Scheme.Opens.fromSpecStalkOfMem_ι] }

lemma baseCone_comp (U : Index.{u}) : baseCone.π.app U ≫ U.region.ι = S_mo_342880.genericPoint := by
  change (genericIso.hom ≫ U.region.fromSpecStalkOfMem eta U.2) ≫ U.region.ι = _
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, genericIso_hom]

noncomputable def baseConeLimit : IsLimit baseCone.{u} := by
  apply (IsLimit.postcomposeHomEquiv diagramIso baseCone).toFun
  apply spectralConeLimit.ofIsoLimit
  refine Cone.ext genericIso.symm ?_
  intro U
  change Spec.map (integerSpectrum.presheaf.germ U.region eta U.2) =
    genericIso.inv ≫ (genericIso.hom ≫ U.region.fromSpecStalkOfMem eta U.2) ≫ U.region.toSpecΓ
  simp [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_toSpecΓ]


lemma open_map_comp {U V : Index.{u}} (m : U ⟶ V) :
    openDiagram.map m ≫ V.region.ι = U.region.ι :=
  Scheme.homOfLE_ι integerSpectrum (leOfHom m)

noncomputable abbrev stageDiagram {X : Scheme.{u}} (x : X ⟶ integerSpectrum) :
    Index.{u} ⥤ Scheme.{u} where
  obj U := pullback x U.region.ι
  map f := baseChangeProjection x (openDiagram.map f) (open_map_comp f)
  map_id U := by
    apply pullback.hom_ext
    · simp [projection_fst]
    · simp [projection_snd]
  map_comp {U V W} f g := by
    apply pullback.hom_ext
    · simp [Category.assoc, projection_fst]
    · have h₁ := projection_snd x (openDiagram.map f) (open_map_comp f)
      have h₂ := projection_snd x (openDiagram.map g) (open_map_comp g)
      have h₃ := projection_snd x (openDiagram.map (f ≫ g)) (open_map_comp (f ≫ g))
      rw [Category.assoc, h₂,
        ← Category.assoc (baseChangeProjection x (openDiagram.map f) (open_map_comp f)),
        h₁, Category.assoc, h₃]
      exact congrArg (fun m => pullback.snd x U.region.ι ≫ m) (openDiagram.map_comp f g)

lemma stage_map_fst {X : Scheme.{u}} (x : X ⟶ integerSpectrum)
    {U V : Index.{u}} (f : U ⟶ V) :
    (stageDiagram x).map f ≫ pullback.fst x V.region.ι = pullback.fst x U.region.ι :=
  projection_fst x _ (open_map_comp f)

lemma stage_map_snd {X : Scheme.{u}} (x : X ⟶ integerSpectrum)
    {U V : Index.{u}} (f : U ⟶ V) :
    (stageDiagram x).map f ≫ pullback.snd x V.region.ι =
      pullback.snd x U.region.ι ≫ openDiagram.map f :=
  projection_snd x _ (open_map_comp f)

noncomputable abbrev stageCone {X : Scheme.{u}} (x : X ⟶ integerSpectrum) :
    Cone (stageDiagram x) where
  pt := pullback x S_mo_342880.genericPoint
  π :=
    { app U := baseChangeProjection x (baseCone.π.app U) (baseCone_comp U)
      naturality {U V} f := by
        rw [Functor.const_obj_map]
        refine (Category.id_comp _).trans ?_
        apply pullback.hom_ext
        · rw [Category.assoc, stage_map_fst, projection_fst, projection_fst]
        · rw [Category.assoc, stage_map_snd, ← Category.assoc, projection_snd,
            projection_snd, Category.assoc, baseCone.w] }

lemma stage_cone_fst {X : Scheme.{u}} (x : X ⟶ integerSpectrum) (U : Index.{u}) :
    (stageCone x).π.app U ≫ pullback.fst x U.region.ι = pullback.fst x S_mo_342880.genericPoint :=
  projection_fst x _ (baseCone_comp U)

lemma stage_cone_snd {X : Scheme.{u}} (x : X ⟶ integerSpectrum) (U : Index.{u}) :
    (stageCone x).π.app U ≫ pullback.snd x U.region.ι =
      pullback.snd x S_mo_342880.genericPoint ≫ baseCone.π.app U :=
  projection_snd x _ (baseCone_comp U)

noncomputable abbrev toBaseCone {X : Scheme.{u}} {x : X ⟶ integerSpectrum}
    (c : Cone (stageDiagram x)) : Cone openDiagram where
  pt := c.pt
  π :=
    { app U := c.π.app U ≫ pullback.snd x U.region.ι
      naturality {U V} f := by
        rw [Functor.const_obj_map]
        refine (Category.id_comp _).trans ?_
        rw [Category.assoc, ← stage_map_snd x f, ← Category.assoc, c.w] }

noncomputable def stageConeLimit {X : Scheme.{u}} (x : X ⟶ integerSpectrum) :
    IsLimit (stageCone x) := by
  let T : Index.{u} := ⟨⊤, trivial⟩
  let first (c : Cone (stageDiagram x)) := c.π.app T ≫ pullback.fst x T.region.ι
  let second (c : Cone (stageDiagram x)) := baseConeLimit.lift (toBaseCone c)
  have first_eq (c : Cone (stageDiagram x)) (U : Index.{u}) :
      first c = c.π.app U ≫ pullback.fst x U.region.ι := by
    let m : U ⟶ T := homOfLE (show U.region ≤ T.region from le_top)
    dsimp only [first]
    rw [← c.w m, Category.assoc, stage_map_fst]
  have second_eq (c : Cone (stageDiagram x)) (U : Index.{u}) :
      second c ≫ baseCone.π.app U = c.π.app U ≫ pullback.snd x U.region.ι :=
    baseConeLimit.fac (toBaseCone c) U
  have compat (c : Cone (stageDiagram x)) :
      first c ≫ x = second c ≫ S_mo_342880.genericPoint := by
    change (c.π.app T ≫ pullback.fst x T.region.ι) ≫ x =
      second c ≫ S_mo_342880.genericPoint
    rw [← baseCone_comp T, ← Category.assoc, second_eq c T]
    simpa only [Category.assoc] using
      congrArg (fun m => c.π.app T ≫ m) (pullback.condition (f := x) (g := T.region.ι))
  refine ⟨fun c => pullback.lift (first c) (second c) (compat c), ?_, ?_⟩
  · intro c U
    apply pullback.hom_ext
    · rw [Category.assoc, stage_cone_fst, pullback.lift_fst, first_eq]
    · rw [Category.assoc, stage_cone_snd, ← Category.assoc, pullback.lift_snd, second_eq]
  · intro c m hm
    apply pullback.hom_ext
    · rw [pullback.lift_fst, first_eq c T, ← hm T, Category.assoc, stage_cone_fst]
    · rw [pullback.lift_snd]
      apply baseConeLimit.hom_ext
      intro U
      rw [Category.assoc, ← stage_cone_snd, ← Category.assoc, hm, second_eq]

noncomputable abbrev structureMap {X : Scheme.{u}} (x : X ⟶ integerSpectrum) :
    stageDiagram x ⟶ (Functor.const Index.{u}).obj integerSpectrum where
  app U := pullback.fst x U.region.ι ≫ x
  naturality {U V} f := by
    rw [Functor.const_obj_map]
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [← Category.assoc, stage_map_fst]

lemma over_fst_comp {X Y S T : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S} {t : T ⟶ S}
    {g : pullback x t ⟶ pullback y t} (hg : IsOverBase x y t g) :
    (g ≫ pullback.fst y t) ≫ y = pullback.fst x t ≫ x := by
  change g ≫ pullback.snd y t = pullback.snd x t at hg
  rw [Category.assoc, pullback.condition, ← Category.assoc, hg, ← pullback.condition]

lemma mem_of_generic_factor {V : integerSpectrum.{u}.Opens}
    (r : rationalSpectrum ⟶ V.toScheme) (hr : r ≫ V.ι = S_mo_342880.genericPoint) :
    eta ∈ V := by
  let s := genericIso.inv ≫ r
  have hs : s ≫ V.ι = integerSpectrum.fromSpecStalk eta := by
    dsimp only [s]
    rw [Category.assoc, hr, ← genericIso_hom]
    simp
  apply (Set.ext_iff.mp V.range_ι eta).mp
  let p : ↥(Spec (integerSpectrum.presheaf.stalk eta)) := IsLocalRing.closedPoint _
  refine ⟨s p, (Scheme.Hom.comp_apply s V.ι p).symm.trans ?_⟩
  exact (congrArg (fun m : Spec (integerSpectrum.presheaf.stalk eta) ⟶ integerSpectrum =>
    m p) hs).trans Scheme.fromSpecStalk_closedPoint

lemma stageAffine {X : Scheme.{u}} (x : X ⟶ integerSpectrum)
    {U V : Index.{u}} (m : U ⟶ V) : IsAffineHom ((stageDiagram x).map m) := by
  haveI : IsAffine U.region.toScheme := IsAffine.of_isIso (affine_open U.1).isoSpec.hom
  haveI : IsAffine integerSpectrum.{u} := by unfold integerSpectrum; infer_instance
  haveI : IsAffineHom U.region.ι := inferInstance
  haveI : IsAffineHom ((stageDiagram x).map m ≫ pullback.fst x V.region.ι) := by
    rw [stage_map_fst]
    haveI : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom) :=
      isAffineHom_isStableUnderBaseChange
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback x U.region.ι).flip inferInstance
  haveI : IsOpenImmersion (pullback.fst x V.region.ι) :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) x V.region.ι inferInstance
  exact IsAffineHom.of_comp ((stageDiagram x).map m) (pullback.fst x V.region.ι)

lemma stageCompact {X : Scheme.{u}} (x : X ⟶ integerSpectrum) [QuasiCompact x]
    (U : Index.{u}) : CompactSpace ↥((stageDiagram x).obj U) := by
  haveI : IsAffine U.region.toScheme := IsAffine.of_isIso (affine_open U.1).isoSpec.hom
  haveI : MorphismProperty.IsStableUnderBaseChange (@QuasiCompact) :=
    quasiCompact_isStableUnderBaseChange
  haveI : QuasiCompact (pullback.snd x U.region.ι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback x U.region.ι) inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd x U.region.ι)

lemma stageQuasiSeparated {X : Scheme.{u}} (x : X ⟶ integerSpectrum)
    [LocallyOfFiniteType x] (U : Index.{u}) : QuasiSeparatedSpace ↥((stageDiagram x).obj U) := by
  haveI : IsLocallyNoetherian U.region.toScheme := inferInstance
  haveI : IsLocallyNoetherian (pullback x U.region.ι) := inferInstance
  change QuasiSeparatedSpace ↥(pullback x U.region.ι)
  exact IsLocallyNoetherian.quasiSeparatedSpace

end OMA.Mo342880

open OMA.Mo342880

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_342880.main := by
  intro X Y x y hx hqx hy _ f hf
  haveI := hx
  haveI := hqx
  haveI := hy
  letI : ∀ {U V : Index} (m : U ⟶ V), IsAffineHom ((stageDiagram x).map m) :=
    fun m => stageAffine x m
  letI (U : Index) : CompactSpace ↥((stageDiagram x).obj U) := stageCompact x U
  letI (U : Index) : QuasiSeparatedSpace ↥((stageDiagram x).obj U) := stageQuasiSeparated x U
  let a := f ≫ pullback.fst y S_mo_342880.genericPoint
  have ha : a ≫ y = pullback.fst x S_mo_342880.genericPoint ≫ x :=
    over_fst_comp hf
  have hcone : (stageCone x).π ≫ structureMap x =
      (Functor.const Index).map (a ≫ y) := by
    apply NatTrans.ext
    funext U
    change (stageCone x).π.app U ≫ pullback.fst x U.region.ι ≫ x = a ≫ y
    rw [← Category.assoc, stage_cone_fst, ha]
  obtain ⟨U, g₀, hgξ, hg₀⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (stageDiagram x) (structureMap x) y (stageCone x) (stageConeLimit x) a hcone
  let g : pullback x U.region.ι ⟶ pullback y U.region.ι :=
    pullback.lift g₀ (pullback.snd x U.region.ι) (hg₀.trans pullback.condition)
  have hg : IsOverBase x y U.region.ι g := pullback.lift_snd _ _ _
  have hg_fst : g ≫ pullback.fst y U.region.ι = g₀ := pullback.lift_fst _ _ _
  refine ⟨U.region, g, hg, restriction_of_fst x y (baseCone_comp U) hf hg ?_, ?_⟩
  · rw [hg_fst]
    exact hgξ.symm
  · intro V h hh
    rcases hh with ⟨hh, r, hr, he⟩
    let V' : Index := ⟨V, mem_of_generic_factor r hr⟩
    have hr' : r = baseCone.π.app V' :=
      (cancel_mono V.ι).mp (hr.trans (baseCone_comp V').symm)
    have hhξ : (stageCone x).π.app V' ≫ h ≫ pullback.fst y V.ι = a := by
      have hp : baseChangeProjection x r hr = (stageCone x).π.app V' := by
        apply pullback.hom_ext
        · exact (projection_fst x r hr).trans (stage_cone_fst x V').symm
        · rw [projection_snd, stage_cone_snd, hr']
      simpa only [Category.assoc, projection_fst, hp] using
        (congrArg (fun m => m ≫ pullback.fst y V.ι) he).symm
    let T : Index := ⟨U.region ⊓ V, U.2, V'.2⟩
    let mU : T ⟶ U := homOfLE (show T.region ≤ U.region from inf_le_left)
    let mV : T ⟶ V' := homOfLE (show T.region ≤ V'.region from inf_le_right)
    let G := (stageDiagram x).map mU ≫ g₀
    let H := (stageDiagram x).map mV ≫ h ≫ pullback.fst y V.ι
    have hG : (structureMap x).app T = G ≫ y := by
      change pullback.fst x T.region.ι ≫ x = ((stageDiagram x).map mU ≫ g₀) ≫ y
      rw [Category.assoc, hg₀]
      change _ = (stageDiagram x).map mU ≫ pullback.fst x U.region.ι ≫ x
      rw [← Category.assoc, stage_map_fst]
    have hH : (structureMap x).app T = H ≫ y := by
      change pullback.fst x T.region.ι ≫ x =
        ((stageDiagram x).map mV ≫ h ≫ pullback.fst y V.ι) ≫ y
      rw [Category.assoc, over_fst_comp hh, ← Category.assoc, stage_map_fst]
    have hGH : (stageCone x).π.app T ≫ G = (stageCone x).π.app T ≫ H := by
      calc
        (stageCone x).π.app T ≫ G = a := by
          dsimp only [G]
          rw [← Category.assoc, (stageCone x).w mU, hgξ]
        _ = (stageCone x).π.app T ≫ H := by
          symm
          dsimp only [H]
          rw [← Category.assoc, (stageCone x).w mV, hhξ]
    obtain ⟨W, n, hn⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
      (stageDiagram x) (structureMap x) y (stageCone x) (stageConeLimit x) G H hG hH hGH
    have hw : W.region ≠ ⊥ := by
      intro e
      have hm : eta ∈ W.region := W.2
      rw [e] at hm
      exact hm
    let p : W ⟶ U := n ≫ mU
    let q : W ⟶ V' := n ≫ mV
    have hp : openDiagram.map p ≫ U.region.ι = W.region.ι := open_map_comp p
    have hq : openDiagram.map q ≫ V.ι = W.region.ι := open_map_comp q
    have hn' : (stageDiagram x).map p ≫ g₀ =
        (stageDiagram x).map q ≫ h ≫ pullback.fst y V.ι := by
      calc
        _ = ((stageDiagram x).map n ≫ (stageDiagram x).map mU) ≫ g₀ :=
          congrArg (fun m => m ≫ g₀) ((stageDiagram x).map_comp n mU)
        _ = (stageDiagram x).map n ≫ G := Category.assoc _ _ _
        _ = (stageDiagram x).map n ≫ H := hn
        _ = ((stageDiagram x).map n ≫ (stageDiagram x).map mV) ≫ h ≫ pullback.fst y V.ι :=
          (Category.assoc _ _ _).symm
        _ = _ := congrArg (fun m => m ≫ h ≫ pullback.fst y V.ι)
          ((stageDiagram x).map_comp n mV).symm
    let k : pullback x W.region.ι ⟶ pullback y W.region.ι :=
      pullback.lift ((stageDiagram x).map p ≫ g₀) (pullback.snd x W.region.ι) (by
        rw [Category.assoc, hg₀]
        change (stageDiagram x).map p ≫ pullback.fst x U.region.ι ≫ x = _
        rw [← Category.assoc, stage_map_fst, pullback.condition])
    have hk : IsOverBase x y W.region.ι k := pullback.lift_snd _ _ _
    have hk_fst : k ≫ pullback.fst y W.region.ι = (stageDiagram x).map p ≫ g₀ :=
      pullback.lift_fst _ _ _
    refine ⟨W.region, hw, leOfHom n, k, hk,
      restriction_of_fst x y hp hk hg ?_, restriction_of_fst x y hq hk hh ?_⟩
    · rw [hk_fst, hg_fst]
    · rw [hk_fst]
      exact hn'
