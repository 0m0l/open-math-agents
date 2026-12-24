import OMAStatements.S_mo_15277

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_15277

namespace OMA.P_mo_15277

universe u

lemma nilker {R S : CommRingCat.{u}} (a : R ⟶ S)
    (h : RingHom.ker a.hom ^ 2 = ⊥) : IsNilpotent (Spec.map a).ker := by
  refine ⟨2, ?_⟩
  have he := Scheme.ΓSpecIso_naturality a
  have hk : RingHom.ker (Spec.map a).appTop.hom =
      (RingHom.ker a.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
    rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv]
    change RingHom.ker ((Spec.map a).appTop ≫ (Scheme.ΓSpecIso S).hom).hom = _
    rw [he, CommRingCat.hom_comp, RingHom.comap_ker]
  have hz : RingHom.ker (Spec.map a).appTop.hom ^ 2 = ⊥ := by
    rw [hk, ← le_bot_iff]
    apply (Ideal.le_comap_pow _ 2).trans
    rw [h, Ideal.comap_bot_of_injective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1]
  rw [Scheme.ker_of_isAffine]
  apply Scheme.IdealSheafData.ext
  funext U
  simp [← Ideal.map_pow, hz]

lemma limitUnramified {I : Type u} [Category.{u} I] {S : Scheme.{u}}
    {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (c : Cone D)
    (hc : IsLimit c) (f : c.pt ⟶ S) (hf : ∀ i, c.π.app i ≫ t.app i = f)
    (ht : ∀ i, FormallyUnramified (t.app i)) : FormallyUnramified f := by
  apply FormallyUnramified.of_hom_ext
  intro R T a ha hk g₁ g₂ hg hfg
  have : IsClosedImmersion (Spec.map a) := IsClosedImmersion.spec_of_surjective _ ha
  apply hc.hom_ext
  intro i
  have := ht i
  apply FormallyUnramified.hom_ext _ (nilker a hk) (t.app i)
  · simp only [← Category.assoc, hg]
  · simpa only [Category.assoc, hf] using hfg

set_option maxHeartbeats 800000 in
lemma stageSurjective {J : Type u} [Category.{u} J] [IsFiltered J]
    {F : J ⥤ CommRingCat.{u}} (c : Cocone F) (hc : IsColimit c)
    (i : J) (h : (c.ι.app i).hom.FiniteType) : ∃ j, Function.Surjective (c.ι.app j) := by
  classical
  letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType (F.obj i) c.pt from h).out
  have hsurj (x : c.pt) : ∃ (j : J) (y : F.obj j), c.ι.app j y = x := by
    let e := (forget CommRingCat).mapCocone c
    have he : IsColimit e := isColimitOfPreserves (forget CommRingCat) hc
    exact Types.jointly_surjective_of_isColimit he (show e.pt from x)
  choose j y hy using hsurj
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (insert i (s.image j))
  let a : i ⟶ k := (hk (Finset.mem_insert_self i _)).some
  let A : Subalgebra (F.obj i) c.pt :=
    { (c.ι.app k).hom.range with
      algebraMap_mem' := fun x => ⟨F.map a x, congr($(c.w a).hom x)⟩ }
  have hA : Algebra.adjoin (F.obj i) (↑s : Set c.pt) ≤ A := by
    apply Algebra.adjoin_le
    intro x hx
    let b : j x ⟶ k := (hk (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hx))).some
    exact ⟨F.map b (y x), (congr($(c.w b).hom (y x))).trans (hy x)⟩
  rw [hs] at hA
  refine ⟨k, ?_⟩
  intro x
  exact hA (show x ∈ (⊤ : Subalgebra (F.obj i) c.pt) from trivial)

set_option maxHeartbeats 800000 in
lemma criterion {I : Type u} [Category.{u} I] [IsCofiltered I] {S : Scheme.{u}}
    {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (c : Cone D)
    (hc : IsLimit c) (f : c.pt ⟶ S) (hf : ∀ i, c.π.app i ≫ t.app i = f)
    (ht : ∀ i, IsFinite (t.app i)) [FormallyUnramified f] (x : c.pt) :
    UnramifiedAt f x ↔ FromFiniteStage c x := by
  have (i : I) : IsFinite (t.app i) := ht i
  have (i j : I) (a : i ⟶ j) : IsFinite (D.map a) := by
    have : IsFinite (D.map a ≫ t.app j) := by simpa using ht i
    exact IsFinite.of_comp _ (t.app j)
  have {i j : I} (a : i ⟶ j) : IsAffineHom (D.map a) := inferInstance
  constructor
  · rintro ⟨U, hx, _, hU⟩
    obtain ⟨_, ⟨i, V, hV, rfl⟩, hxV, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_preimage_isAffineOpen D c hc) hx
    let E := opensDiagram D i V
    let d := opensCone D c i V
    have hd : IsLimit d := isLimitOpensCone D c hc i V
    have (j : Over i) : IsAffine (E.obj j) := hV.preimage _
    have (j : (Over i)ᵒᵖ) : IsAffine ((opensDiagram D i V).op.obj j).unop := hV.preimage _
    have hdpt : IsAffine d.pt := Scheme.isAffine_of_isLimit _ hd
    let o := Over.mk (𝟙 i)
    let p : d.pt ⟶ E.obj o := d.π.app o
    have hp : p ≫ (opensDiagramι D i V).app o ≫ t.app i =
        c.pt.homOfLE hle ≫ U.ι ≫ f := by
      change (c.π.app i).resLE (D.map o.hom ⁻¹ᵁ V) _ _ ≫ (D.map o.hom ⁻¹ᵁ V).ι ≫ t.app i = _
      simp only [← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι]
      rw [Category.assoc, hf]
    have : LocallyOfFiniteType (p ≫ (opensDiagramι D i V).app o ≫ t.app i) :=
      by
        rw [hp]
        letI : LocallyOfFiniteType (U.ι ≫ f) := hU
        exact locallyOfFiniteType_comp (c.pt.homOfLE hle) (U.ι ≫ f)
    have : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p ((opensDiagramι D i V).app o ≫ t.app i)
    have hcΓ := isColimitOfPreserves Scheme.Γ hd.op
    have hpft : p.appTop.hom.FiniteType := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact p.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_rfl
    obtain ⟨j, hj⟩ := stageSurjective _ hcΓ (Opposite.op o)
      (show p.appTop.hom.FiniteType from hpft)
    refine ⟨j.unop.left, D.map j.unop.hom ⁻¹ᵁ V, hV.preimage _, ?_, ?_⟩
    · change (c.π.app j.unop.left x) ∈ D.map j.unop.hom ⁻¹ᵁ V
      simpa [← Scheme.Hom.comp_apply, c.w] using hxV
    · let W := D.map j.unop.hom ⁻¹ᵁ V
      have he : c.π.app j.unop.left ⁻¹ᵁ W = c.π.app i ⁻¹ᵁ V := by
        dsimp [W]
        rw [← Scheme.Hom.comp_preimage, c.w]
      let e := c.pt.isoOfEq he
      let q : (↑(c.π.app i ⁻¹ᵁ V) : Scheme) ⟶ (↑W : Scheme) :=
        (c.π.app j.unop.left).resLE W _ he.ge
      have : IsAffine (↑W : Scheme) := hV.preimage _
      have : IsAffine (↑(c.π.app i ⁻¹ᵁ V) : Scheme) := hdpt
      have hq : IsClosedImmersion q := IsClosedImmersion.of_surjective_of_isAffine q hj
      have heq : e.hom ≫ q = (c.π.app j.unop.left).resLE W _ le_rfl := by
        rw [← cancel_mono W.ι, Category.assoc]
        simp only [q, Scheme.Hom.resLE_comp_ι, e, Scheme.isoOfEq_hom_ι_assoc]
      rw [← heq]
      exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e.hom q).mpr hq
  · rintro ⟨i, V, _, hxV, hV⟩
    let p := (c.π.app i).resLE V (c.π.app i ⁻¹ᵁ V) le_rfl
    have : IsClosedImmersion p := hV
    have hp : p ≫ V.ι ≫ t.app i = (c.π.app i ⁻¹ᵁ V).ι ≫ f := by
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hf]
    refine ⟨c.π.app i ⁻¹ᵁ V, hxV, ?_, ?_⟩
    · exact MorphismProperty.comp_mem @FormallyUnramified (c.π.app i ⁻¹ᵁ V).ι f
        (by infer_instance) inferInstance
    · rw [← hp]
      infer_instance

noncomputable abbrev K (s : Finset ClosureRing) :=
  IntermediateField.adjoin BaseRing (s : Set ClosureRing)

def fieldRings (F L : Type) [Field F] [Field L] [Algebra F L] :
    IntermediateField F L ⥤ CommRingCat where
  obj s := .of s
  map f := CommRingCat.ofHom (IntermediateField.inclusion f.le).toRingHom
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

lemma monoK : Monotone K := fun _ _ h => IntermediateField.adjoin.mono _ _ _ h

noncomputable abbrev rings := monoK.functor ⋙ fieldRings BaseRing ClosureRing

noncomputable def closureCocone : Cocone rings where
  pt := .of ClosureRing
  ι.app s := CommRingCat.ofHom (K s).subtype
  ι.naturality _ _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

set_option maxHeartbeats 800000 in
lemma fieldExample : ∃ (I : Type) (_ : Category.{0} I) (_ : IsCofiltered I)
    (D : I ⥤ Scheme) (t : D ⟶ (Functor.const I).obj (Spec (.of BaseRing)))
    (c : Cone D) (e : c.pt = Spec (.of ClosureRing)), Nonempty (IsLimit c) ∧
    (∀ i, c.π.app i ≫ t.app i = eqToHom e ≫ closureMap) ∧
    (∀ i, IsFinite (t.app i) ∧ Etale (t.app i) ∧ Function.Surjective (t.app i)) ∧
    Function.Bijective closureMap ∧
    FormallyUnramified closureMap ∧ ¬ Module.Finite BaseRing ClosureRing ∧
    (∀ x : Spec (.of ClosureRing), ¬ UnramifiedAt closureMap x) := by
  classical
  let D := rings.op ⋙ Scheme.Spec
  let c := Scheme.Spec.mapCone closureCocone.op
  let t : D ⟶ (Functor.const _).obj (Spec (.of BaseRing)) :=
    { app := fun i => Spec.map (CommRingCat.ofHom (algebraMap BaseRing (K i.unop)))
      naturality := by
        intro i j a
        let b := CommRingCat.ofHom (IntermediateField.inclusion (monoK a.unop.le)).toRingHom
        change Spec.map b ≫ Spec.map (CommRingCat.ofHom (algebraMap BaseRing (K j.unop))) =
          Spec.map (CommRingCat.ofHom (algebraMap BaseRing (K i.unop))) ≫ 𝟙 _
        rw [Category.comp_id, ← Spec.map_comp]
        apply congrArg (fun z : CommRingCat.of BaseRing ⟶ CommRingCat.of (K i.unop) => Spec.map z)
        apply CommRingCat.hom_ext
        exact RingHom.ext (IntermediateField.inclusion (monoK a.unop.le)).commutes }
  have hc : IsColimit closureCocone := by
    letI := reflectsColimit_of_reflectsIsomorphisms rings (forget CommRingCat)
    apply isColimitOfReflects (forget CommRingCat)
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      let z : ClosureRing := x
      exact ⟨{z}, ⟨z, IntermediateField.subset_adjoin _ _ (Finset.mem_singleton_self z)⟩, rfl⟩
    · intro i x y h
      exact ⟨i, 𝟙 i, congrArg (fun z => (forget CommRingCat).map (rings.map (𝟙 i)) z) (Subtype.ext h)⟩
  have hnot : ¬ Module.Finite BaseRing ClosureRing := by
    intro h
    exact (not_lt_of_ge (Cardinal.aleph0_le_mk ClosureRing))
      (cardinal_lt_aleph0_of_finiteDimensional BaseRing ClosureRing)
  refine ⟨(Finset ClosureRing)ᵒᵖ, inferInstance, inferInstance, D, t, c, rfl,
    ⟨isLimitOfPreserves Scheme.Spec hc.op⟩, ?_, ?_, ?_, ?_, hnot, ?_⟩
  · intro i
    change Spec.map (CommRingCat.ofHom (K i.unop).subtype) ≫
      Spec.map (CommRingCat.ofHom (algebraMap BaseRing (K i.unop))) = 𝟙 _ ≫ closureMap
    rw [Category.id_comp, ← Spec.map_comp]
    apply congrArg (fun z : CommRingCat.of BaseRing ⟶ CommRingCat.of ClosureRing => Spec.map z)
    exact CommRingCat.hom_ext (RingHom.ext (K i.unop).val.commutes)
  · intro i
    let A := K i.unop
    let a := CommRingCat.ofHom (algebraMap BaseRing A)
    have hfin : Module.Finite BaseRing A :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have het : Algebra.Etale BaseRing A :=
      ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    change IsFinite (Spec.map a) ∧ Etale (Spec.map a) ∧ Function.Surjective (Spec.map a)
    exact ⟨(IsFinite.SpecMap_iff a).mpr (RingHom.finite_algebraMap.mpr hfin),
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het),
      fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  · apply (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
    rw [CommRingCat.hom_ofHom, RingHom.formallyUnramified_algebraMap]
    exact Algebra.FormallyUnramified.of_isSeparable BaseRing ClosureRing
  · rintro x ⟨U, hx, _, h⟩
    have htop : U = ⊤ := by ext y; simpa [Subsingleton.elim y x] using hx
    subst U
    let v := (⊤ : (Spec (.of ClosureRing)).Opens).ι
    have : IsIso v := isIso_of_isOpenImmersion_of_opensRange_eq_top v (Scheme.Opens.opensRange_ι _)
    have : LocallyOfFiniteType (inv v ≫ v ≫ closureMap) := inferInstance
    have : LocallyOfFiniteType closureMap := by simpa using this
    have hft := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
    rw [CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap] at hft
    have := hft
    exact hnot (Algebra.IsIntegral.finite (R := BaseRing) (A := ClosureRing))

end OMA.P_mo_15277

theorem OMA.solution : type_of% @OMA.S_mo_15277.main := by
  refine ⟨?_, OMA.P_mo_15277.fieldExample⟩
  intro I cat cof S D t c hc f hf ht
  have := OMA.P_mo_15277.limitUnramified t c hc f hf (fun i => (ht i).2.1)
  exact ⟨this, FormallyUnramified.stalkMap f, OMA.P_mo_15277.criterion t c hc f hf (fun i => (ht i).1)⟩
