import OMAStatements.S_mo_290580

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Opposite MonoidalCategory MonObj
open scoped Function CategoryTheory.MonObj
open OMA.S_mo_290580

namespace ConstantRationals

universe u

abbrev K := ULift.{u} ℚ
noncomputable abbrev S := Spec (CommRingCat.of K.{u})
abbrev A := ULift.{u} (Multiplicative ℚ)
noncomputable abbrev summands : A.{u} → Scheme.{u} := fun _ => S
noncomputable abbrev X : Scheme.{u} := ∐ summands
noncomputable abbrev inc (a : A.{u}) : S.{u} ⟶ X := Sigma.ι summands a
noncomputable def f : X.{u} ⟶ S := Sigma.desc fun _ => 𝟙 S
noncomputable abbrev P : Over S.{u} := Over.mk f

private lemma inc_f (a : A.{u}) : inc a ≫ f = 𝟙 S := by
  simp [f]

private lemma discreteX : DiscreteTopology X.{u} :=
  (sigmaMk summands).symm.isEmbedding.discreteTopology

noncomputable def label : LocallyConstant X.{u} A.{u} :=
  letI := discreteX
  ⟨fun x => ((sigmaMk summands).symm x).1, IsLocallyConstant.of_discrete _⟩

private lemma label_inc (a : A.{u}) (x : S) : label (inc a x) = a := by
  change ((sigmaMk summands).symm (inc a x)).1 = a
  rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

private lemma mem_range_inc (a : A.{u}) (x : X) : x ∈ Set.range (inc a) ↔ label x = a := by
  constructor
  · rintro ⟨y, rfl⟩
    exact label_inc a y
  · intro h
    obtain ⟨⟨b, y⟩, rfl⟩ := (sigmaMk summands).surjective x
    rw [sigmaMk_mk] at h ⊢
    rw [label_inc] at h
    exact ⟨y, by rw [h]⟩

noncomputable def labelMap {T : Over S.{u}} (g : T ⟶ P) : LocallyConstant T.left A :=
  label.comap g.left.base.hom

noncomputable def fiber {T : Over S.{u}} (c : LocallyConstant T.left A) (a : A) :
    T.left.Opens :=
  ⟨{x | c x = a}, c.isLocallyConstant.isOpen_fiber a⟩

noncomputable def fiberColimit {T : Over S.{u}} (c : LocallyConstant T.left A) :
    IsColimit (Cofan.mk T.left (fun a => (fiber c a).ι)) := by
  apply (nonempty_isColimit_cofanMk_of (fun a => (fiber c a).ι) ?_ ?_).some
  · apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c x, by simp [fiber]⟩
  · intro a b hab
    simp only [Scheme.Opens.opensRange_ι]
    change Disjoint (fiber c a) (fiber c b)
    apply disjoint_iff.mpr
    ext x
    change (c x = a ∧ c x = b) ↔ False
    exact ⟨fun h => hab (h.1.symm.trans h.2), False.elim⟩

noncomputable def fromLabels {T : Over S.{u}} (c : LocallyConstant T.left A) : T ⟶ P := by
  let d : Cofan (fun a => (fiber c a).toScheme) :=
    Cofan.mk X (fun a => (fiber c a).ι ≫ T.hom ≫ inc a)
  refine Over.homMk ((fiberColimit c).desc d) ?_
  apply (fiberColimit c).hom_ext
  intro a
  rcases a with ⟨a⟩
  have ha : (fiber c a).ι ≫ (fiberColimit c).desc d =
      (fiber c a).ι ≫ T.hom ≫ inc a := (fiberColimit c).fac d ⟨a⟩
  change (fiber c a).ι ≫ (fiberColimit c).desc d ≫ f = (fiber c a).ι ≫ T.hom
  rw [← Category.assoc, ha]
  simp only [Category.assoc, inc_f, Category.comp_id]

private lemma labelMap_surjective {T : Over S.{u}} : Function.Surjective (labelMap (T := T)) := by
  intro c
  refine ⟨fromLabels c, ?_⟩
  apply LocallyConstant.ext
  intro x
  let y : (fiber c (c x)).toScheme := ⟨x, rfl⟩
  change label ((fromLabels c).left ((fiber c (c x)).ι y)) = c x
  have h := (fiberColimit c).fac
    (Cofan.mk X (fun a => (fiber c a).ι ≫ T.hom ≫ inc a)) (Discrete.mk (c x))
  change (fiber c (c x)).ι ≫ (fromLabels c).left = (fiber c (c x)).ι ≫ T.hom ≫ inc (c x) at h
  have he := congrArg (fun g : (fiber c (c x)).toScheme ⟶ X => g y) h
  simpa only [Scheme.Hom.comp_apply, label_inc] using congrArg (fun z : X => label z) he |>.trans
    (label_inc (c x) (T.hom ((fiber c (c x)).ι y)))

private lemma labelMap_injective {T : Over S.{u}} : Function.Injective (labelMap (T := T)) := by
  intro g h e
  apply Over.OverMorphism.ext
  apply (fiberColimit (labelMap g)).hom_ext
  intro a
  rcases a with ⟨a⟩
  change (fiber (labelMap g) a).ι ≫ g.left = (fiber (labelMap g) a).ι ≫ h.left
  let U := fiber (labelMap g) a
  have fac (s : T ⟶ P) (hs : labelMap s = labelMap g) :
      U.ι ≫ s.left = U.ι ≫ T.hom ≫ inc a := by
    have hr : Set.range (U.ι ≫ s.left) ⊆ Set.range (inc a) := by
      rintro _ ⟨x, rfl⟩
      rw [mem_range_inc, Scheme.Hom.comp_apply]
      change labelMap s (U.ι x) = a
      rw [hs]
      exact x.2
    let l := IsOpenImmersion.lift (inc a) (U.ι ≫ s.left) hr
    have hl : l ≫ inc a = U.ι ≫ s.left := IsOpenImmersion.lift_fac _ _ _
    have hlf : l = U.ι ≫ T.hom := calc
      l = (l ≫ inc a) ≫ f := by rw [Category.assoc, inc_f, Category.comp_id]
      _ = U.ι ≫ T.hom := by
        have sw : s.left ≫ f = T.hom := s.w
        rw [hl, Category.assoc, sw]
    rw [← hl, hlf, Category.assoc]
  exact (fac g rfl).trans (fac h e.symm).symm

noncomputable def lcFunctor : (Over S.{u})ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of (LocallyConstant T.unop.left A)
  map g := CommGrpCat.ofHom (LocallyConstant.comapMonoidHom g.unop.left.base.hom)
  map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => LocallyConstant.ext fun _ => rfl)
  map_comp _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => LocallyConstant.ext fun _ => rfl)

/-- A map to the disjoint union is determined by its locally constant summand labels. -/
noncomputable def represents : (lcFunctor.{u} ⋙ forget CommGrpCat).RepresentableBy P where
  homEquiv := Equiv.ofBijective labelMap ⟨labelMap_injective, labelMap_surjective⟩
  homEquiv_comp g h := by
    change labelMap (g ≫ h) = (labelMap h).comap g.left.base.hom
    ext x
    rfl

noncomputable abbrev commGroup : CommGrpObj P.{u} :=
  CommGrpObj.ofRepresentableBy P lcFunctor represents

private lemma sourceLocal {W : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource W]
    (h : W (𝟙 S)) : W f := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := W) (sigmaOpenCover summands.{u})).mpr
  intro a
  let b : A := a
  exact (inc_f b).symm ▸ h

private lemma sourceLocalAffine {W : MorphismProperty Scheme.{u}} {Q}
    [HasRingHomProperty W Q] (h : W (𝟙 S.{u})) : W f := by
  let 𝒰 := sigmaOpenCover summands.{u}
  have (a : 𝒰.I₀) : IsAffine (𝒰.X a) := inferInstanceAs (IsAffine S.{u})
  apply HasRingHomProperty.of_source_openCover (P := W) 𝒰
  intro a
  apply HasRingHomProperty.appTop W
  let b : A.{u} := a
  exact (inc_f b).symm ▸ h

private lemma smooth : Smooth f.{u} :=
  sourceLocalAffine (W := @Smooth.{u}) (inferInstanceAs (Smooth (𝟙 S)))

private lemma locallyFiniteType : LocallyOfFiniteType f.{u} :=
  sourceLocalAffine (W := @LocallyOfFiniteType.{u}) (inferInstanceAs (LocallyOfFiniteType (𝟙 S)))

private lemma localIso : IsLocalIso f.{u} := by
  apply sourceLocal (W := @IsLocalIso.{u})
  constructor
  intro x
  refine ⟨⊤, trivial, ?_⟩
  rw [Category.comp_id]
  infer_instance

private lemma discrete_of_localIso {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [DiscreteTopology Z] [IsLocalIso g] : DiscreteTopology Y := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  obtain ⟨U, hx, hU⟩ := IsLocalIso.exists_isOpenImmersion (f := g) x
  let := hU
  let z : U.toScheme := ⟨x, hx⟩
  have he : (U.ι ≫ g) ⁻¹' ({(U.ι ≫ g) z} : Set Z) = ({z} : Set U.toScheme) := by
    ext w
    change (U.ι ≫ g) w = (U.ι ≫ g) z ↔ w = z
    exact ⟨fun h => (U.ι ≫ g).isOpenEmbedding.injective h, congrArg (U.ι ≫ g)⟩
  have ho : IsOpen ({z} : Set U.toScheme) := by
    rw [← he]
    exact (U.ι ≫ g).continuous.isOpen_preimage _ (isOpen_discrete _)
  simpa [z] using U.ι.isOpenEmbedding.isOpenMap _ ho

/-- The diagonal is an immersion with closed image in a discrete fiber product. -/
private lemma separated : IsSeparated f.{u} := by
  let := discreteX
  have : IsLocalIso (pullback.fst f.{u} f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsLocalIso.{u})
      (IsPullback.of_hasPullback f f).flip localIso
  let := discrete_of_localIso (pullback.fst f f)
  exact ⟨IsClosedImmersion.of_isPreimmersion _ (isClosed_discrete _)⟩

noncomputable abbrev stratum (a : A.{u}) : X.Opens := (inc a).opensRange

private lemma stratum_iso (a : A.{u}) : IsIso ((stratum a).ι ≫ f) := by
  have h : Set.range (stratum a).ι = Set.range (inc a) := by simp [stratum]
  let e := IsOpenImmersion.isoOfRangeEq (stratum a).ι (inc a) h
  have he : e.hom ≫ inc a = (stratum a).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he' : (stratum a).ι ≫ f = e.hom := by rw [← he, Category.assoc, inc_f, Category.comp_id]
  rw [he']
  infer_instance

private lemma iso_projective {Y : Scheme.{u}} (g : Y ⟶ S) [IsIso g] :
    HasProjectiveEmbedding g := by
  exact ⟨0, Over.homMk g (Category.comp_id g), inferInstanceAs (IsClosedImmersion g)⟩

private lemma stratified : HasStratification P.{u} := by
  refine ⟨A, Countable.of_equiv ℚ (Multiplicative.ofAdd.trans Equiv.ulift.symm), stratum, ?_, ?_, ?_⟩
  · apply top_le_iff.mp
    intro x _
    obtain ⟨⟨a, y⟩, rfl⟩ := (sigmaMk summands).surjective x
    rw [sigmaMk_mk]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ⟨y, rfl⟩⟩
  · exact fun _ _ hab => disjoint_opensRange_sigmaι _ _ _ hab
  · intro a
    have : IsIso ((stratum a).ι ≫ f) := stratum_iso a
    refine ⟨inferInstanceAs (LocallyOfFiniteType ((stratum a).ι ≫ f)),
      inferInstanceAs (QuasiCompact ((stratum a).ι ≫ f)), fun _ => ⊤, monotone_const,
      by simp, ?_⟩
    intro n
    let g := (⊤ : (stratum a).toScheme.Opens).ι ≫ (stratum a).ι ≫ f
    have : IsIso g :=
      inferInstanceAs (IsIso (((stratum a).toScheme.topIso).hom ≫ (stratum a).ι ≫ f))
    obtain ⟨n, i, hi⟩ := iso_projective g
    let := hi
    exact ⟨n, i, inferInstance⟩

private lemma lifted_numberField : NumberField K.{u} where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K.{u}).injective
  to_finiteDimensional := inferInstance

private lemma not_fg_rat : ¬ AddGroup.FG ℚ := by
  classical
  intro hf
  obtain ⟨s, hs, hfin⟩ := AddGroup.fg_iff.mp hf
  -- The common denominator bounds the denominators throughout the generated subgroup.
  let d := ∏ q ∈ hfin.toFinset, Rat.den q
  have hd : 0 < d := Finset.prod_pos fun q _ => q.den_pos
  let B : AddSubgroup ℚ :=
    { carrier := {q | q.den ∣ d}
      zero_mem' := by simp
      add_mem' := fun {q r} hq hr => (Rat.add_den_dvd_lcm q r).trans (Nat.lcm_dvd hq hr)
      neg_mem' := fun {q} hq => by simpa only [Set.mem_ofPred_eq, Rat.den_neg_eq_den] using hq }
  have hb : AddSubgroup.closure s ≤ B := (AddSubgroup.closure_le B).mpr fun q hq =>
    Finset.dvd_prod_of_mem Rat.den (hfin.mem_toFinset.mpr hq)
  rw [hs] at hb
  have hq : ((d + 1 : ℕ) : ℚ)⁻¹.den ∣ d := hb (AddSubgroup.mem_top _)
  simp only [Rat.den_inv, Rat.num_natCast, Int.natAbs_natCast] at hq
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd hd hq)

noncomputable local instance : CommGrpObj P.{u} := commGroup

noncomputable def indexHom (T : Over S.{u}) (x : T.left) : (T ⟶ P) →* A :=
  (LocallyConstant.evalMonoidHom x).comp
    ((yonedaGrpObjIsoOfRepresentableBy P
      (lcFunctor ⋙ forget₂ CommGrpCat GrpCat) represents).hom.app (op T)).hom

private lemma identity_mem : identityPoint P.{u} ∈ stratum 1 := by
  change (MonObj.one (X := P)).left (IsLocalRing.closedPoint K.{u}) ∈ Set.range (inc 1)
  rw [mem_range_inc]
  exact (indexHom (𝟙_ (Over S)) (IsLocalRing.closedPoint K.{u})).map_one

private lemma identity_stratum :
    (stratum 1 : Set X.{u}) = connectedComponent (identityPoint P) := by
  have : DiscreteTopology (↥P.left) := discreteX
  rw [connectedComponent_eq_singleton]
  ext x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz⟩ := identity_mem
    exact (hy.symm.trans ((congrArg (inc 1) (Subsingleton.elim y z)).trans hz))
  · rintro (rfl : x = identityPoint P)
    exact identity_mem

/-- The summand index gives a surjection from the geometric component group to the rationals. -/
private lemma component_not_fg : ¬ Group.FG (geometricComponentGroup P.{u} (stratum 1)) := by
  intro h
  let T := geometricBase K.{u}
  let x : T.left := IsLocalRing.closedPoint (AlgebraicClosure K.{u})
  let φ := indexHom T x
  have hsurj : Function.Surjective φ := by
    intro a
    refine ⟨Over.homMk (T.hom ≫ inc a) (by
      change (T.hom ≫ inc a) ≫ f = T.hom
      rw [Category.assoc, inc_f, Category.comp_id]), ?_⟩
    change label ((T.hom ≫ inc a) x) = a
    rw [Scheme.Hom.comp_apply, label_inc]
  have hker : Subgroup.closure {g : GeometricPoints P | g.left x ∈ stratum 1} ≤ φ.ker := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change label (g.left x) = 1
    exact (mem_range_inc 1 _).mp hg
  have : Group.FG (A.{u}) :=
    Group.fg_of_surjective (QuotientGroup.lift_surjective_of_surjective _ φ hsurj hker)
  let e : A.{u} ≃* Multiplicative ℚ := MulEquiv.ulift
  exact not_fg_rat (AddGroup.fg_iff_mul_fg.mpr
    (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective))

private lemma stratumHypotheses (a : A.{u}) :
    LocallyOfFiniteType ((stratum a).ι ≫ f) ∧ QuasiCompact ((stratum a).ι ≫ f) ∧
      HasProjectiveEmbedding ((stratum a).ι ≫ f) := by
  have := stratum_iso a
  exact ⟨inferInstance, inferInstance, iso_projective _⟩

end ConstantRationals

open ConstantRationals

universe u

noncomputable local instance : CommGrpObj P.{u} := commGroup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290580.main) := by
  intro h
  apply component_not_fg
  refine h K (Or.inl lifted_numberField) P smooth separated locallyFiniteType
    stratified (stratum 1) identity_stratum
    (stratumHypotheses 1).1 (stratumHypotheses 1).2.1 (stratumHypotheses 1).2.2
