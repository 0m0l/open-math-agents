import OMAStatements.S_mo_130575

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open OMA.S_mo_130575
open scoped nonZeroDivisors

namespace OMA.P_mo_130575

noncomputable section
universe u

variable {S X Y : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} {f : X ⟶ Y}

lemma fiberMap_fac (h : f ≫ b = a) (p : S) :
    fiberMap a b f h p ≫ b.fiberι p = a.fiberι p ≫ f := by
  simp only [fiberMap, Scheme.Hom.fiberι, pullback.map, Category.comp_id]
  exact pullback.lift_fst _ _ _

lemma fiberMap_isPullback (h : f ≫ b = a) (p : S) :
    IsPullback (a.fiberι p) (fiberMap a b f h p) f (b.fiberι p) := by
  refine IsPullback.of_bot ?_ (fiberMap_fac h p).symm (IsPullback.of_hasPullback _ _)
  rw [h]
  have he : fiberMap a b f h p ≫ b.fiberToSpecResidueField p =
      a.fiberToSpecResidueField p := by
    simp only [fiberMap, Scheme.Hom.fiberToSpecResidueField, pullback.map, Category.comp_id]
    exact pullback.lift_snd _ _ _
  change IsPullback (a.fiberι p) (fiberMap a b f h p ≫ b.fiberToSpecResidueField p)
    a (S.fromSpecResidueField p)
  exact he.symm ▸ (IsPullback.of_hasPullback a (S.fromSpecResidueField p))

lemma degree_pullback {T X Y Z : Scheme.{u}} {s : T ⟶ X} {g : T ⟶ Z}
    {f : X ⟶ Y} {j : Z ⟶ Y} {n : ℕ} (hp : IsPullback s g f j)
    (hf : FiniteDegree f n) : FiniteDegree g n := by
  have : IsFinite f := hf.1
  have : Flat f := hf.2.1
  refine ⟨MorphismProperty.of_isPullback hp hf.1,
    MorphismProperty.of_isPullback hp hf.2.1, ?_⟩
  intro z
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hp]
  exact hf.2.2 _

lemma degree_local [IsProper f] {n : ℕ}
    (hf : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ FiniteDegree (f ∣_ U) n) :
    FiniteDegree f n := by
  have hFlat : HasAffineProperty (@Flat : MorphismProperty Scheme.{u})
      (sourceAffineLocally RingHom.Flat) := HasRingHomProperty.HasAffineProperty _
  have := (HasAffineProperty.iff.mp hFlat).1
  have : IsFinite f := by
    have : LocallyQuasiFinite f := by
      apply (Scheme.Hom.quasiFiniteLocus_eq_top_iff (f := f)).mp
      apply top_le_iff.mp
      intro x _
      obtain ⟨U, hx, H⟩ := hf (f x)
      have : IsFinite (f ∣_ U) := H.1
      let z : (f ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
      have hh := (f ∣_ U).quasiFiniteAt z
      rw [← Scheme.Hom.quasiFiniteAt_comp_iff (g := U.ι), morphismRestrict_ι,
        Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion] at hh
      exact hh
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  have : Flat f := IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := (@Flat : MorphismProperty Scheme.{u})) (f := f) (fun y => by
      obtain ⟨U, hy, H⟩ := hf y
      exact ⟨U, hy, H.2.1⟩)
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  obtain ⟨U, hy, H⟩ := hf y
  have hr := H.2.2 (⟨y, hy⟩ : U)
  exact (Scheme.Hom.finrank_of_isPullback (f ⁻¹ᵁ U).ι (f ∣_ U) f U.ι
    (isPullback_morphismRestrict f U).flip (⟨y, hy⟩ : U)).symm.trans hr

lemma degree_local_baseChange {T Z : Scheme.{u}} {s : T ⟶ X} {g : T ⟶ Z}
    {j : Z ⟶ Y} [IsProper f] {n : ℕ} (hp : IsPullback s g f j)
    (hf : ∀ z : Z, ∃ U : Y.Opens, j z ∈ U ∧ FiniteDegree (f ∣_ U) n) :
    FiniteDegree g n := by
  have : IsProper g := MorphismProperty.of_isPullback hp (inferInstanceAs (IsProper f))
  apply degree_local
  intro z
  obtain ⟨U, hz, H⟩ := hf z
  refine ⟨j ⁻¹ᵁ U, hz, ?_⟩
  have hG := (isPullback_morphismRestrict g (j ⁻¹ᵁ U)).flip
  have hF := (isPullback_morphismRestrict f U).flip
  let i : (g ⁻¹ᵁ (j ⁻¹ᵁ U)).toScheme ⟶ (f ⁻¹ᵁ U).toScheme :=
    hF.lift ((g ⁻¹ᵁ (j ⁻¹ᵁ U)).ι ≫ s) ((g ∣_ (j ⁻¹ᵁ U)) ≫ (j ∣_ U)) (by
      rw [Category.assoc, hp.w, ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc, Category.assoc, morphismRestrict_ι])
  have hi : i ≫ (f ⁻¹ᵁ U).ι = (g ⁻¹ᵁ (j ⁻¹ᵁ U)).ι ≫ s := hF.lift_fst _ _ _
  have hi' : i ≫ (f ∣_ U) = (g ∣_ (j ⁻¹ᵁ U)) ≫ (j ∣_ U) := hF.lift_snd _ _ _
  refine degree_pullback (s := i) (j := j ∣_ U) ?_ H
  refine IsPullback.of_right ?_ hi' hF
  rw [hi, morphismRestrict_ι]
  exact hG.paste_horiz hp

lemma finite_closed_away_from_zero {R : Type u} [CommRing R] [IsDedekindDomain R]
    (C : Set (PrimeSpectrum R)) (hC : IsClosed C) (h₀ : zeroPrime R ∉ C) : C.Finite := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).mp hC
  have hI : I ≠ ⊥ := by
    intro e
    subst e
    apply h₀
    show ((⊥ : Ideal R) : Set R) ⊆ (zeroPrime R).asIdeal
    exact Set.Subset.rfl
  refine Set.Finite.of_injOn (f := fun p : PrimeSpectrum R => p.asIdeal)
    ?_ ?_ I.finite_minimalPrimes_of_isNoetherianRing
  · intro p hp
    change I ≤ p.asIdeal at hp
    refine ⟨⟨p.isPrime, hp⟩, ?_⟩
    intro q hq hle
    have hq₀ : q ≠ ⊥ := fun he => hI (by simpa [he] using hq.2)
    exact ((hq.1.isMaximal_of_ne_bot hq₀).eq_of_le p.isPrime.ne_top hle).ge
  · intro p _ q _ he
    exact PrimeSpectrum.ext he

lemma prime_zero_flat {R : Type u} [CommRing R] [IsDomain R] :
    Flat ((Spec (CommRingCat.of R)).fromSpecResidueField (zeroPrime R)) := by
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
    (CommRingCat.of R) (zeroPrime R)]
  have hg : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap R (⊥ : Ideal R).ResidueField))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ R⁰))
  exact Flat.comp _ _ (hg := hg)

lemma stalk_iso_of_flat_surjective {V W : Scheme.{u}} (g : V ⟶ W)
    [Flat g] [SurjectiveOnStalks g] (v : V) : IsIso (g.stalkMap v) := by
  let φ := (g.stalkMap v).hom
  have : IsLocalHom φ := inferInstanceAs (IsLocalHom (g.stalkMap v).hom)
  let := φ.toAlgebra
  have : Module.Flat (W.presheaf.stalk (g v)) (V.presheaf.stalk v) := Flat.stalkMap g v
  have : Module.FaithfullyFlat (W.presheaf.stalk (g v)) (V.presheaf.stalk v) := Module.FaithfullyFlat.of_flat_of_isLocalHom
    (A := W.presheaf.stalk (g v)) (B := V.presheaf.stalk v)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨FaithfulSMul.algebraMap_injective _ _, g.stalkMap_surjective v⟩

lemma finite_near_generic {R : Type u} [CommRing R] [IsDedekindDomain R]
    {X Y : Scheme.{u}} {a : X ⟶ Spec (CommRingCat.of R)}
    {b : Y ⟶ Spec (CommRingCat.of R)} {f : X ⟶ Y} (h : f ≫ b = a)
    [IsProper f] (hf : IsFinite (fiberMap a b f h (zeroPrime R)))
    {y : Y} (hy : b y = zeroPrime R) :
    ∃ U : Y.Opens, y ∈ U ∧ IsFinite (f ∣_ U) := by
  let p : (Spec (CommRingCat.of R) : Scheme) := zeroPrime R
  have : Flat ((Spec (CommRingCat.of R)).fromSpecResidueField p) := prime_zero_flat
  have : IsFinite (fiberMap a b f h p) := hf
  have hq (x : X) (hx : a x = p) : f.QuasiFiniteAt x := by
    obtain ⟨z, rfl⟩ : x ∈ Set.range (a.fiberι p) := by
      rw [Scheme.Hom.range_fiberι]
      exact hx
    have : Flat (a.fiberι p) :=
      inferInstanceAs (Flat (pullback.fst a ((Spec (CommRingCat.of R)).fromSpecResidueField p)))
    have : Flat (b.fiberι p) :=
      inferInstanceAs (Flat (pullback.fst b ((Spec (CommRingCat.of R)).fromSpecResidueField p)))
    have : IsIso ((a.fiberι p).stalkMap z) :=
      stalk_iso_of_flat_surjective (a.fiberι p) z
    have : IsIso ((b.fiberι p).stalkMap (fiberMap a b f h p z)) :=
      stalk_iso_of_flat_surjective (b.fiberι p) _
    have hz := (fiberMap a b f h p).quasiFiniteAt z
    have hh : (fiberMap a b f h p ≫ b.fiberι p).QuasiFiniteAt z := by
      rw [Scheme.Hom.QuasiFiniteAt, Scheme.Hom.stalkMap_comp]
      exact (RingHom.QuasiFinite.respectsIso.cancel_left_isIso
        ((b.fiberι p).stalkMap (fiberMap a b f h p z)) ((fiberMap a b f h p).stalkMap z)).mpr hz
    rw [fiberMap_fac h p] at hh
    rw [Scheme.Hom.QuasiFiniteAt, Scheme.Hom.stalkMap_comp] at hh
    exact (RingHom.QuasiFinite.respectsIso.cancel_right_isIso
      (f.stalkMap (a.fiberι p z)) ((a.fiberι p).stalkMap z)).mp hh
  let U : Y.Opens := ⟨(f '' (f.quasiFiniteLocus : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ f.quasiFiniteLocus.2.isClosed_compl).isOpen_compl⟩
  have hyU : y ∈ U := by
    rintro ⟨x, hx, rfl⟩
    apply hx
    apply hq
    rw [← h, Scheme.Hom.comp_apply]
    exact hy
  refine ⟨U, hyU, ?_⟩
  have : IsProper (f ∣_ U) := inferInstance
  have : LocallyQuasiFinite (f ∣_ U) := by
    apply (Scheme.Hom.quasiFiniteLocus_eq_top_iff (f := f ∣_ U)).mp
    apply top_le_iff.mp
    intro x _
    rw [Scheme.Hom.mem_quasiFiniteLocus, ← Scheme.Hom.quasiFiniteAt_comp_iff (g := U.ι),
      morphismRestrict_ι, Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion]
    by_contra hbad
    exact x.2 ⟨(f ⁻¹ᵁ U).ι x, hbad, rfl⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

open scoped TensorProduct

lemma flat_tensor_iff (A B T : Type u) [CommRing A] [CommRing B] [CommRing T]
    [Algebra A B] [Algebra A T] :
    Flat (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A T)))) ↔ Module.Flat T (T ⊗[A] B) := by
  let e := (pullbackSpecIso A T B).symm ≪≫ pullbackSymmetry _ _
  have he : e.hom ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A T))) =
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A] B))) := by
    simp [e, pullbackSymmetry_hom_comp_snd]
  have hT : Flat (Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A] B)))) ↔
      Module.Flat T (T ⊗[A] B) :=
    Flat.SpecMap_iff.trans RingHom.flat_algebraMap_iff
  rw [← hT, ← he]
  constructor
  · intro H
    exact Flat.comp _ _
  · intro H
    have hh := Flat.comp e.inv (e.hom ≫ pullback.snd _ _)
    rwa [Iso.inv_hom_id_assoc] at hh

lemma affine_flat_near (A B : CommRingCat.{u}) [IsNoetherianRing A] (φ : A ⟶ B) (q : PrimeSpectrum A)
    (hfinite : IsFinite (Spec.map φ))
    (hflat : Flat (pullback.snd (Spec.map φ) (Spec.map
      (CommRingCat.ofHom (algebraMap A (Localization.AtPrime q.asIdeal)))))) :
    ∃ r : A, r ∉ q.asIdeal ∧ Flat (pullback.snd (Spec.map φ) (Spec.map
      (CommRingCat.ofHom (algebraMap A (Localization.Away r))))) := by
  let : Algebra A B := φ.hom.toAlgebra
  let T := Localization.AtPrime q.asIdeal
  have : Module.Finite A B := (IsFinite.SpecMap_iff φ).mp hfinite
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite _ _
  have : Module.Flat T (T ⊗[A] B) := (flat_tensor_iff A B T).mp hflat
  have : Module.Finite T (T ⊗[A] B) := inferInstance
  have : Module.Free T (T ⊗[A] B) := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers
      q.asIdeal.primeCompl (TensorProduct.mk A T B 1) T
  have : Module.Free (Localization.Away r) (LocalizedModule.Away r B) := hfree
  refine ⟨r, hr, (flat_tensor_iff A B (Localization.Away r)).mpr ?_⟩
  exact Module.Flat.of_linearEquiv (LocalizedModule.equivTensorProduct (.powers r) B).symm

lemma flat_near_generic {R : Type u} [CommRing R] [IsDedekindDomain R]
    {X Y : Scheme.{u}} {a : X ⟶ Spec (CommRingCat.of R)}
    {b : Y ⟶ Spec (CommRingCat.of R)} {f : X ⟶ Y} (h : f ≫ b = a)
    [IsProper f] [IsProper b] (hf : IsFinite (fiberMap a b f h (zeroPrime R)))
    (hflat : Flat (fiberMap a b f h (zeroPrime R)))
    {y : Y} (hy : b y = zeroPrime R) :
    ∃ U : Y.Opens, y ∈ U ∧ IsFinite (f ∣_ U) ∧ Flat (f ∣_ U) := by
  obtain ⟨V, hyV, hV⟩ := finite_near_generic h hf hy
  obtain ⟨A, j, hj, q, hq⟩ := Scheme.exists_Spec_apply_eq (X := V.toScheme) (⟨y, hyV⟩ : V)
  change PrimeSpectrum A at q
  let i := j ≫ V.ι
  have : IsOpenImmersion i := inferInstance
  have hiq : i q = y := by
    change (j q).1 = y
    exact congrArg Subtype.val hq
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion i
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp inferInstance
  let Z := pullback f i
  have hpb : IsPullback (pullback.fst f i) (pullback.snd f i) f i :=
    IsPullback.of_hasPullback _ _
  have : IsFinite (pullback.snd f i) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_right' hpb (isPullback_morphismRestrict f V).flip) hV
  have : IsAffine Z := isAffine_of_isAffineHom (pullback.snd f i)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ pullback.snd f i)
  have hQ : IsPullback (Z.isoSpec.inv ≫ pullback.fst f i) (Spec.map φ) f i := by
    have hh : IsPullback Z.isoSpec.inv (Spec.map φ) (pullback.snd f i) (𝟙 (Spec A)) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ]⟩
    simpa only [Category.id_comp] using hh.paste_horiz hpb
  have hfinφ : IsFinite (Spec.map φ) := MorphismProperty.of_isPullback
    (IsPullback.of_right' hQ (isPullback_morphismRestrict f V).flip) hV
  let T := Localization.AtPrime q.asIdeal
  let l := Spec.map (CommRingCat.ofHom (algebraMap A T))
  obtain ⟨β, hβ⟩ := Spec.map_surjective (i ≫ b)
  have hbq : PrimeSpectrum.comap β.hom q = zeroPrime R := by
    change Spec.map β q = _
    rw [hβ]
    change b (i q) = _
    exact (congrArg b hiq).trans hy
  have hu (s : R⁰) : IsUnit (((algebraMap A T).comp β.hom) s) := by
    apply IsLocalization.map_units T (⟨β s, ?_⟩ : q.asIdeal.primeCompl)
    change s.1 ∉ (PrimeSpectrum.comap β.hom q).asIdeal
    rw [hbq]
    exact nonZeroDivisors.ne_zero s.2
  let p : (Spec (CommRingCat.of R) : Scheme) := zeroPrime R
  let k := (Spec (CommRingCat.of R)).fromSpecResidueField p
  let liftMap : (⊥ : Ideal R).ResidueField →+* T := IsLocalization.lift hu
  let e := Scheme.Spec.residueFieldIso (CommRingCat.of R) (zeroPrime R)
  let m₀ := CommRingCat.ofHom (algebraMap R (⊥ : Ideal R).ResidueField)
  let c : Spec (CommRingCat.of T) ⟶ Spec ((Spec (CommRingCat.of R)).residueField p) :=
    Spec.map (CommRingCat.ofHom liftMap) ≫ Spec.map e.hom
  have he : Spec.map e.inv ≫ Spec.map m₀ = k :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
      (CommRingCat.of R) (zeroPrime R)
  have hk : Spec.map e.hom ≫ k = Spec.map m₀ := by
    rw [← he, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    rfl
  have hm : m₀ ≫ CommRingCat.ofHom liftMap =
      β ≫ CommRingCat.ofHom (algebraMap A T) :=
    CommRingCat.hom_ext (IsLocalization.lift_comp hu)
  have hc : c ≫ k = (l ≫ i) ≫ b := by
    calc
      c ≫ k =
          Spec.map (CommRingCat.ofHom liftMap) ≫ (Spec.map e.hom ≫ k) :=
        Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom liftMap) ≫ Spec.map m₀ :=
        congrArg (fun g => Spec.map (CommRingCat.ofHom liftMap) ≫ g) hk
      _ = Spec.map (m₀ ≫ CommRingCat.ofHom liftMap) := (Spec.map_comp _ _).symm
      _ = Spec.map (β ≫ CommRingCat.ofHom (algebraMap A T)) := congrArg Spec.map hm
      _ = (l ≫ i) ≫ b := by
        rw [Spec.map_comp, hβ]
        exact (Category.assoc _ _ _).symm
  let d := pullback.lift (l ≫ i) c hc.symm
  have hd : d ≫ b.fiberι p = l ≫ i := pullback.lift_fst _ _ _
  have hLocal := (IsPullback.of_hasPullback (Spec.map φ) l).paste_horiz hQ
  rw [← hd] at hLocal
  have hflatφ : Flat (pullback.snd (Spec.map φ) l) :=
    MorphismProperty.of_isPullback (IsPullback.of_right' hLocal (fiberMap_isPullback h p)) hflat
  obtain ⟨r, hr, hrflat⟩ := affine_flat_near A _ φ q hfinφ hflatφ
  let l' := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  let i' := l' ≫ i
  have : IsOpenImmersion i' := inferInstance
  let U := i'.opensRange
  have hU : y ∈ U := by
    have hmem : q ∈ Set.range l' := by
      rw [show Set.range l' = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) from
        PrimeSpectrum.localization_away_comap_range _ _]
      exact hr
    obtain ⟨q', hq'⟩ := hmem
    exact ⟨q', by rw [Scheme.Hom.comp_apply, hq', hiq]⟩
  have hW := (IsPullback.of_hasPullback (Spec.map φ) l').paste_horiz hQ
  have : Flat (pullback.snd (Spec.map φ) l') := hrflat
  have hW' : Flat (hW.isoPullback.inv ≫ pullback.snd (Spec.map φ) l') := inferInstance
  rw [hW.isoPullback_inv_snd] at hW'
  have hbase := IsPullback.of_hasPullback f i'
  have hi' : i' = (l' ≫ j) ≫ V.ι := (Category.assoc _ _ _).symm
  rw [hi'] at hbase
  have hfin : IsFinite (pullback.snd f i') := MorphismProperty.of_isPullback
    (IsPullback.of_right' hbase (isPullback_morphismRestrict f V).flip) hV
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact ⟨U, hU, ((MorphismProperty.arrow_mk_iso_iff (@IsFinite : MorphismProperty Scheme.{u}))
    (morphismRestrictOpensRange f i')).mpr hfin,
    ((MorphismProperty.arrow_mk_iso_iff (@Flat : MorphismProperty Scheme.{u}))
    (morphismRestrictOpensRange f i')).mpr hW'⟩

lemma degree_near_generic {R : Type u} [CommRing R] [IsDedekindDomain R]
    {X Y : Scheme.{u}} {a : X ⟶ Spec (CommRingCat.of R)}
    {b : Y ⟶ Spec (CommRingCat.of R)} {f : X ⟶ Y} (h : f ≫ b = a)
    [IsProper f] [IsProper b] [Flat b] {n : ℕ}
    (hn : FiniteDegree (fiberMap a b f h (zeroPrime R)) n)
    {y : Y} (hy : b y = zeroPrime R) :
    ∃ U : Y.Opens, y ∈ U ∧ FiniteDegree (f ∣_ U) n := by
  obtain ⟨U, hyU, hfin, hflat⟩ := flat_near_generic h hn.1 hn.2.1 hy
  refine ⟨U, hyU, hfin, hflat, ?_⟩
  let g := f ∣_ U
  have : IsFinite g := hfin
  have : Flat g := hflat
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : LocallyOfFinitePresentation g := inferInstance
  let p : (Spec (CommRingCat.of R) : Scheme) := zeroPrime R
  have : LocallyOfFinitePresentation b := inferInstance
  have hzero : Dense ({p} : Set (PrimeSpectrum R)) := by
    change Dense ({zeroPrime R} : Set (PrimeSpectrum R))
    rw [dense_iff_closure_eq, PrimeSpectrum.closure_singleton]
    refine Set.eq_univ_of_forall fun x => ?_
    show (⊥ : Ideal R) ≤ x.asIdeal
    exact bot_le
  have hdense : Dense ((U.ι ≫ b) ⁻¹' ({p} : Set (PrimeSpectrum R))) :=
    hzero.preimage (b.isOpenMap.comp U.ι.isOpenMap)
  have hclosed := g.isLocallyConstant_finrank.isClosed_fiber n
  suffices hs : (U.ι ≫ b) ⁻¹' ({p} : Set (PrimeSpectrum R)) ⊆ {x | g.finrank x = n} by
    intro x
    exact (hclosed.closure_subset_iff.mpr hs) (hdense x)
  intro x hx
  obtain ⟨z, hz⟩ : U.ι x ∈ Set.range (b.fiberι p) := by
    rw [Scheme.Hom.range_fiberι]
    exact hx
  let T := pullback U.ι (b.fiberι p)
  let i := pullback.fst U.ι (b.fiberι p)
  let j := pullback.snd U.ι (b.fiberι p)
  obtain ⟨w, hw⟩ : x ∈ Set.range i := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨z, hz⟩
  subst x
  have hg := IsPullback.of_hasPullback g i
  have ho := hg.paste_horiz (isPullback_morphismRestrict f U).flip
  have he : i ≫ U.ι = j ≫ b.fiberι p := pullback.condition
  rw [he] at ho
  have ho' := IsPullback.of_right' ho (fiberMap_isPullback h p)
  have : IsFinite (fiberMap a b f h p) := hn.1
  have : Flat (fiberMap a b f h p) := hn.2.1
  change g.finrank (i w) = n
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ hg,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ ho']
  exact hn.2.2 _

lemma finite_degree_exceptions {R : Type u} [CommRing R] [IsDedekindDomain R]
    {X Y : Scheme.{u}} {a : X ⟶ Spec (CommRingCat.of R)}
    {b : Y ⟶ Spec (CommRingCat.of R)} {f : X ⟶ Y} (h : f ≫ b = a)
    [IsProper f] [IsProper b] [Flat b] {n : ℕ}
    (hn : FiniteDegree (fiberMap a b f h (zeroPrime R)) n) :
    {p : PrimeSpectrum R | p ≠ zeroPrime R ∧
      ¬ FiniteDegree (fiberMap a b f h p) n}.Finite := by
  let G : Set Y := {y | ∃ U : Y.Opens, y ∈ U ∧ FiniteDegree (f ∣_ U) n}
  have hG : IsOpen G := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨U, hy, H⟩
    exact ⟨U, fun z hz => ⟨U, hz, H⟩, U.2, hy⟩
  let C : Set (PrimeSpectrum R) := b '' Gᶜ
  have hC : IsClosed C := b.isClosedMap _ hG.isClosed_compl
  have hzero : zeroPrime R ∉ C := by
    rintro ⟨y, hy, he⟩
    exact hy (degree_near_generic h hn he)
  refine (finite_closed_away_from_zero C hC hzero).subset ?_
  intro p hp
  by_contra hbad
  apply hp.2
  refine degree_local_baseChange (fiberMap_isPullback h p) ?_
  intro z
  change b.fiberι p z ∈ G
  by_contra hz
  apply hbad
  refine ⟨b.fiberι p z, hz, ?_⟩
  have hz' : b.fiberι p z ∈ Set.range (b.fiberι p) := ⟨z, rfl⟩
  have he := Scheme.Hom.range_fiberι b (p : (Spec (CommRingCat.of R) : Scheme))
  rw [he] at hz'
  exact hz'

/-- A closed subscheme of projective space over an affine base is proper over that base. -/
lemma proper_of_projective {R : Type u} [CommRing R] {X : Scheme.{u}}
    {a : X ⟶ Spec (CommRingCat.of R)} (h : ProjectiveOver a) : IsProper a := by
  obtain ⟨m, hm⟩ := h
  let B := MvPolynomial (Fin (m + 1)) R
  let A := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R
  let := MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := R)
  obtain ⟨i, hi, ha⟩ := hm
  have hsur : Function.Surjective (algebraMap R (A 0)) := by
    intro x
    refine ⟨(x.1 : B).coeff 0, Subtype.ext ?_⟩
    change MvPolynomial.C ((x.1 : B).coeff 0) = x.1
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (m + 1))).mpr x.2)).symm
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (A 0)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ hsur)
  have : IsScalarTower R (A 0) B :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A 0) (A := B) fun _ => rfl
  have : Algebra.FiniteType (A 0) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (A 0) B
  rw [← ha]
  infer_instance

end
end OMA.P_mo_130575

theorem OMA.solution : type_of% @OMA.S_mo_130575.main := by
  intro K _ _ X Y a b f h n _ _ ha hb hX hY hdX hdY hf hcX hcY hn
  have : IsProper a := OMA.P_mo_130575.proper_of_projective ha
  have : IsProper b := OMA.P_mo_130575.proper_of_projective hb
  have : IsProper (f ≫ b) := h.symm ▸ inferInstanceAs (IsProper a)
  have : IsProper f := IsProper.of_comp f b
  exact OMA.P_mo_130575.finite_degree_exceptions h hn
