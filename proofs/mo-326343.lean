import OMAStatements.S_mo_326343
import Mathlib

namespace OMA.S_mo_326343

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace Set
open scoped Classical

universe u

-- Incomparability contracts strict chains. Lying over and going up lift them.
private lemma ringKrullDim_eq_of_integral_injective
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    ringKrullDim B = ringKrullDim A := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
    intro P Q hPQ
    have : P.asIdeal.IsPrime := P.isPrime
    exact Ideal.IsIntegral.comap_lt_comap hPQ
  · change Order.krullDim (PrimeSpectrum A) ≤ Order.krullDim (PrimeSpectrum B)
    rw [Order.krullDim]
    refine iSup_le fun chain ↦ ?_
    obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective A B chain.head
    have : P.asIdeal.IsPrime := P.isPrime
    have : P.asIdeal.LiesOver chain.head.asIdeal :=
      ⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
    obtain ⟨lifted, hlength, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain P.asIdeal
    rw [← hlength]
    exact le_iSup (fun c : LTSeries (PrimeSpectrum B) ↦ (c.length : WithBot ℕ∞)) lifted

-- Noether normalization computes both dimensions from the same polynomial ring.
private lemma normalization_dimensions (k D : Type u) [Field k] [CommRing D]
    [IsDomain D] [Algebra k D] [Algebra.FiniteType k D] :
    ∃ n : ℕ, ringKrullDim D = n ∧ Algebra.trdeg k D = n := by
  obtain ⟨n, g, hg, hInt⟩ := exists_integral_inj_algHom_of_fg k D
  let P := MvPolynomial (Fin n) k
  let : Algebra P D := g.toRingHom.toAlgebra
  have : IsScalarTower k P D := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : FaithfulSMul P D := (faithfulSMul_iff_algebraMap_injective P D).2 hg
  have : Algebra.IsIntegral P D := algebraMap_isIntegral_iff.1 hInt
  have : Algebra.IsAlgebraic P D := inferInstance
  refine ⟨n, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_integral_injective P D]
    simp [P, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  · have h := trdeg_add_eq k P (A := D)
    simpa [P, trdeg_eq_zero (R := P) (A := D), MvPolynomial.trdeg_of_isDomain] using h.symm

private lemma ringKrullDim_le_of_finiteType_injection
    {k A B : Type u} [Field k] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (g : A →ₐ[k] B) (hg : Function.Injective g) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨m, hAm, hAm'⟩ := normalization_dimensions k A
  obtain ⟨n, hBn, hBn'⟩ := normalization_dimensions k B
  have h := trdeg_le_of_injective g hg
  rw [hAm', hBn', Nat.cast_le] at h
  rw [hAm, hBn]
  exact_mod_cast h

-- Each constructible set is constant on some neighborhood of the generic point.
private lemma constructible_mem_nhds_generic {T : Type*} [TopologicalSpace T]
    {x : T} {s : Set T} (hx : IsGenericPoint x (univ : Set T))
    (hs : IsConstructible s) (hxs : x ∈ s) : s ∈ 𝓝 x := by
  suffices hsides : s ∈ 𝓝 x ∨ sᶜ ∈ 𝓝 x from
    hsides.resolve_right fun hc ↦ (mem_of_mem_nhds hc) hxs
  clear hxs
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases hxU : x ∈ U
    · exact Or.inl (hU.mem_nhds hxU)
    · have hUempty : U = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hne ↦ hxU ((hx.mem_open_set_iff hU).2 (by simpa using hne)))
      simp [hUempty]
  | union s _ t _ hs ht =>
    rcases hs with hs | hs
    · exact Or.inl (Filter.mem_of_superset hs subset_union_left)
    rcases ht with ht | ht
    · exact Or.inl (Filter.mem_of_superset ht subset_union_right)
    · exact Or.inr (by simpa using Filter.inter_mem hs ht)
  | compl s _ hs =>
    simpa [or_comm] using hs

-- A point missed by the union lies in the boundary of at least one member.
private lemma finite_closed_boundary_iUnion {T ι : Type*} [TopologicalSpace T] [Finite ι]
    (s : ι → Set T)
    (h : ∀ i, (closure (s i) \ s i).Finite ∧
      ∀ x ∈ closure (s i) \ s i, IsClosed ({x} : Set T)) :
    (closure (⋃ i, s i) \ ⋃ i, s i).Finite ∧
      ∀ x ∈ closure (⋃ i, s i) \ ⋃ i, s i, IsClosed ({x} : Set T) := by
  have hsub : closure (⋃ i, s i) \ ⋃ i, s i ⊆ ⋃ i, closure (s i) \ s i := by
    rw [closure_iUnion_of_finite]
    rintro x ⟨hx, hnot⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi, fun hxi ↦ hnot (mem_iUnion.mpr ⟨i, hxi⟩)⟩
  refine ⟨(finite_iUnion fun i ↦ (h i).1).subset hsub, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
  exact (h i).2 x hi

private lemma finite_closed_boundary_image {T U : Type*} [TopologicalSpace T]
    [TopologicalSpace U] {e : T → U} (he : IsClosedEmbedding e) {s : Set T}
    (hfin : (closure s \ s).Finite)
    (hclosed : ∀ x ∈ closure s \ s, IsClosed ({x} : Set T)) :
    (closure (e '' s) \ e '' s).Finite ∧
      ∀ y ∈ closure (e '' s) \ e '' s, IsClosed ({y} : Set U) := by
  rw [he.closure_image_eq, ← image_sdiff he.injective]
  refine ⟨hfin.image e, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa only [image_singleton] using he.isClosedMap _ (hclosed x hx)

private lemma isLocallyClosed_of_finite_closed_boundary {T : Type*} [TopologicalSpace T]
    {s : Set T} (hfin : (closure s \ s).Finite)
    (hclosed : ∀ x ∈ closure s \ s, IsClosed ({x} : Set T)) :
    IsLocallyClosed s := by
  have hc : IsClosed (closure s \ s) := by
    rw [← biUnion_of_singleton (closure s \ s)]
    exact hfin.isClosed_biUnion hclosed
  have heq : closure s \ (closure s \ s) = s := by
    rw [sdiff_sdiff_right, sdiff_self, empty_union, inter_eq_right.mpr subset_closure]
  exact heq ▸ isClosed_closure.isLocallyClosed.inter hc.isOpen_compl.isLocallyClosed

private lemma finite_basicOpen_complement {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] {a : A} (ha : a ≠ 0) :
    ((PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))ᶜ).Finite ∧
      ∀ x ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))ᶜ,
        IsClosed ({x} : Set (PrimeSpectrum A)) := by
  let I : Ideal A := Ideal.span {a}
  have hcontains : ∀ x ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))ᶜ,
      I ≤ x.asIdeal := by
    intro x hx
    apply (x.asIdeal.span_singleton_le_iff_mem).mpr
    change x ∉ PrimeSpectrum.basicOpen a at hx
    simpa only [PrimeSpectrum.mem_basicOpen, not_not] using hx
  have hmax (J : Ideal A) (hJ : J.IsPrime) (hIJ : I ≤ J) : J.IsMaximal := by
    apply hJ.isMaximal_of_ne_bot
    intro h
    have hmem := hIJ (Ideal.subset_span (mem_singleton a))
    exact ha (by simpa [h] using hmem)
  refine ⟨?_, fun x hx ↦ (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).2
    (hmax x.asIdeal x.isPrime (hcontains x hx))⟩
  apply Set.Finite.of_injOn (t := I.minimalPrimes) (f := PrimeSpectrum.asIdeal) _
    (fun _ _ _ _ h ↦ PrimeSpectrum.ext h) (Ideal.finite_minimalPrimes_of_isNoetherianRing A I)
  intro x hx
  refine ⟨⟨x.isPrime, hcontains x hx⟩, ?_⟩
  intro J hJ hJx
  exact (hmax J hJ.1 hJ.2).eq_of_le x.isPrime.ne_top hJx |>.symm.le

private lemma finite_closed_boundary_comap_of_injective
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (g : A →+* B) (hg : Function.Injective g) (hft : g.FiniteType) :
    (closure (range (PrimeSpectrum.comap g)) \ range (PrimeSpectrum.comap g)).Finite ∧
      ∀ x ∈ closure (range (PrimeSpectrum.comap g)) \ range (PrimeSpectrum.comap g),
        IsClosed ({x} : Set (PrimeSpectrum A)) := by
  let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : IsGenericPoint η (univ : Set (PrimeSpectrum A)) := by
    rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  have hmem : η ∈ range (PrimeSpectrum.comap g) :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ hg)⟩
  have hconstructible := PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (constructible_mem_nhds_generic hη hconstructible hmem)
  have ha0 : a ≠ 0 := by
    change η ∈ PrimeSpectrum.basicOpen a at ha
    rwa [PrimeSpectrum.mem_basicOpen, show η.asIdeal = ⊥ from rfl, Ideal.mem_bot] at ha
  obtain ⟨hfin, hclosed⟩ := finite_basicOpen_complement ha0
  have hmissing : closure (range (PrimeSpectrum.comap g)) \ range (PrimeSpectrum.comap g) ⊆
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))ᶜ :=
    fun _ hx ha ↦ hx.2 (hsub ha)
  exact ⟨hfin.subset hmissing, fun x hx ↦ hclosed x (hmissing hx)⟩

-- Pass through the spectrum of the quotient by the kernel, a closed subscheme.
private lemma finite_closed_boundary_comap_domain
    {k A B : Type u} [Field k] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (g : A →ₐ[k] B) (hdim : ringKrullDim B ≤ 1) :
    (closure (range (PrimeSpectrum.comap g.toRingHom)) \
      range (PrimeSpectrum.comap g.toRingHom)).Finite ∧
      ∀ x ∈ closure (range (PrimeSpectrum.comap g.toRingHom)) \
        range (PrimeSpectrum.comap g.toRingHom), IsClosed ({x} : Set (PrimeSpectrum A)) := by
  let I := RingHom.ker g
  have : I.IsPrime := RingHom.ker_isPrime g
  let q := Ideal.Quotient.mk I
  let g' := Ideal.kerLiftAlg g
  have hg' : Function.Injective g' := Ideal.kerLiftAlg_injective g
  have hfactor : g'.toRingHom.comp q = g.toRingHom := rfl
  have : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  have : IsNoetherianRing (A ⧸ I) := Algebra.FiniteType.isNoetherianRing k _
  have hdim' : ringKrullDim (A ⧸ I) ≤ 1 :=
    (ringKrullDim_le_of_finiteType_injection g' hg').trans hdim
  have : Ring.KrullDimLE 1 (A ⧸ I) := Ring.krullDimLE_iff.mpr (by simpa using hdim')
  have hft : g'.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (A ⧸ I))
    change (g'.toRingHom.comp (algebraMap k (A ⧸ RingHom.ker g))).FiniteType
    have heq : g'.toRingHom.comp (algebraMap k (A ⧸ RingHom.ker g)) = algebraMap k B :=
      RingHom.ext g'.commutes
    rw [heq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨hfin, hclosed⟩ := finite_closed_boundary_comap_of_injective g'.toRingHom hg' hft
  rw [← hfactor, PrimeSpectrum.comap_comp, range_comp]
  exact finite_closed_boundary_image
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective)
    hfin hclosed

-- The spectra of the quotients by the minimal primes cover the source spectrum.
private lemma finite_closed_boundary_comap
    {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (g : A →ₐ[k] B) (hdim : ringKrullDim B ≤ 1) :
    (closure (range (PrimeSpectrum.comap g.toRingHom)) \
      range (PrimeSpectrum.comap g.toRingHom)).Finite ∧
      ∀ x ∈ closure (range (PrimeSpectrum.comap g.toRingHom)) \
        range (PrimeSpectrum.comap g.toRingHom), IsClosed ({x} : Set (PrimeSpectrum A)) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k _
  let primes := minimalPrimes B
  have : Finite primes := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  let gq (q : primes) := (Ideal.Quotient.mkₐ k q.val).comp g
  have hcover : (⋃ q : primes, range (PrimeSpectrum.comap (gq q).toRingHom)) =
      range (PrimeSpectrum.comap g.toRingHom) := by
    have hcomp (q : primes) : PrimeSpectrum.comap (gq q).toRingHom =
        PrimeSpectrum.comap g.toRingHom ∘ PrimeSpectrum.comap (Ideal.Quotient.mk q.val) :=
      PrimeSpectrum.comap_comp _ _
    simp_rw [hcomp, range_comp]
    apply subset_antisymm
    · exact iUnion_subset fun _ ↦ image_subset_range _ _
    · rintro _ ⟨x, rfl⟩
      obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ x.asIdeal)
      refine mem_iUnion.mpr ⟨⟨q, hq⟩, x, ?_, rfl⟩
      simpa only [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] using hqx
  rw [← hcover]
  refine finite_closed_boundary_iUnion _ fun q ↦ ?_
  have : q.val.IsPrime := IsMinimalPrime.isPrime q.property
  have : Algebra.FiniteType k (B ⧸ q.val) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q.val)
      (Ideal.Quotient.mkₐ_surjective k q.val)
  exact finite_closed_boundary_comap_domain (gq q)
    ((ringKrullDim_le_of_surjective (Ideal.Quotient.mk q.val)
      Ideal.Quotient.mk_surjective).trans hdim)

private lemma finite_closed_boundary_spec {k : Type u} [Field k]
    {A B : CommRingCat.{u}} (q : Spec A ⟶ Spec (CommRingCat.of k))
    (g : Spec B ⟶ Spec A) [LocallyOfFiniteType q] [LocallyOfFiniteType (g ≫ q)]
    (hdim : topologicalKrullDim (Spec B) ≤ 1) :
    (closure (range g) \ range g).Finite ∧
      ∀ x ∈ closure (range g) \ range g, IsClosed ({x} : Set (Spec A)) := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective q
  obtain ⟨b, rfl⟩ := Spec.map_surjective g
  have ha : a.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have hba : (b.hom.comp a.hom).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (show LocallyOfFiniteType (Spec.map (a ≫ b)) by simpa only [Spec.map_comp])
  let : Algebra k A := a.hom.toAlgebra
  let : Algebra k B := (b.hom.comp a.hom).toAlgebra
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp ha
  have : Algebra.FiniteType k B := RingHom.finiteType_algebraMap.mp hba
  let bAlg : A →ₐ[k] B := { b.hom with commutes' := fun _ ↦ rfl }
  have hdim' : ringKrullDim B ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hdim
  exact finite_closed_boundary_comap bAlg hdim'

private lemma isLocallyClosed_range_to_spec {k : Type u} [Field k]
    {X : Scheme.{u}} {A : CommRingCat.{u}} [CompactSpace X]
    (q : Spec A ⟶ Spec (CommRingCat.of k)) (g : X ⟶ Spec A)
    [LocallyOfFiniteType q] [LocallyOfFiniteType (g ≫ q)]
    (hdim : topologicalKrullDim X ≤ 1) : IsLocallyClosed (range g) := by
  let C := X.affineCover.finiteSubcover
  have e : range g = ⋃ i : C.I₀, range (C.f i ≫ g) := by
    apply subset_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨i, y, rfl⟩ := C.exists_eq x
      exact mem_iUnion.mpr ⟨i, y, rfl⟩
    · refine iUnion_subset fun i ↦ ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨C.f i y, rfl⟩
  rw [e]
  have h (i : C.I₀) : (closure (range (C.f i ≫ g)) \ range (C.f i ≫ g)).Finite ∧
      ∀ x ∈ closure (range (C.f i ≫ g)) \ range (C.f i ≫ g),
        IsClosed ({x} : Set (Spec A)) := by
    have hft : LocallyOfFiniteType ((C.f i ≫ g) ≫ q) := by
      rw [Category.assoc]
      infer_instance
    exact @finite_closed_boundary_spec k _ A _ q (C.f i ≫ g) inferInstance hft
      ((C.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim)
  obtain ⟨hfin, hclosed⟩ := finite_closed_boundary_iUnion _ h
  exact isLocallyClosed_of_finite_closed_boundary hfin hclosed

-- Restrict to the affine opens of the target and use the finite-source-cover lemma.
private lemma isLocallyClosed_range_of_curve {k : Type u} [Field k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y)
    [LocallyOfFiniteType p] [QuasiCompact p] [LocallyOfFiniteType q]
    (hover : f ≫ q = p) (hdim : topologicalKrullDim X ≤ 1) :
    IsLocallyClosed (range f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := ⟨by
    simpa only [preimage_univ] using
      QuasiCompact.isCompact_preimage (f := p) univ isOpen_univ isCompact_univ⟩
  have : IsNoetherian X := ⟨⟩
  have : NoetherianSpace X := inferInstance
  apply (Y.affineCover.isOpenCover_opensRange.isLocallyClosed_iff_coe_preimage).mpr
  intro i
  let V := (Y.affineCover.f i).opensRange
  let e := (isAffineOpen_opensRange (Y.affineCover.f i)).isoSpec
  let g := (f ∣_ V) ≫ e.hom
  let qV := e.inv ≫ V.ι ≫ q
  have : LocallyOfFiniteType qV := by dsimp [qV]; infer_instance
  have : LocallyOfFiniteType (g ≫ qV) := by
    have heq : g ≫ qV = (f ⁻¹ᵁ V).ι ≫ p := by
      dsimp only [g, qV]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι_assoc, hover]
    rw [heq]
    infer_instance
  have : NoetherianSpace (f ⁻¹ᵁ V).toScheme :=
    (f ⁻¹ᵁ V).ι.isOpenEmbedding.isInducing.noetherianSpace
  have hlocal := isLocallyClosed_range_to_spec qV g
    ((f ⁻¹ᵁ V).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim)
  have hr : e.hom ⁻¹' range g = range (f ∣_ V) := by
    change e.hom ⁻¹' range (e.hom ∘ ⇑(f ∣_ V)) = _
    rw [range_comp, preimage_image_eq _ e.hom.isOpenEmbedding.injective]
  have hl := hlocal.preimage e.hom.continuous
  rw [hr] at hl
  have hr' : range (f ∣_ V) = Subtype.val ⁻¹' range f :=
    (congrArg Set.range (morphismRestrict_base f V)).trans
      (Set.range_restrictPreimage V.carrier f)
  exact hr' ▸ hl

-- The degree-zero subring consists of constants. Finite type then follows from
-- the polynomial generators and the finite-type result for the Proj structure map.
private lemma locallyOfFiniteType_planeOverComplex : LocallyOfFiniteType planeOverComplex := by
  let c : ℂ →+* planeGrading 0 :=
    (GradedRing.projZeroRingHom' planeGrading).comp MvPolynomial.C
  have hc (r : ℂ) : (c r : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C r := by
    let z : planeGrading 0 := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 3) r⟩
    exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe planeGrading z)
  have hsurj : Function.Surjective c := by
    intro z
    have hz : (z : MvPolynomial (Fin 3) ℂ) ∈ (1 : Submodule ℂ (MvPolynomial (Fin 3) ℂ)) := by
      simpa only [planeGrading, MvPolynomial.homogeneousSubmodule_zero] using z.property
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp hz
    exact ⟨r, Subtype.ext ((hc r).trans hr)⟩
  have hcomp : (algebraMap (planeGrading 0) (MvPolynomial (Fin 3) ℂ)).comp c =
      algebraMap ℂ (MvPolynomial (Fin 3) ℂ) := RingHom.ext hc
  have hft : (algebraMap (planeGrading 0) (MvPolynomial (Fin 3) ℂ)).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    rw [hcomp]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : Algebra.FiniteType (planeGrading 0) (MvPolynomial (Fin 3) ℂ) :=
    RingHom.finiteType_algebraMap.mp hft
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom c)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.FiniteType.of_surjective c hsurj)
  change LocallyOfFiniteType (Proj.toSpecZero planeGrading ≫ Spec.map (CommRingCat.ofHom c))
  infer_instance

end OMA.S_mo_326343

theorem OMA.solution : type_of% @OMA.S_mo_326343.main := by
  intro X _ p _ _ hdim f hover _
  have := OMA.S_mo_326343.locallyOfFiniteType_planeOverComplex
  exact OMA.S_mo_326343.isLocallyClosed_range_of_curve p _ f hover hdim.le
