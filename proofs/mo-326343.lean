/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mjkang-estrella (upstream commit 006366c305d18febb59ed1ab397539c6a4bbe732).
Proof from @bufoproover (PR #188807, commit 851eadb0135ea7d62f4999465985484c5757fd15).
Source: https://github.com/bufoproover/open-math-agents/blob/851eadb0135ea7d62f4999465985484c5757fd15/proofs/mo-326343.lean
Changes: added source attribution, normalized line endings, and adapted the proof to the merged statement.
-/

import OMAStatements.S_mo_326343

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology Set
open OMA.S_mo_326343

namespace CurveImage

lemma plane_properties : LocallyOfFiniteType planeOverComplex ∧ QuasiCompact planeOverComplex := by
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ
  let : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let : CommRing ↥(G 0) := SetLike.GradeZero.instCommRing G
  let : Algebra ℂ ↥(G 0) := SetLike.GradeZero.instAlgebra G
  have hs : Function.Surjective (algebraMap ℂ ↥(G 0)) := by
    intro x
    have hx : (x : MvPolynomial (Fin 3) ℂ) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 0 := x.2
    rw [MvPolynomial.homogeneousSubmodule_zero] at hx
    have hx' : ∃ c : ℂ, MvPolynomial.C c = (x : MvPolynomial (Fin 3) ℂ) := by simpa using hx
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, Subtype.ext hc⟩
  have : Algebra.FiniteType ℂ ↥(G 0) := Algebra.FiniteType.of_surjective (Algebra.ofId ℂ ↥(G 0)) hs
  have : IsScalarTower ℂ ↥(G 0) (MvPolynomial (Fin 3) ℂ) := IsScalarTower.of_algebraMap_eq fun c => rfl
  have : Algebra.FiniteType ↥(G 0) (MvPolynomial (Fin 3) ℂ) := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(G 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hconst : (GradedRing.projZeroRingHom' planeGrading).comp MvPolynomial.C =
      algebraMap ℂ ↥(G 0) := by
    ext c : 1
    rw [RingHom.comp_apply]
    exact GradedRing.projZeroRingHom'_apply_coe G (algebraMap ℂ ↥(G 0) c)
  unfold planeOverComplex
  rw [hconst]
  exact ⟨inferInstance, inferInstance⟩

lemma scheme_noeth {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType π] [QuasiCompact π] : IsNoetherian X := by
  exact (isNoetherian_iff X).mpr ⟨LocallyOfFiniteType.isLocallyNoetherian π, QuasiCompact.compactSpace_of_compactSpace π⟩

lemma intermediatePrime {R : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R]
    {q r : PrimeSpectrum R} (hq : ⊥ < q) (hr : q < r) {a : R} (ha : a ≠ 0) :
    ∃ t : PrimeSpectrum R, ⊥ < t ∧ t < r ∧ a ∉ t.asIdeal := by
  classical
  have hrh : 1 < Order.height r := Order.one_lt_height_iff.mpr ⟨q, ⊥, hq, hr⟩
  let A : Ideal R := Ideal.span {a}
  have hp (P : Ideal R) (hP : P ∈ A.minimalPrimes) : ¬ r.asIdeal ≤ P := by
    have h := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes A P hP
    rw [← PrimeSpectrum.height_eq_orderHeight] at hrh
    exact fun hle => (not_le_of_gt hrh) ((Ideal.height_mono hle).trans h)
  have havoid : ¬ (r.asIdeal : Set R) ⊆ ⋃ P ∈ A.minimalPrimes, (P : Set R) := by
    intro he
    obtain ⟨P, hP, hrP⟩ := (Ideal.subset_union_prime_finite
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R A) (f := id) ⊥ ⊥
      (fun P hP _ _ => hP.isPrime)).mp he
    exact hp P hP hrP
  by_cases har : a ∈ r.asIdeal
  · obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp havoid
    let B : Ideal R := Ideal.span {b}
    obtain ⟨P, hP, hPr⟩ := Ideal.exists_minimalPrimes_le (I := B) (J := r.asIdeal) (by simpa [B] using hb)
    let t : PrimeSpectrum R := ⟨P, hP.isPrime⟩
    have hbt : b ∈ P := hP.le (Ideal.subset_span (by simp))
    have ht : Order.height t ≤ 1 := by
      rw [← PrimeSpectrum.height_eq_orderHeight]
      exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes B P hP
    have htr : t < r := lt_of_le_of_ne hPr (fun e => (not_le_of_gt hrh) (e ▸ ht))
    have hb0 : b ≠ 0 := by
      intro e
      obtain ⟨Q, hQ, _⟩ := Ideal.exists_minimalPrimes_le (I := A) (J := r.asIdeal) (by simpa [A] using har)
      exact hb' (mem_iUnion₂.mpr ⟨Q, hQ, e ▸ Q.zero_mem⟩)
    have ht0 : ⊥ < t := by
      refine bot_lt_iff_ne_bot.mpr fun e => hb0 ?_
      change b ∈ t.asIdeal at hbt
      rw [e] at hbt
      simpa using hbt
    refine ⟨t, ht0, htr, fun hat => ?_⟩
    have : t.asIdeal.IsPrime := t.isPrime
    obtain ⟨Q, hQ, hQt⟩ := Ideal.exists_minimalPrimes_le (I := A) (J := t.asIdeal) (by simpa [A] using hat)
    have hQ0 : (⊥ : PrimeSpectrum R) < ⟨Q, hQ.isPrime⟩ := by
      refine bot_lt_iff_ne_bot.mpr fun e => ha ?_
      have hQa : a ∈ (⟨Q, hQ.isPrime⟩ : PrimeSpectrum R).asIdeal := hQ.le (Ideal.subset_span (by simp))
      rw [e] at hQa
      simpa using hQa
    have he : (⟨Q, hQ.isPrime⟩ : PrimeSpectrum R) = t := by
      refine (lt_or_eq_of_le (show (⟨Q, hQ.isPrime⟩ : PrimeSpectrum R) ≤ t from hQt)).resolve_left fun hlt => ?_
      exact (not_le_of_gt (Order.one_lt_height_iff.mpr ⟨_, _, hQ0, hlt⟩)) ht
    exact hb' (mem_iUnion₂.mpr ⟨Q, hQ, by change b ∈ (⟨Q, hQ.isPrime⟩ : PrimeSpectrum R).asIdeal; rw [he]; exact hbt⟩)
  · exact ⟨q, hq, hr, fun ha' => har (hr.le ha')⟩

lemma prime_near {R : Type*} [CommRing R] [IsNoetherianRing R]
    {p q r : PrimeSpectrum R} (hpq : p < q) (hqr : q < r) {U : Set (PrimeSpectrum R)}
    (hU : IsOpen U) (hp : p ∈ U) : ∃ t ∈ U, p < t ∧ t < r := by
  have : p.asIdeal.IsPrime := p.isPrime
  let e := p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus
  have hm (x : PrimeSpectrum R) (h : p ≤ x) : x ∈ PrimeSpectrum.zeroLocus (p.asIdeal : Set R) := h
  have hpb : e.symm ⟨p, hm p le_rfl⟩ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [e.symm_apply_le]
    exact (e ⊥).2
  obtain ⟨V, ⟨a, rfl⟩, hpa, haU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  let a' := Ideal.Quotient.mk p.asIdeal a
  have ha : a' ≠ 0 := fun h => hpa (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := intermediatePrime (q := e.symm ⟨q, hm q hpq.le⟩)
    (r := e.symm ⟨r, hm r (hpq.le.trans hqr.le)⟩) (by rw [← hpb, e.symm.lt_iff_lt]; exact hpq)
    (by rw [e.symm.lt_iff_lt]; exact hqr) ha
  refine ⟨e t, haU ht₃, ?_, ?_⟩
  · rw [← hpb, e.symm_apply_lt] at ht₁
    exact ht₁
  · rwa [e.lt_symm_apply] at ht₂

lemma scheme_near {Y : Scheme} [IsLocallyNoetherian Y]
    {p q r : Y} (hpq : p ⤳ q) (hqr : q ⤳ r) (hpq' : p ≠ q) (hqr' : q ≠ r)
    {U : Set Y} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ t ∈ U, p ⤳ t ∧ t ⤳ r ∧ p ≠ t ∧ t ≠ r := by
  let C := Y.affineOpenCover
  let i := C.openCover.idx r
  let R := C.X i
  let g : Spec R ⟶ Y := C.f i
  have : IsOpenImmersion g := C.map_prop i
  let eg := g.isOpenEmbedding
  have hR : IsNoetherianRing R := isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion g)
  have hr : r ∈ range (fun x => g x) := C.openCover.covers r
  have hq : q ∈ range (fun x => g x) := hqr.mem_open eg.isOpen_range hr
  have hp' : p ∈ range (fun x => g x) := hpq.mem_open eg.isOpen_range hq
  obtain ⟨r', er⟩ := hr
  obtain ⟨q', eq⟩ := hq
  obtain ⟨p', ep⟩ := hp'
  change g r' = r at er
  change g q' = q at eq
  change g p' = p at ep
  have reflect (a b : PrimeSpectrum R) (h : g a ⤳ g b) (hne : g a ≠ g b) : a < b := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr ?_) (fun e => hne (congrArg (fun x => g x) e))
    exact eg.isInducing.specializes_iff.mp h
  obtain ⟨t, ht, hpt, htr⟩ := prime_near (reflect p' q' (by rwa [ep, eq]) (by rwa [ep, eq]))
    (reflect q' r' (by rwa [eq, er]) (by rwa [eq, er])) (hU.preimage g.continuous) (show g p' ∈ U from ep.symm ▸ hp)
  refine ⟨g t, ht, ?_, ?_, ?_, ?_⟩
  · rw [← ep]; exact ((PrimeSpectrum.le_iff_specializes _ _).mp hpt.le).map g.continuous
  · rw [← er]; exact ((PrimeSpectrum.le_iff_specializes _ _).mp htr.le).map g.continuous
  · rw [← ep]; exact fun e => hpt.ne (eg.injective e)
  · rw [← er]; exact fun e => htr.ne (eg.injective e)

lemma near_generic {Y : Type*} [TopologicalSpace Y] {s : Set Y} (hs : IsConstructible s) (p : Y) :
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, p ⤳ y → (y ∈ s ↔ p ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact s ho _ =>
    by_cases hp : p ∈ s
    · exact ⟨s, ho, hp, fun y hy _ => iff_of_true hy hp⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun y _ hpy => iff_of_false (fun hy => hp (hpy.mem_open ho hy)) hp⟩
  | union s _ t _ ihs iht =>
    obtain ⟨U, hU, hpU, h1⟩ := ihs
    obtain ⟨V, hV, hpV, h2⟩ := iht
    exact ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun y hy hpy => (h1 y hy.1 hpy).or (h2 y hy.2 hpy)⟩
  | compl s _ ih =>
    obtain ⟨U, hU, hp, h⟩ := ih
    exact ⟨U, hU, hp, fun y hy hpy => (h y hy hpy).not⟩

lemma finite_generics {Y : Type*} [TopologicalSpace Y] [QuasiSober Y] [NoetherianSpace Y]
    {s : Set Y} (hs : IsClosed s) : ∃ G : Set Y, G.Finite ∧ s = ⋃ p ∈ G, closure ({p} : Set Y) := by
  classical
  obtain ⟨C, hC, hc, hi, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  have hgen (c : C) : ∃ p, IsGenericPoint p (c : Set Y) := QuasiSober.sober (hi c c.2) (hc c c.2)
  have : Finite C := hC.to_subtype
  choose p hp using hgen
  refine ⟨range p, finite_range p, ?_⟩
  rw [he]
  ext x
  simp only [mem_sUnion, mem_iUnion, mem_range]
  constructor
  · rintro ⟨c, hc, hx⟩
    exact ⟨p ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, (hp ⟨c, hc⟩).symm ▸ hx⟩
  · rintro ⟨_, ⟨c, rfl⟩, hx⟩
    exact ⟨c, c.2, (hp c) ▸ hx⟩

lemma no_chain {Y : Type*} [TopologicalSpace Y] [T0Space Y] (hd : topologicalKrullDim Y = 1)
    {x y z : Y} (hxy : x ⤳ y) (hyz : y ⤳ z) (hne : x ≠ y) (hne' : y ≠ z) : False := by
  let C (p : Y) : IrreducibleCloseds Y := ⟨closure {p}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hlt {a b : Y} (h : a ⤳ b) (hne : a ≠ b) : C b < C a := by
    refine lt_of_le_of_ne (show (C b : Set Y) ⊆ C a from specializes_iff_closure_subset.mp h) fun he => hne ?_
    exact (show IsGenericPoint a (closure ({a} : Set Y)) from rfl).eq
      (show IsGenericPoint b (closure ({a} : Set Y)) from congrArg (fun c : IrreducibleCloseds Y => (c : Set Y)) he)
  let l₁ : LTSeries (IrreducibleCloseds Y) := (RelSeries.singleton _ (C z) : LTSeries (IrreducibleCloseds Y)).snoc (C y) (hlt hyz hne')
  have he : l₁.last = C y := RelSeries.last_snoc _ _ _
  let l := l₁.snoc (C x) (show l₁.last < C x from he.symm ▸ hlt hxy hne)
  have h : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y := Order.LTSeries.length_le_krullDim l
  rw [hd] at h
  exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ 1) h

lemma finite_nonclosed {Y : Type*} [TopologicalSpace Y] [T0Space Y] [QuasiSober Y] [NoetherianSpace Y]
    (hd : topologicalKrullDim Y = 1) : {y : Y | ¬ IsClosed ({y} : Set Y)}.Finite := by
  obtain ⟨G, hG, he⟩ := finite_generics (Y := Y) isClosed_univ
  refine hG.subset fun y hy => ?_
  have hyG : y ∈ ⋃ p ∈ G, closure ({p} : Set Y) := he ▸ mem_univ y
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyG
  suffices p = y by simpa [← this]
  by_contra hne
  have hpy : p ⤳ y := specializes_iff_mem_closure.mpr hyp
  have hy' : ¬ closure ({y} : Set Y) ⊆ {y} := fun h => hy (closure_eq_iff_isClosed.mp (Subset.antisymm h subset_closure))
  obtain ⟨z, hz, hz'⟩ := not_subset.mp hy'
  exact no_chain hd hpy (specializes_iff_mem_closure.mpr hz) hne (fun e => hz' (by simp [e]))

lemma finite_of_closed_points {Y : Type*} [TopologicalSpace Y] [QuasiSober Y] [NoetherianSpace Y]
    {s : Set Y} (hs : IsClosed s) (hp : ∀ y ∈ s, IsClosed ({y} : Set Y)) : s.Finite := by
  obtain ⟨G, hG, he⟩ := finite_generics hs
  refine hG.subset fun x hx => ?_
  rw [he] at hx
  obtain ⟨p, hpG, hxp⟩ := mem_iUnion₂.mp hx
  have hps : p ∈ s := he.symm ▸ mem_iUnion₂.mpr ⟨p, hpG, subset_closure (mem_singleton p)⟩
  rw [(hp p hps).closure_eq] at hxp
  rwa [mem_singleton_iff.mp hxp]

lemma finish {Y : Scheme} [IsLocallyNoetherian Y] [NoetherianSpace ↥Y] {s G : Set Y} (hG : G.Finite)
    (hGs : G ⊆ s) (he : closure s = ⋃ p ∈ G, closure ({p} : Set Y))
    (hs : (s ∩ {y | ¬ IsClosed ({y} : Set Y)}).Finite)
    (hop : ∀ p ∈ G, ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, p ⤳ y → y ∈ s) :
    IsLocallyClosed s := by
  classical
  have hc {p : Y} (hp : p ∈ G) {y : Y} (hpy : p ⤳ y) (hneq : p ≠ y) : IsClosed ({y} : Set Y) := by
    by_contra hy
    have hy' : ¬ closure ({y} : Set Y) ⊆ {y} := fun h => hy (closure_eq_iff_isClosed.mp (Subset.antisymm h subset_closure))
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hy'
    obtain ⟨U, hU, hpU, hUs⟩ := hop p hp
    let B : Set Y := (s ∩ {y | ¬ IsClosed ({y} : Set Y)}) ∩ (closure {p} \ {p})
    have hB : B.Finite := hs.subset inter_subset_left
    let F : Set Y := ⋃ b ∈ B, closure {b}
    have hF : IsClosed F := hB.isClosed_biUnion fun _ _ => isClosed_closure
    have hpF : p ∉ F := by
      intro h
      obtain ⟨b, hb, hbp⟩ := mem_iUnion₂.mp h
      have hp_b := specializes_iff_mem_closure.mpr hb.2.1
      exact hb.2.2 (mem_singleton_iff.mpr ((show IsGenericPoint b (closure ({p} : Set Y)) from
        Subset.antisymm (specializes_iff_closure_subset.mp hp_b)
          (specializes_iff_closure_subset.mp (specializes_iff_mem_closure.mpr hbp))).eq rfl))
    obtain ⟨t, ht, hpt, htz, hnept, hnetz⟩ := scheme_near hpy (specializes_iff_mem_closure.mpr hz) hneq
      (fun e => hz' (by simp [e])) (hU.inter hF.isOpen_compl) ⟨hpU, hpF⟩
    have htB : t ∈ B := ⟨⟨hUs t ht.1 hpt, fun htclosed => hnetz (by
      have hz₁ := specializes_iff_mem_closure.mp htz
      rw [htclosed.closure_eq] at hz₁
      exact (mem_singleton_iff.mp hz₁).symm)⟩, specializes_iff_mem_closure.mp hpt,
      fun h => hnept (mem_singleton_iff.mp h).symm⟩
    exact ht.2 (mem_iUnion₂.mpr ⟨t, htB, subset_closure (mem_singleton t)⟩)
  choose U hU hpU hUs using hop
  let A : G → Set Y := fun p => closure {(p : Y)} \ U p p.2
  have hA (p : G) : (A p).Finite := finite_of_closed_points (isClosed_closure.sdiff (hU p p.2)) fun y hy =>
    hc p.2 (specializes_iff_mem_closure.mpr hy.1) (fun e => hy.2 (e ▸ hpU p p.2))
  have : Finite G := hG.to_subtype
  have hmiss : (closure s \ s).Finite := (finite_iUnion hA).subset fun y hy => by
    obtain ⟨p, hp, hy'⟩ := mem_iUnion₂.mp (he ▸ hy.1)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hy', fun h => hy.2 (hUs p hp y h (specializes_iff_mem_closure.mpr hy'))⟩
  have hclosed : IsClosed (closure s \ s) := by
    have hh : IsClosed (⋃ y ∈ closure s \ s, ({y} : Set Y)) := hmiss.isClosed_biUnion fun y hy => by
      obtain ⟨p, hp, hy'⟩ := mem_iUnion₂.mp (he ▸ hy.1)
      exact hc hp (specializes_iff_mem_closure.mpr hy') (fun e => hy.2 (e ▸ hGs hp))
    convert hh using 1
    ext y
    simp [and_comm]
  have e : closure s \ (closure s \ s) = s := sdiff_sdiff_cancel_left subset_closure
  rw [← e]
  exact ⟨_, _, hclosed.isOpen_compl, isClosed_closure, Set.inter_comm _ _⟩

end CurveImage

open CurveImage

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_326343.main := by
  intro X _ π _ _ hd f hf _
  have hft := plane_properties.1
  have hqc := plane_properties.2
  have hY := scheme_noeth planeOverComplex
  have hX := scheme_noeth π
  have hJ := LocallyOfFiniteType.jacobsonSpace planeOverComplex
  have h_f : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ planeOverComplex) := hf ▸ ‹LocallyOfFiniteType π›
    exact locallyOfFiniteType_of_comp f planeOverComplex
  let s := range f
  have hs : IsConstructible s := by
    simpa only [s, image_univ] using f.isConstructible_image IsConstructible.univ
  obtain ⟨G, hG, he⟩ := finite_generics (Y := ↥X) isClosed_univ
  have hG' : (f '' G).Finite := hG.image _
  have hGs : f '' G ⊆ s := image_subset_range _ _
  change IsLocallyClosed s
  refine finish hG' hGs ?_ ?_ ?_
  · apply Subset.antisymm
    · apply closure_minimal _ (hG'.isClosed_biUnion fun _ _ => isClosed_closure)
      rintro _ ⟨x, rfl⟩
      obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (he ▸ mem_univ x)
      exact mem_iUnion₂.mpr ⟨f p, mem_image_of_mem _ hp,
        specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hpx).map f.continuous)⟩
    · exact iUnion₂_subset fun p hp => closure_mono (singleton_subset_iff.mpr (hGs hp))
  · refine ((finite_nonclosed hd).image f).subset ?_
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, fun h => hx ?_, rfl⟩
    exact f.closePoints_subset_preimage_closedPoints h
  · intro p hp
    obtain ⟨U, hU, hpU, hUs⟩ := near_generic hs p
    exact ⟨U, hU, hpU, fun y hy hpy => (hUs y hy hpy).mpr (hGs hp)⟩
