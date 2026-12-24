import OMAStatements.S_mo_69961
import Mathlib

open AlgebraicGeometry CategoryTheory

namespace OMA_Helpers
open OMA.S_mo_69961

universe u

theorem pc {k : Type u} [Field k] (n : ℕ) :
    principalConclusion (MvPolynomial (Fin n) k) := by
  intro B _ _ _ h hinj q hq
  have hq' := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q hq
  obtain ⟨r, hrq, hr, H⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := MvPolynomial (Fin n) k) q.asIdeal)
  have key : ∀ b : B, IsIntegral (MvPolynomial (Fin n) k) b →
      ∃ p, algebraMap (MvPolynomial (Fin n) k) B p = b := by
    intro b hb
    obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hb.map h)
    refine ⟨p, hinj ?_⟩
    rw [AlgHom.commutes]; exact hp
  have hinjP : Function.Injective (algebraMap (MvPolynomial (Fin n) k) B) := by
    intro a b hab
    have := congrArg h hab
    simp only [AlgHom.commutes] at this
    exact IsFractionRing.injective _ (FractionRing _) this
  obtain ⟨r0, rfl⟩ := key r hr
  refine ⟨r0, hrq, ?_, ?_⟩
  · rw [Localization.awayMap_injective_iff]
    intro a ha
    exact ⟨0, by simpa using hinjP (ha.trans (map_zero _).symm)⟩
  · rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨m, hm⟩ := H a
    obtain ⟨b, hb⟩ := key _ hm
    exact ⟨b, m, hb⟩

theorem c2c {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))
    (P : Type u) [CommRing P] [IsDomain P] [Algebra k P] (x : X)
    (h : hasChart π P x) : hasCoordinates π P x := by
  obtain ⟨U, a, b, ha, hb, hcomm, u, rfl⟩ := h
  have hopen : IsOpen (Set.range b) := b.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨f, rfl⟩, hfu, hfle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self u) hopen
  set g := Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away f)))
  have hrange : Set.range g = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P)) :=
    PrimeSpectrum.localization_away_comap_range _ f
  have hg : Set.range g ⊆ Set.range b := hrange ▸ hfle
  obtain ⟨q, hq⟩ : b u ∈ Set.range g := hrange ▸ hfu
  have hf0 : f ≠ 0 := by rintro rfl; simp at hfu; exact Set.notMem_empty _ hfu
  let φ : Localization.Away f →ₐ[P] FractionRing P :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := Algebra.ofId P (FractionRing P))
      (by
        rintro ⟨_, m, rfl⟩
        refine isUnit_iff_ne_zero.mpr ?_
        intro h0
        apply pow_ne_zero m hf0
        apply IsFractionRing.injective P (FractionRing P)
        simpa using h0)
  refine ⟨Localization.Away f, inferInstance, inferInstance, IsOpenImmersion.lift b g hg ≫ a, q,
    inferInstance, ?_, ?_, inferInstance, ⟨φ, ?_⟩, ?_⟩
  · have h1 : b (IsOpenImmersion.lift b g hg q) = b u := by
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hq]
    rw [Scheme.Hom.comp_apply, b.isOpenEmbedding.injective h1]
  · rw [Category.assoc, hcomm, IsOpenImmersion.lift_fac_assoc]
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
    have := (IsLocalization.lift_mk'_spec _ _ _ _).mp hz
    simp only [mul_zero] at this
    have ha0 : a = 0 := IsFractionRing.injective P (FractionRing P) (by simpa using this)
    subst ha0
    exact IsLocalization.mk'_zero s
  · unfold isolated
    convert isOpen_univ
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subtype.ext (PrimeSpectrum.localization_comap_injective _ (Submonoid.powers f) y.2)

theorem co2ch {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))
    (n : ℕ) (x : X) (h : hasCoordinates π (MvPolynomial (Fin n) k) x) :
    hasChart π (MvPolynomial (Fin n) k) x := by
  obtain ⟨B, _, _, a, q, ha, rfl, hcomm, hft, ⟨h, hinj⟩, hiso⟩ := h
  obtain ⟨r, hrq, hbij⟩ := pc n h hinj q hiso
  let e := RingEquiv.ofBijective _ hbij
  have hcompat : (algebraMap B (Localization.Away (algebraMap _ B r))).comp
      (algebraMap (MvPolynomial (Fin n) k) B) =
      e.toRingHom.comp (algebraMap _ (Localization.Away r)) :=
    RingHom.ext fun p => by
      simp [e, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  refine ⟨Spec (CommRingCat.of (Localization.Away (algebraMap _ B r))),
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap _ B r)))) ≫ a,
    Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away (algebraMap _ B r))).comp
      (algebraMap (MvPolynomial (Fin n) k) B))), inferInstance, ?_, ?_, ?_⟩
  · rw [hcompat, show CommRingCat.ofHom (e.toRingHom.comp
        (algebraMap (MvPolynomial (Fin n) k) (Localization.Away r))) =
        CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) k) (Localization.Away r)) ≫
        CommRingCat.ofHom e.toRingHom from rfl, Spec.map_comp]
    have : IsIso (CommRingCat.ofHom e.toRingHom) :=
      ⟨⟨CommRingCat.ofHom e.symm.toRingHom, by ext x; simp, by ext x; simp⟩⟩
    infer_instance
  · rw [Category.assoc, hcomm, show CommRingCat.ofHom ((algebraMap B (Localization.Away
        (algebraMap _ B r))).comp (algebraMap (MvPolynomial (Fin n) k) B)) =
        CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) k) B) ≫
        CommRingCat.ofHom (algebraMap B (Localization.Away (algebraMap _ B r))) from rfl,
      Spec.map_comp, Category.assoc]
  · obtain ⟨q', hq'⟩ : q ∈ Set.range (PrimeSpectrum.comap
        (algebraMap B (Localization.Away (algebraMap _ B r)))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (algebraMap _ B r))
        (algebraMap _ B r)]
      exact hrq
    exact ⟨q', (congrArg a hq' : _)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_69961.main := by
  intro k _ X π n
  have H : ∀ x : X, OMA.S_mo_69961.hasChart π (MvPolynomial (Fin n) k) x ↔
      OMA.S_mo_69961.hasCoordinates π (MvPolynomial (Fin n) k) x :=
    fun x => ⟨OMA_Helpers.c2c π _ x, OMA_Helpers.co2ch π n x⟩
  exact ⟨forall_congr' H, H, OMA_Helpers.pc n⟩
