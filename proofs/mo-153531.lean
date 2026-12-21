import OMAStatements.S_mo_153531

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_153531

namespace OMA.P_mo_153531

lemma surjective_iff_reflectsInitialPullbacks {X Y : Scheme} (f : X ⟶ Y) :
    Surjective f ↔ ReflectsInitialPullbacks f := by
  constructor
  · intro hf Z g hp
    rw [isInitial_iff_isEmpty] at hp ⊢
    have hs : Surjective (pullback.snd f g) := inferInstance
    refine ⟨fun z => ?_⟩
    obtain ⟨p, _⟩ := hs.surj z
    exact hp.false p
  · intro h
    constructor
    intro y
    by_contra hy
    have hp : IsEmpty ↑(pullback f (Y.fromSpecResidueField y)) := by
      rw [Scheme.isEmpty_pullback_iff, Scheme.range_fromSpecResidueField]
      exact Set.disjoint_singleton_right.mpr hy
    have he := isInitial_iff_isEmpty.mp
      (h _ (Y.fromSpecResidueField y) (isInitial_iff_isEmpty.mpr hp))
    exact he.false (IsLocalRing.closedPoint (Y.residueField y))

private abbrev K := ZMod 2

private abbrev D := TrivSqZeroExt K K

private def projection : D →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

private def inclusion : K →+* D :=
  TrivSqZeroExt.inlHom K K

private lemma projection_surjective : Function.Surjective projection :=
  TrivSqZeroExt.fst_surjective

private lemma spectrum_projection_surjective :
    Surjective (Spec.map (CommRingCat.ofHom projection)) := by
  constructor
  change Function.Surjective (PrimeSpectrum.comap projection)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ projection_surjective]
  apply Set.eq_univ_of_forall
  intro p
  rw [PrimeSpectrum.mem_zeroLocus]
  intro d hd
  have hz : d.fst = 0 := hd
  have he : d = TrivSqZeroExt.inr d.snd := TrivSqZeroExt.ext hz rfl
  apply p.isPrime.mem_of_pow_mem 2
  rw [he, pow_two, TrivSqZeroExt.inr_mul_inr]
  exact p.asIdeal.zero_mem

private lemma spectrum_projection_not_epi :
    ¬ Epi (Spec.map (CommRingCat.ofHom projection)) := by
  intro hf
  let q := CommRingCat.ofHom projection
  let i := CommRingCat.ofHom inclusion
  have hi : i ≫ q = 𝟙 (CommRingCat.of K) := by
    ext
    rfl
  have hsection : Spec.map q ≫ Spec.map i = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [← Spec.map_comp, hi, Spec.map_id]
  have hcancel : Spec.map i ≫ Spec.map q = 𝟙 (Spec (CommRingCat.of D)) := by
    apply (cancel_epi (Spec.map q)).mp
    rw [← Category.assoc, hsection, Category.id_comp, Category.comp_id]
  rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj] at hcancel
  have he := congrArg (fun a : CommRingCat.of D ⟶ CommRingCat.of D =>
    (a.hom (TrivSqZeroExt.inr 1)).snd) hcancel
  exact zero_ne_one he

lemma exists_finite_surjective_not_epi :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y),
      IsAffine X ∧ AlgebraicGeometry.IsNoetherian X ∧ AlgebraicGeometry.IsNoetherian Y ∧
      X.IsSeparated ∧ Y.IsSeparated ∧ IsFinite f ∧ Surjective f ∧ ¬ Epi f := by
  let : Finite D := inferInstanceAs (Finite (K × K))
  let q := CommRingCat.ofHom projection
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q projection_surjective
  exact ⟨Spec (CommRingCat.of K), Spec (CommRingCat.of D), Spec.map q,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, spectrum_projection_surjective, spectrum_projection_not_epi⟩

end OMA.P_mo_153531

theorem OMA.solution : type_of% @OMA.S_mo_153531.main :=
  ⟨fun _ _ f => OMA.P_mo_153531.surjective_iff_reflectsInitialPullbacks f,
    OMA.P_mo_153531.exists_finite_surjective_not_epi⟩
