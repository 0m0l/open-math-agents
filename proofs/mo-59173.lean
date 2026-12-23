import OMAStatements.S_mo_59173

open OMA.S_mo_59173
open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_59173

def shift : ℕ ≃ Unit ⊕ ℕ where
  toFun
    | 0 => Sum.inl ()
    | n+1 => Sum.inr n
  invFun
    | Sum.inl _ => 0
    | Sum.inr n => n+1
  left_inv n := by cases n <;> rfl
  right_inv x := by cases x <;> simp

noncomputable def fracEquivAux (K L : Type) [Field K] [Field L]
    [Algebra (MvPolynomial ℕ ℚ) K] [IsFractionRing (MvPolynomial ℕ ℚ) K]
    [Algebra (MvPolynomial Unit K) L] [IsFractionRing (MvPolynomial Unit K) L] :
    K ≃+* L := by
  let R := MvPolynomial ℕ ℚ
  let A := MvPolynomial Unit R
  let B := MvPolynomial Unit K
  letI : Algebra A B := MvPolynomial.algebraMvPolynomial
  letI : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' rfl
  let M := (nonZeroDivisors R).map (MvPolynomial.C : R →+* A)
  letI : IsLocalization M B := MvPolynomial.isLocalization _ _
  have hinj : Function.Injective (algebraMap A B) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R K)
  have heq : (nonZeroDivisors B).comap (algebraMap A B) = nonZeroDivisors A := by
    ext a
    simp [mem_nonZeroDivisors_iff_ne_zero, map_eq_zero_iff _ hinj]
  letI : IsFractionRing A L := by
    change IsLocalization (nonZeroDivisors A) L
    rw [← heq]
    apply IsLocalization.localization_localization_isLocalization_of_has_all_units M
    exact fun _ hu => hu.mem_nonZeroDivisors
  let e : R ≃+* A :=
    (MvPolynomial.renameEquiv ℚ shift).toRingEquiv.trans (MvPolynomial.sumRingEquiv ℚ Unit ℕ)
  exact IsFractionRing.ringEquivOfRingEquiv e

noncomputable def fracEquiv : FractionRing (MvPolynomial ℕ ℚ) ≃+*
    FractionRing (MvPolynomial Unit (FractionRing (MvPolynomial ℕ ℚ))) :=
  fracEquivAux _ _

lemma regularStalk (F : Type) [Field F] (x : PrimeSpectrum F) :
    IsRegularLocalRing ((Spec.structureSheaf F).presheaf.stalk x) := by
  let e := IsLocalization.algEquiv x.asIdeal.primeCompl
    (Localization.AtPrime x.asIdeal) ((Spec.structureSheaf F).presheaf.stalk x)
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

end OMA.P_mo_59173

open OMA.P_mo_59173

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59173.main) := by
  intro h
  let k := FractionRing (MvPolynomial ℕ ℚ)
  let B := MvPolynomial Unit k
  let L := FractionRing B
  let X := Spec (CommRingCat.of L)
  let Y := Spec (CommRingCat.of B)
  let pX : X ⟶ Spec (CommRingCat.of k) := Spec.map fracEquiv.toCommRingCatIso.hom
  let pY : Y ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
  letI : IsIso pX := by dsimp [pX]; infer_instance
  letI : LocallyOfFiniteType pX := inferInstance
  letI : LocallyOfFiniteType pY := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : IsNoetherian X := isNoetherian_Spec.mpr inferInstance
  letI : IsNoetherian Y := isNoetherian_Spec.mpr inferInstance
  have hx : topologicalKrullDim X < ⊤ := by
    change topologicalKrullDim (PrimeSpectrum L) < ⊤
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 0)
  have hy : topologicalKrullDim Y < ⊤ := by
    change topologicalKrullDim (PrimeSpectrum B) < ⊤
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    dsimp [B]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  letI : ConnectedSpace X := by change ConnectedSpace (PrimeSpectrum L); infer_instance
  have hr (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := by
    change IsRegularLocalRing ((Spec.structureSheaf L).presheaf.stalk x)
    exact regularStalk L x
  let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap B L))
  letI : Epi (CommRingCat.ofHom (algebraMap B L)) := IsLocalization.epi (nonZeroDivisors B) L
  letI : Mono f := by
    change Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap B L)).op)
    infer_instance
  obtain ⟨Z, u, i, hu, hi, eq⟩ := h k X Y pX pY hx hy inferInstance hr f inferInstance
  have hu' : IsHomeomorph (u : X → Z) :=
    MorphismProperty.universally_le _ _ hu
  have he : Set.range f = Set.range i := by
    rw [← eq]
    change Set.range (i ∘ u) = _
    rw [Set.range_comp, hu'.surjective.range_eq, Set.image_univ]
  let q : PrimeSpectrum B := ⟨⊥, Ideal.bot_prime⟩
  have hq : Set.range f = {q} := by
    change Set.range (PrimeSpectrum.comap (algebraMap B L)) = {q}
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change PrimeSpectrum.comap (algebraMap B L) y = q
      apply PrimeSpectrum.ext
      have e : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime y.asIdeal
      rw [PrimeSpectrum.comap_asIdeal, e, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective B L)]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨default, ?_⟩
      change PrimeSpectrum.comap (algebraMap B L) (default : PrimeSpectrum L) = q
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal, show (default : PrimeSpectrum L).asIdeal = ⊥ from Ideal.eq_bot_of_prime _, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective B L)]
  have hd : Dense (Set.range f) := by
    change DenseRange (PrimeSpectrum.comap (algebraMap B L))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap B L)).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective B L)]
    exact bot_le
  letI : IsImmersion i := hi
  obtain ⟨U, C, hU, hC, hUC⟩ := i.isLocallyClosed_range
  rw [← he] at hUC
  have hCU : C = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hd.closure_eq]
    exact hC.closure_subset_iff.mpr (hUC ▸ Set.inter_subset_right)
  rw [hCU, Set.inter_univ, hq] at hUC
  have ho : IsOpen {q} := hUC ▸ hU
  letI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hc := ((PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing q).out 0 1).mp ho
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hc.isClosed
  exact Polynomial.not_isField k ((MvPolynomial.uniqueAlgEquiv k Unit).symm.toRingEquiv.isField (Ring.isField_iff_maximal_bot.mpr hm))
