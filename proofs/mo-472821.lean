import OMAStatements.S_mo_472821

open OMA.S_mo_472821
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence IsLocalRing Module
open scoped TensorProduct Pointwise

namespace OMA.P_mo_472821

universe u

set_option maxHeartbeats 3000000 in
lemma descend {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.FaithfullyFlat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (n : ℕ) {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.Finite S N] [Nontrivial N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (rs : List S) (hlen : rs.length = n) (hmem : ∀ r ∈ rs, r ∈ maximalIdeal S)
    (hreg : IsRegular N rs) :
    ∃ ts : List R, ts.length = n ∧ (∀ r ∈ ts, r ∈ maximalIdeal R) ∧ IsRegular M ts := by
  classical
  induction n generalizing M N rs with
  | zero => exact ⟨[], rfl, by simp, IsRegular.nil R M⟩
  | succ n ih =>
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (show rs ≠ [] by rintro rfl; simp at hlen)
    have hy := (isRegular_cons_iff N y ys).mp hreg
    have fi : Function.Injective f := by
      intro x z hz
      apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) M
      apply hf.equiv.injective
      simpa [IsBaseChange.equiv_tmul] using hz
    have hHom : Subsingleton ((R ⧸ maximalIdeal R) →ₗ[R] M) := by
      apply subsingleton_of_forall_eq 0
      intro g
      apply LinearMap.ext
      intro x
      apply fi
      rw [LinearMap.zero_apply, map_zero]
      have hle : maximalIdeal S ≤ (LinearMap.toSpanSingleton S N (f (g x))).ker := by
        rw [← hm, Ideal.map_le_iff_le_comap]
        intro a ha
        change (algebraMap R S a) • f (g x) = 0
        rw [IsScalarTower.algebraMap_smul S a, ← f.map_smul, ← g.map_smul]
        have hax : a • x = 0 := by
          rw [← Ideal.annihilator_quotient (I := maximalIdeal R)] at ha
          exact Module.mem_annihilator.mp ha x
        simp [hax]
      have hzero := hle (hmem y List.mem_cons_self)
      apply hy.1
      simpa using hzero
    obtain ⟨r, hr, hregular⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hHom
    rw [Ideal.annihilator_quotient] at hr
    have hrS : algebraMap R S r ∈ maximalIdeal S := hm ▸ Ideal.mem_map_of_mem _ hr
    have hregularS : IsSMulRegular (ModuleCat.of S N) (algebraMap R S r) := hregular.of_flat_of_isBaseChange hf
    let M' := QuotSMulTop r M
    let N' := QuotSMulTop (algebraMap R S r) N
    letI : Nontrivial M' := nontrivial_quotSMulTop_of_mem_maximalIdeal M hr
    letI : Nontrivial N' := nontrivial_quotSMulTop_of_mem_maximalIdeal N hrS
    let e := (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop r M S).symm ≪≫ₗ
      QuotSMulTop.congr ((algebraMap R S) r) hf.equiv
    have hg : IsBaseChange S (e.toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R S M' 1) :=
      IsBaseChange.of_equiv e (fun _ ↦ by simp)
    let K := ModuleCat.of S (S ⧸ maximalIdeal S)
    have hK : Module.support S K = PrimeSpectrum.zeroLocus (maximalIdeal S) := by
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    have hlt : maximalIdeal S • (⊤ : Submodule S N) < ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator S N))).symm.lt_top
    have hExt := ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal S) K hK.subset
      (ModuleCat.of S N) hlt (y :: ys) hmem hreg
    have hExt' : ∀ i < n, Subsingleton (Ext K (ModuleCat.of S N') i) := by
      intro i hi
      have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExt i (by omega))
      have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExt (i + 1) (by omega))
      exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        ((Ext.covariant_sequence_exact₃' K hregularS.smulShortComplex_shortExact i (i + 1) rfl))
        (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
    have hlt' : maximalIdeal S • (⊤ : Submodule S N') < ⊤ :=
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator S N'))).symm.lt_top
    obtain ⟨us, hu, hum, hur⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext
      (maximalIdeal S) n (ModuleCat.of S N') hlt' K hK hExt'
    obtain ⟨ts, ht, htm, htr⟩ := ih hg us hu hum hur
    refine ⟨r :: ts, by simp [ht], ?_, (isRegular_cons_iff M r ts).mpr ⟨hregular, htr⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hr
    · exact htm a ha

lemma local_eq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    localRingDepth R = localRingDepth S ∧ ringKrullDim R = ringKrullDim S := by
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  letI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  constructor
  · unfold localRingDepth
    apply le_antisymm
    · refine iSup_le fun ⟨rs, hmR, hr⟩ ↦ ?_
      have hmS : ∀ r ∈ rs.map (algebraMap R S), r ∈ maximalIdeal S := by
        intro r h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        exact hm ▸ Ideal.mem_map_of_mem _ (hmR a ha)
      simpa using le_iSup (fun s : {rs : List S // (∀ r ∈ rs, r ∈ maximalIdeal S) ∧ IsRegular S rs} ↦
        (s.1.length : ℕ∞)) ⟨rs.map (algebraMap R S), hmS, hr.of_faithfullyFlat⟩
    · refine iSup_le fun ⟨rs, hmS, hr⟩ ↦ ?_
      obtain ⟨ts, ht, htm, htr⟩ := descend hm rs.length (IsBaseChange.linearMap R S) rs rfl hmS hr
      rw [← ht]
      exact le_iSup (fun s : {rs : List R // (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular R rs} ↦
        (s.1.length : ℕ∞)) ⟨ts, htm, htr⟩
  · letI : (maximalIdeal S).LiesOver (maximalIdeal R) := ⟨(IsLocalRing.maximalIdeal_comap _).symm⟩
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal S)]
    have hbot : (maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))) = ⊥ :=
      Ideal.map_mk_eq_bot_of_le hm.ge
    haveI : Nontrivial (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
      Ideal.Quotient.nontrivial_iff.mpr (by rw [hm]; exact (maximalIdeal.isMaximal S).ne_top)
    simp [hbot, Ideal.height_bot]

set_option maxHeartbeats 1000000 in
lemma stalk_eq {X Y : Scheme} [IsLocallyNoetherian X] (f : Y ⟶ X) [Etale f] (y : Y) :
    localRingDepth (X.presheaf.stalk (f y)) = localRingDepth (Y.presheaf.stalk y) ∧
    ringKrullDim (X.presheaf.stalk (f y)) = ringKrullDim (Y.presheaf.stalk y) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hflat := Flat.stalkMap f y
  have hunr := FormallyUnramified.stalkMap f y
  have hess := LocallyOfFiniteType.stalkMap f y
  algebraize [(f.stalkMap y).hom]
  have : IsLocalHom (f.stalkMap y).hom := inferInstance
  exact local_eq

end OMA.P_mo_472821

open OMA.P_mo_472821

theorem OMA.solution : type_of% @OMA.S_mo_472821.main := by
  intro k X hX
  constructor
  · intro Y f hf h y
    have he := stalk_eq f y
    simpa only [← he.1, ← he.2] using h (f y)
  · intro U h x
    change X.Cover (Scheme.precoverage @Etale) at U
    have hU := (Scheme.ofArrows_mem_precoverage_iff @Etale).mp U.mem₀
    obtain ⟨i, y, rfl⟩ := hU.1 x
    haveI : Etale (U.f i) := hU.2 i
    have he := stalk_eq (U.f i) y
    simpa only [he.1, he.2] using h i y
