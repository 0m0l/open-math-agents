import OMAStatements.S_mo_125469

open OMA.S_mo_125469
open IsLocalRing

namespace OMA.P_mo_125469

lemma regular_local_quot {A : Type*} [CommRing A] [IsRegularLocalRing A]
    (x : A) (hx : x ∈ maximalIdeal A) (hx2 : x ∉ (maximalIdeal A)^2) :
    IsRegularLocalRing (A ⧸ Ideal.span {x}) := by
  classical
  let m := maximalIdeal A
  let I : Ideal A := Ideal.span {x}
  have hI : I ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hx
  letI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI)
  let π := Ideal.Quotient.mk I
  letI : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian m)
  change Ideal.span (s : Set A) = m at hspan
  have hm : ∀ y ∈ s, y ∈ m := fun y hy => hspan ▸ Ideal.subset_span hy
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (show x ∈ Ideal.span (s : Set A) from hspan ▸ hx)
  simp only [smul_eq_mul] at hc
  have he : ∃ y ∈ s, c y ∉ m := by
    by_contra! hn
    apply hx2
    rw [← hc, pow_two]
    exact Submodule.sum_mem _ fun y hy => Ideal.mul_mem_mul (hn y hy) (hm y hy)
  obtain ⟨y, hy, hyu⟩ := he
  let t := s.erase y
  let J : Ideal (A ⧸ I) := Ideal.span (π '' (t : Set A))
  have ht : ∑ z ∈ t, π (c z * z) ∈ J := by
    apply Submodule.sum_mem
    intro z hz
    rw [map_mul]
    exact J.mul_mem_left _ (Ideal.subset_span ⟨z, hz, rfl⟩)
  have hzero : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have heq : (∑ z ∈ t, π (c z * z)) + π (c y) * π y = 0 := by
    rw [← map_sum, ← map_mul, ← map_add, Finset.sum_erase_add _ _ hy, hc, hzero]
  have hyJ : π y ∈ J := by
    apply (J.unit_mul_mem_iff_mem ((notMem_maximalIdeal.mp hyu).map π)).mp
    have hneg : π (c y) * π y = -(∑ z ∈ t, π (c z * z)) := eq_neg_of_add_eq_zero_right heq
    rw [hneg]
    exact J.neg_mem ht
  have hmap : m.map π ≤ J := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzy : z = y
    · simpa [hzy] using hyJ
    · exact Ideal.subset_span ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩, rfl⟩
  have hmax : m.map π = maximalIdeal (A ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hJ : J = maximalIdeal (A ⧸ I) := by
    apply le_antisymm
    · rw [← hmax]
      change Ideal.span (π '' (t : Set A)) ≤ m.map π
      rw [Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact Ideal.mem_map_of_mem π (hm z (Finset.mem_of_mem_erase hz))
    · exact hmax ▸ hmap
  have hcard : (maximalIdeal (A ⧸ I)).spanFinrank ≤ t.card := by
    rw [← hJ]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite ((t.finite_toSet).image π)).trans ?_
    exact (Set.ncard_image_le t.finite_toSet).trans_eq (Set.ncard_coe_finset t)
  have hdim := Ideal.height_le_ringKrullDim_quotient_add_one (p := m) hx
  rw [maximalIdeal_height_eq_ringKrullDim] at hdim
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A), ← hs] at hdim
  have htc : t.card + 1 = s.card := Finset.card_erase_add_one hy
  rw [← htc, Nat.cast_add, Nat.cast_one, ENat.WithBot.add_le_add_one_right_iff] at hdim
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  exact le_trans (by exact_mod_cast hcard) hdim

lemma regular_quot {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [IsRegularRing R] (D : Derivation K R R) (f a b : R)
    (h : a * f + b * D f = 1) : IsRegularRing (R ⧸ Ideal.span {f}) := by
  classical
  let I : Ideal R := Ideal.span {f}
  rw [isRegularRing_iff]
  intro q hq
  let p := q.comap (Ideal.Quotient.mk I)
  letI : p.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) q
  have hf : f ∈ p := by
    change Ideal.Quotient.mk I f ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))]
    exact q.zero_mem
  let A := Localization.AtPrime p
  let x := algebraMap R A f
  have hx : x ∈ maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hf
  have hx2 : x ∉ (maximalIdeal A)^2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    intro H
    obtain ⟨s, hs, hsf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl A (p^2) f).mp H
    have hd : ∀ z ∈ p^2, D z ∈ p := by
      intro z hz
      rw [pow_two] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro i hi j hj
        rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        exact p.add_mem (p.mul_mem_right _ hi) (p.mul_mem_right _ hj)
      · intro u v hu hv
        rw [map_add]
        exact p.add_mem hu hv
    have H' := hd _ hsf
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at H'
    have H'' := p.sub_mem H' (p.mul_mem_right (D s) hf)
    rw [add_sub_cancel_right] at H''
    have hDf : D f ∈ p := (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).mp H'' |>.resolve_left hs
    exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one p).mpr
      (h ▸ p.add_mem (p.mul_mem_left a hf) (p.mul_mem_left b hDf)))
  have hreg := regular_local_quot x hx hx2
  have hmap : I.map (algebraMap R A) = Ideal.span {x} := by
    simp [I, x, Ideal.map_span]
  letI : IsRegularLocalRing (A ⧸ I.map (algebraMap R A)) := hmap ▸ hreg
  have he : Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective (I := I)) q
  letI : IsLocalization q.primeCompl (A ⧸ I.map (algebraMap R A)) := he ▸
    (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl) _)
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl
    (A ⧸ I.map (algebraMap R A)) (Localization.AtPrime q)).toRingEquiv

end OMA.P_mo_125469

theorem OMA.solution : type_of% @OMA.S_mo_125469.main := by
  intro K R _ _ _ _
  constructor
  · exact OMA.P_mo_125469.regular_quot
  · intro S _ D D₀ h f a b hc
    refine ⟨OMA.P_mo_125469.regular_quot D₀ f a b hc, ?_⟩
    apply OMA.P_mo_125469.regular_quot D (f : R) (a : R) (b : R)
    have he := congrArg (fun z : S => (z : R)) hc
    simpa only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, h] using he
