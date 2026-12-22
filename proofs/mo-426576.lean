import OMAStatements.S_mo_426576

open OMA.S_mo_426576

namespace OMA.P_mo_426576

variable (k : Type*) [Field k]

lemma rationalCurveField : IsCurveField k (RatFunc k) := by
  constructor
  · refine ⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩
    rw [RatFunc.adjoin_X, IntermediateField.finrank_top]
    exact Nat.zero_lt_one
  · intro x hx
    by_contra hn
    apply RatFunc.transcendental_of_ne_C x _ hx
    rintro ⟨c, hc⟩
    exact hn ⟨c, by simpa only [RatFunc.algebraMap_eq_C] using hc.symm⟩

lemma translateTranscendental (c : k) :
    Transcendental k (RatFunc.X + algebraMap k (RatFunc k) c) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨b, hb⟩
  have hx : (RatFunc.X : RatFunc k) = algebraMap k (RatFunc k) (b - c) := by
    rw [map_sub, RatFunc.algebraMap_eq_C, ← hb]
    exact (add_sub_cancel_right _ _).symm
  apply RatFunc.transcendental_X (K := k)
  rw [hx]
  exact isAlgebraic_algebraMap (b - c)

lemma adjoinTranslate (c : k) :
    IntermediateField.adjoin k {(RatFunc.X : RatFunc k) + algebraMap k (RatFunc k) c} = ⊤ := by
  apply eq_top_iff.mpr
  nth_rw 1 [← RatFunc.adjoin_X (K := k)]
  apply IntermediateField.adjoin_simple_le_iff.mpr
  let E := IntermediateField.adjoin k {(RatFunc.X : RatFunc k) + algebraMap k (RatFunc k) c}
  have hX : (RatFunc.X : RatFunc k) + algebraMap k (RatFunc k) c ∈ E :=
    IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hc : algebraMap k (RatFunc k) c ∈ E := E.algebraMap_mem c
  simpa only [add_sub_cancel_right] using E.sub_mem hX hc

noncomputable def translate (c : k) : RatFunc k ≃ₐ[k] RatFunc k :=
  (RatFunc.algEquivOfTranscendental _ (translateTranscendental k c)).trans
    ((IntermediateField.equivOfEq (adjoinTranslate k c)).trans IntermediateField.topEquiv)

lemma degreeTranslate (c : k) : degree (translate k c).toAlgHom = 1 := by
  unfold degree
  rw [AlgEquiv.fieldRange_eq_top, IntermediateField.finrank_top]

lemma chartOfGenerator (t : RatFunc k) (ht : Transcendental k t)
    (hgen : IntermediateField.adjoin k {t} = ⊤) : IsChart (Algebra.adjoin k {t}) := by
  let e := Polynomial.algEquivOfTranscendental k t ht
  refine ⟨Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType k (Polynomial k)) e,
    IsIntegrallyClosed.of_equiv e.toRingEquiv, ?_⟩
  apply eq_top_iff.mpr
  rw [← hgen]
  exact IntermediateField.adjoin.mono k _ _ (Algebra.subset_adjoin)

lemma powerProduct {K : Type*} [Field K] [Algebra k K] {t : K} (ht : t ≠ 0) (n m : ℕ) :
    t ^ n * (t⁻¹) ^ m ∈
      (Algebra.adjoin k {t}).toSubmodule ⊔ (Algebra.adjoin k {t⁻¹}).toSubmodule := by
  have hpower : t ^ n * (t⁻¹) ^ m = t ^ ((n : ℤ) - (m : ℤ)) := by
    simp only [zpow_sub₀ ht, zpow_natCast, inv_pow, div_eq_mul_inv]
  rw [hpower]
  generalize (n : ℤ) - (m : ℤ) = i
  cases i with
  | ofNat d =>
      rw [show Int.ofNat d = (d : ℤ) from rfl, zpow_natCast]
      exact Submodule.mem_sup_left
        (pow_mem (Algebra.self_mem_adjoin_singleton k t) d)
  | negSucc d =>
      rw [zpow_negSucc, ← inv_pow]
      exact Submodule.mem_sup_right
        (pow_mem (Algebra.self_mem_adjoin_singleton k t⁻¹) (d + 1))

lemma overlapLeSum {K : Type*} [Field K] [Algebra k K] {t : K} (ht : t ≠ 0) :
    overlap (Algebra.adjoin k {t}) (Algebra.adjoin k {t⁻¹}) ≤
      (Algebra.adjoin k {t}).toSubmodule ⊔ (Algebra.adjoin k {t⁻¹}).toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨a, b, rfl⟩
  have evaluation (r y : K) (hy : y ∈ Algebra.adjoin k {r}) :
      ∃ p : Polynomial k, Polynomial.aeval r p = y := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  obtain ⟨p, hp⟩ := evaluation t a a.property
  obtain ⟨q, hq⟩ := evaluation t⁻¹ b b.property
  rw [← hp, ← hq]
  clear hp hq
  let U := (Algebra.adjoin k {t}).toSubmodule ⊔ (Algebra.adjoin k {t⁻¹}).toSubmodule
  change Polynomial.aeval t p * Polynomial.aeval t⁻¹ q ∈ U
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
      rw [map_add, add_mul]
      exact U.add_mem h₁ h₂
  | monomial n a =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
          rw [map_add, mul_add]
          exact U.add_mem h₁ h₂
      | monomial m b =>
          simp only [Polynomial.aeval_monomial]
          convert U.smul_mem (a * b) (powerProduct k ht n m) using 1
          rw [Algebra.smul_def, map_mul]
          ac_rfl

lemma coverGenusZero {K : Type*} [Field K] [Algebra k K] {t : K} (ht : t ≠ 0) :
    coverGenus (Algebra.adjoin k {t}) (Algebra.adjoin k {t⁻¹}) = 0 := by
  unfold coverGenus
  have hle := overlapLeSum k ht
  rw [show ((Algebra.adjoin k {t}).toSubmodule ⊔
      (Algebra.adjoin k {t⁻¹}).toSubmodule).comap
        (overlap (Algebra.adjoin k {t}) (Algebra.adjoin k {t⁻¹})).subtype = ⊤ from
    eq_top_iff.mpr (fun x _ ↦ hle x.property)]
  exact Module.finrank_zero_of_subsingleton

lemma rationalGenus : genus k (RatFunc k) = 0 := by
  let t : RatFunc k := RatFunc.X
  have ht : Transcendental k t := RatFunc.transcendental_X
  have hi : Transcendental k t⁻¹ := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, hc⟩
    apply ht
    have he : t = algebraMap k (RatFunc k) c⁻¹ := by
      simpa [← RatFunc.algebraMap_eq_C] using congrArg Inv.inv hc
    rw [he]
    exact isAlgebraic_algebraMap c⁻¹
  have hgen : IntermediateField.adjoin k {t} = ⊤ := RatFunc.adjoin_X
  have hgenInv : IntermediateField.adjoin k {t⁻¹} = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hgen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using
      (IntermediateField.adjoin k {t⁻¹}).inv_mem
        (IntermediateField.subset_adjoin k _ (Set.mem_singleton t⁻¹))
  have hcover : IsCover (Algebra.adjoin k {t}) (Algebra.adjoin k {t⁻¹}) := by
    refine ⟨chartOfGenerator k t ht hgen, chartOfGenerator k t⁻¹ hi hgenInv, ?_⟩
    intro V hV
    exact (hV t).imp
      (fun hx ↦ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx))
      (fun hx ↦ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx))
  apply Nat.le_zero.mp
  unfold genus
  exact Nat.sInf_le ⟨_, _, hcover, coverGenusZero k RatFunc.X_ne_zero⟩

universe u

lemma noImprovement : ¬ (type_of% @OMA.S_mo_426576.main.{u}) := by
  intro h
  let k := AlgebraicClosure (ULift.{u} ℚ)
  let _ : PerfectField k := inferInstanceAs (PerfectField (AlgebraicClosure (ULift.{u} ℚ)))
  let K := RatFunc k
  have hK : IsCurveField k K := rationalCurveField k
  let f := (translate k 0).toAlgHom
  let g := (translate k 1).toAlgHom
  let j := (translate k 2).toAlgHom
  have hf : 0 < degree f := by simpa only [f, degreeTranslate] using Nat.zero_lt_one
  have hg : 0 < degree g := by simpa only [g, degreeTranslate] using Nat.zero_lt_one
  have hj : 0 < degree j := by simpa only [j, degreeTranslate] using Nat.zero_lt_one
  obtain ⟨B, hB, hfg, _, _⟩ :=
    h k K K K K hK hK hK hK f g j hf hg hj (by simp [f]) (by simp [f]) (by simp [g])
  have hgen : genus k K = 0 := rationalGenus k
  rw [show degree f = 1 from degreeTranslate k 0,
    show degree g = 1 from degreeTranslate k 1, hgen] at hfg
  simpa [pairBound] using hfg

end OMA.P_mo_426576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426576.main) :=
  OMA.P_mo_426576.noImprovement
