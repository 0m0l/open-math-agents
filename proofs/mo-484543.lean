import OMAStatements.S_mo_484543
import Mathlib

namespace OMA_mo_484543

open scoped NumberField nonZeroDivisors

private lemma classGroup_mulEquiv_mk0 {R R' : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing R'] [IsDedekindDomain R']
    (g : R ≃+* R') (I : (Ideal R)⁰) :
    ClassGroup.mulEquiv g (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨I.1.map g.toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp I.2 <| by
            have h1 := congr_arg (Ideal.map g.symm.toRingHom) h
            rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id,
              Ideal.zero_eq_bot, Ideal.map_bot] at h1
            exact h1⟩ := by
  have hI_map : FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing R') g
      (I.1 : FractionalIdeal R⁰ (FractionRing R)) =
      (I.1.map g.toRingHom : FractionalIdeal R'⁰ (FractionRing R')) := by
    have : RingHomInvPair (g : R →+* R') g.symm := RingHomInvPair.of_ringEquiv g
    have : RingHomInvPair (g.symm : R' →+* R) g := RingHomInvPair.of_ringEquiv g.symm
    ext y
    change y ∈ Submodule.map
        (IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing R') g).toLinearMap
        ((I.1 : FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) ↔
      y ∈ (I.1.map g.toRingHom : FractionalIdeal R'⁰ (FractionRing R'))
    simp only [Submodule.mem_map, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨g a, Ideal.mem_map_of_mem _ ha, ?_⟩
      simp [IsFractionRing.semilinearEquivOfRingEquiv]
    · rintro ⟨b, hb, rfl⟩
      have ha : g.symm b ∈ I.1 := by
        have h1 := Ideal.mem_map_of_mem g.symm.toRingHom hb
        rwa [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] at h1
      refine ⟨algebraMap R (FractionRing R) (g.symm b), ⟨g.symm b, ha, rfl⟩, ?_⟩
      simp [IsFractionRing.semilinearEquivOfRingEquiv]
  apply (ClassGroup.equiv (FractionRing R')).injective
  simp only [ClassGroup.mulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    ClassGroup.equiv_mk0]
  have heq : Units.mapEquiv
      (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing R') g).toMulEquiv
      (FractionalIdeal.mk0 (FractionRing R) I) =
      FractionalIdeal.mk0 (FractionRing R') ⟨I.1.map g.toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp I.2 <| by
            have h1 := congr_arg (Ideal.map g.symm.toRingHom) h
            rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id,
              Ideal.zero_eq_bot, Ideal.map_bot] at h1
            exact h1⟩ := by
    apply Units.ext
    simpa [Units.coe_mapEquiv, FractionalIdeal.coe_mk0] using hI_map
  exact (QuotientGroup.congr_mk' _ _ _ _ _).trans (congr_arg _ heq)

private lemma classGroup_mulEquiv_trans {R₁ R₂ R₃ : Type*}
    [CommRing R₁] [IsDedekindDomain R₁]
    [CommRing R₂] [IsDedekindDomain R₂]
    [CommRing R₃] [IsDedekindDomain R₃]
    (f : R₁ ≃+* R₂) (g : R₂ ≃+* R₃) (c : ClassGroup R₁) :
    ClassGroup.mulEquiv (f.trans g) c = ClassGroup.mulEquiv g (ClassGroup.mulEquiv f c) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [classGroup_mulEquiv_mk0, classGroup_mulEquiv_mk0, classGroup_mulEquiv_mk0]
  congr 1
  apply Subtype.ext
  exact (Ideal.map_map f.toRingHom g.toRingHom).symm

private lemma absNorm_map_ringEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] (g : R ≃+* R) (I : Ideal R) :
    Ideal.absNorm (I.map g.toRingHom) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I (I.map g.toRingHom) g rfl).toEquiv).symm

private lemma norm_pos_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] {x : K} (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x := by
  classical
  have hprod : ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ((∏ w : NumberField.InfinitePlace K, w x ^ 2 : ℝ) : ℂ) := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [eq_ratCast] at h1
    rw [h1]
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun φ => φ x)
      fun _ => by simp [RingHom.equivRatAlgHom_apply]]
    rw [← Finset.prod_fiberwise Finset.univ NumberField.InfinitePlace.mk (fun φ => φ x)]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hcw : w.IsComplex := NumberField.IsTotallyComplex.isComplex w
    have hne : w.embedding ≠ NumberField.ComplexEmbedding.conjugate w.embedding := by
      intro heq
      have hreal : NumberField.ComplexEmbedding.IsReal w.embedding :=
        NumberField.ComplexEmbedding.isReal_iff.mpr heq.symm
      exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hcw
        (NumberField.InfinitePlace.isReal_iff.mpr hreal)
    have hfib : Finset.filter (fun φ : K →+* ℂ => NumberField.InfinitePlace.mk φ = w)
        Finset.univ = {w.embedding, NumberField.ComplexEmbedding.conjugate w.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      conv_lhs => rw [← NumberField.InfinitePlace.mk_embedding w]
      rw [eq_comm, NumberField.InfinitePlace.mk_eq_iff, eq_comm,
        eq_comm (a := NumberField.ComplexEmbedding.conjugate w.embedding)]
    rw [hfib, Finset.prod_pair hne, NumberField.ComplexEmbedding.conjugate_coe_eq]
    rw [Complex.mul_conj', Complex.ofReal_pow, NumberField.InfinitePlace.norm_embedding_eq]
  have hpos_real : (0 : ℝ) < ∏ w : NumberField.InfinitePlace K, w x ^ 2 :=
    Finset.prod_pos fun w _ => pow_pos (NumberField.InfinitePlace.pos_iff.mpr hx) 2
  have hrat_eq : ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ w : NumberField.InfinitePlace K, w x ^ 2 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_ratCast] using hprod
  exact Rat.cast_pos (K := ℝ).mp (hrat_eq ▸ hpos_real)

private lemma hilbert90_cyclic {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : K ≃ₐ[ℚ] K) (hgen : ∀ τ : K ≃ₐ[ℚ] K, ∃ k : ℕ, σ ^ k = τ)
    {α : K} (hnorm : Algebra.norm ℚ α = 1) :
    ∃ β : K, β ≠ 0 ∧ α * σ β = β := by
  classical
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm
    exact zero_ne_one hnorm
  set n := orderOf σ
  have hn_pos : 0 < n := orderOf_pos σ
  let hequiv : Fin n ≃ (K ≃ₐ[ℚ] K) :=
    Equiv.ofBijective (fun j : Fin n => σ ^ (j : ℕ)) ⟨
      fun i j hij => by
        ext
        have hmod := (isOfFinOrder_of_finite σ).pow_inj_mod.mp hij
        rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod,
      fun τ => by
        obtain ⟨k, rfl⟩ := hgen τ
        exact ⟨⟨k % n, Nat.mod_lt k hn_pos⟩, pow_mod_orderOf σ k⟩⟩
  have hprod_fin : ∏ j : Fin n, (σ ^ (j : ℕ)) α = 1 := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ α
    rw [hnorm, map_one] at h1
    rw [h1]
    exact Fintype.prod_equiv hequiv (fun j => (σ ^ (j : ℕ)) α) (fun τ => τ α)
      (fun _ => rfl)
  let c : ℕ → K := fun j => ∏ i ∈ Finset.range j, (σ ^ i) α
  have hc0 : c 0 = 1 := by simp [c]
  have hcn : c n = 1 := by
    simp only [c, ← Fin.prod_univ_eq_prod_range]
    exact hprod_fin
  have hc_succ : ∀ j : ℕ, α * σ (c j) = c (j + 1) := by
    intro j
    simp only [c, map_prod, Finset.prod_range_succ']
    rw [mul_comm, pow_zero, AlgEquiv.one_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ', AlgEquiv.mul_apply]
  have hlin : LinearIndependent K
      (fun j : Fin n => ((σ ^ (j : ℕ)).toRingHom.toMonoidHom : K → K)) :=
    (linearIndependent_monoidHom K K).comp
      (fun j : Fin n => (σ ^ (j : ℕ)).toRingHom.toMonoidHom)
      (fun i j hij => by
        apply hequiv.injective
        change σ ^ (i : ℕ) = σ ^ (j : ℕ)
        ext x
        exact DFunLike.congr_fun hij x)
  have hfun_ne : (∑ j : Fin n, c j.1 • ((σ ^ (j : ℕ)).toRingHom.toMonoidHom : K → K)) ≠ 0 := by
    intro hzero
    have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun j : Fin n => c j.1) hzero ⟨0, hn_pos⟩
    simp [hc0] at hcoeff
  have hex : ∃ y : K, (∑ j : Fin n, c j.1 * (σ ^ (j : ℕ)) y) ≠ 0 := by
    by_contra h
    push Not at h
    apply hfun_ne
    ext y
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h y
  obtain ⟨y, hy⟩ := hex
  refine ⟨∑ j : Fin n, c j.1 * (σ ^ (j : ℕ)) y, hy, ?_⟩
  rw [map_sum, Finset.mul_sum]
  have hterm : ∀ j : Fin n, α * σ (c j.1 * (σ ^ (j : ℕ)) y) = c (j.1 + 1) * (σ ^ (j.1 + 1)) y := by
    intro j
    rw [map_mul, ← mul_assoc, hc_succ j.1, pow_succ', AlgEquiv.mul_apply]
  simp_rw [hterm]
  have hsplit : ∀ m : ℕ, (hm : 0 < m) →
      (∑ j : Fin m, c (j.1 + 1) * (σ ^ (j.1 + 1)) y) =
      (∑ j : Fin m, c j.1 * (σ ^ j.1) y) - c 0 * (σ ^ 0) y + c m * (σ ^ m) y := by
    intro m hm
    cases m with
    | zero => omega
    | succ k =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ]
      ring
  rw [hsplit n hn_pos, hc0, hcn, pow_zero, pow_orderOf_eq_one, AlgEquiv.one_apply,
    one_mul, sub_add_cancel]

private lemma isPrincipal_of_gal_invariant {p : ℕ} [hp : Fact p.Prime]
    (A : Ideal (𝓞 (CyclotomicField p ℚ))) (hA0 : A ≠ ⊥)
    (hinv : ∀ τ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
      A.map (galRestrict ℤ ℚ (CyclotomicField p ℚ) (𝓞 (CyclotomicField p ℚ)) τ).toRingHom = A) :
    A.IsPrincipal := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  suffices ∀ n : ℕ, ∀ A : Ideal (𝓞 K), Ideal.absNorm A = n → A ≠ ⊥ →
      (∀ τ : K ≃ₐ[ℚ] K, A.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom = A) → A.IsPrincipal by
    exact this (Ideal.absNorm A) A rfl hA0 hinv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hA0 hinv
    by_cases htop : A = ⊤
    · rw [htop]
      exact ⟨1, by simp⟩
    obtain ⟨P, hPmax, hAP⟩ := Ideal.exists_le_maximal A htop
    have : P.IsMaximal := hPmax
    have : P.IsPrime := hPmax.isPrime
    have hP0 : P ≠ ⊥ := fun h => hA0 (le_bot_iff.mp (h ▸ hAP))
    let qI : Ideal ℤ := P.comap (algebraMap ℤ (𝓞 K))
    have : qI.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))
    have : P.LiesOver qI := ⟨rfl⟩
    have hqI0 : qI ≠ ⊥ := by
      intro hbot
      have habs : (Ideal.absNorm P : ℤ) ∈ qI := by
        rw [Ideal.mem_comap, algebraMap_int_eq, map_natCast]
        exact Ideal.absNorm_mem P
      rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero] at habs
      exact hP0 (Ideal.absNorm_eq_zero_iff.mp habs)
    let q : ℕ := Ideal.absNorm qI
    have hq_prime : q.Prime := (Int.prime_absNorm qI).mpr (Ideal.prime_of_isPrime hqI0 inferInstance)
    have : Fact q.Prime := ⟨hq_prime⟩
    have hqI_eq : qI = Ideal.span {(q : ℤ)} := (Int.ideal_span_absNorm_eq_self qI).symm
    have : P.LiesOver (Ideal.span {(q : ℤ)}) := by rwa [← hqI_eq]
    have hpeel : ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧ D ≠ ⊤ ∧ D.IsPrincipal ∧ D ∣ A ∧
        ∀ τ : K ≃ₐ[ℚ] K, D.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom = D := by
      by_cases hqp : q = p
      · have hP_lies_p : P.LiesOver (Ideal.span {(p : ℤ)}) :=
          ⟨calc Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by rw [hqp]
            _ = qI := hqI_eq.symm
            _ = Ideal.under ℤ P := rfl⟩
        let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
        have hP_eq : P = Ideal.span {hζ.toInteger - 1} :=
          IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K hζ P
        refine ⟨P, hP0, hPmax.ne_top, ⟨hζ.toInteger - 1, hP_eq⟩, Ideal.dvd_iff_le.mpr hAP, ?_⟩
        intro τ
        set g := galRestrict ℤ ℚ K (𝓞 K) τ
        have : (P.map g.toRingHom).IsPrime :=
          Ideal.map_isPrime_of_equiv g.toRingEquiv
        have : (P.map g.toRingHom).LiesOver (Ideal.span {(p : ℤ)}) := by
          rw [Ideal.liesOver_iff]
          ext z
          simp only [Ideal.mem_comap]
          have hmem : algebraMap ℤ (𝓞 K) z ∈ P.map g.toRingHom ↔ algebraMap ℤ (𝓞 K) z ∈ P := by
            have hfix : g (algebraMap ℤ (𝓞 K) z) = algebraMap ℤ (𝓞 K) z := g.commutes z
            constructor
            · intro h
              have h1 := Ideal.mem_map_of_mem g.symm.toRingHom h
              rw [Ideal.map_map] at h1
              have h2 : g.symm.toRingHom.comp g.toRingHom = RingHom.id (𝓞 K) := by
                ext x; simp
              rw [h2, Ideal.map_id] at h1
              have h3 : g.symm (algebraMap ℤ (𝓞 K) z) = algebraMap ℤ (𝓞 K) z := g.symm.commutes z
              simpa [h3] using h1
            · intro h
              rw [← hfix]
              exact Ideal.mem_map_of_mem g.toRingHom h
          rw [hmem]
          exact SetLike.ext_iff.mp (Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P)) z
        rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K hζ (P.map g.toRingHom),
          ← hP_eq]
      · have hnotdvd : ¬ q ∣ p := by
          intro hdvd
          exact hqp ((hp.out.eq_one_or_self_of_dvd q hdvd).resolve_left hq_prime.ne_one)
        let D : Ideal (𝓞 K) := Ideal.span {(q : 𝓞 K)}
        have hD_map : D = (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by
          rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, map_natCast]
        have hD_ne_bot : D ≠ ⊥ := by
          intro h
          have : (q : 𝓞 K) = 0 := Ideal.span_singleton_eq_bot.mp h
          exact hq_prime.ne_zero (Nat.cast_eq_zero.mp this)
        have hD_le_P : D ≤ P := by
          rw [Ideal.span_singleton_le_iff_mem]
          have hq_mem : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
          rw [← hqI_eq] at hq_mem
          simpa [qI, algebraMap_int_eq] using hq_mem
        have hD_ne_top : D ≠ ⊤ := fun h => hPmax.ne_top (top_unique (h ▸ hD_le_P))
        have : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
        have hq_ne_zero : (Ideal.span {(q : ℤ)} : Ideal ℤ) ≠ 0 := by
          rw [← hqI_eq]
          exact hqI0
        have hprod_eq : D = ∏ Q ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K), Q := by
          rw [hD_map, Ideal.map_algebraMap_eq_finsetProd_pow hq_ne_zero]
          refine Finset.prod_congr rfl fun Q hQ => ?_
          rw [Set.mem_toFinset] at hQ
          have : Q.IsPrime := hQ.1
          have : Q.LiesOver (Ideal.span {(q : ℤ)}) := hQ.2
          rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q K Q hnotdvd, pow_one]
        have hD_dvd_A : D ∣ A := by
          rw [hprod_eq]
          refine Finset.prod_dvd_of_coprime ?_ ?_
          · intro Q₁ hQ₁ Q₂ hQ₂ hne
            simp only [Finset.mem_coe, Set.mem_toFinset] at hQ₁ hQ₂
            have : Q₁.IsPrime := hQ₁.1
            have : Q₁.LiesOver (Ideal.span {(q : ℤ)}) := hQ₁.2
            have : Q₂.IsPrime := hQ₂.1
            have : Q₂.LiesOver (Ideal.span {(q : ℤ)}) := hQ₂.2
            have : Q₁.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₁ (Ideal.span {(q : ℤ)})
            have : Q₂.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₂ (Ideal.span {(q : ℤ)})
            exact Ideal.isCoprime_of_isMaximal hne
          · intro Q hQ
            rw [Set.mem_toFinset] at hQ
            have hP_mem : P ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K) := ⟨inferInstance, inferInstance⟩
            obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ K (𝓞 K) hQ hP_mem
            rw [Ideal.dvd_iff_le]
            have h1 : A.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom ≤ Q := by
              rw [Ideal.map_le_iff_le_comap]
              change A ≤ Ideal.comap (galRestrict ℤ ℚ K (𝓞 K) τ) Q
              rw [hτ]
              exact hAP
            rwa [hinv τ] at h1
        refine ⟨D, hD_ne_bot, hD_ne_top, ⟨(q : 𝓞 K), rfl⟩, hD_dvd_A, ?_⟩
        intro τ
        dsimp only [D]
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
    obtain ⟨D, hD0, hDtop, hDprin, ⟨B, hAB⟩, hDinv⟩ := hpeel
    have hB0 : B ≠ ⊥ := by
      intro h
      rw [h, Ideal.mul_bot] at hAB
      exact hA0 hAB
    have hBinv : ∀ τ : K ≃ₐ[ℚ] K, B.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom = B := by
      intro τ
      have h1 : D * B.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom = D * B := by
        calc D * B.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom
            = D.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom *
                B.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom := by rw [hDinv τ]
          _ = (D * B).map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom := (Ideal.map_mul _ _ _).symm
          _ = A.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom := by rw [← hAB]
          _ = A := hinv τ
          _ = D * B := hAB
      exact mul_left_cancel₀ hD0 h1
    have hB_lt : Ideal.absNorm B < n := by
      rw [← hn, hAB, map_mul]
      have hBpos : 0 < Ideal.absNorm B :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hB0)
      have hDgt : 1 < Ideal.absNorm D := by
        have hDpos : 0 < Ideal.absNorm D :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD0)
        have hDne1 : Ideal.absNorm D ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hDtop
        omega
      exact lt_mul_of_one_lt_left hBpos hDgt
    have hBprin : B.IsPrincipal := ih (Ideal.absNorm B) hB_lt B rfl hB0 hBinv
    rw [hAB]
    obtain ⟨d, hd⟩ := hDprin
    obtain ⟨b, hb⟩ := hBprin
    exact ⟨d * b, by rw [hd, hb, Ideal.span_singleton_mul_span_singleton]⟩

private lemma classGroup_eq_one_of_gal_fixed_odd {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (c : ClassGroup (𝓞 (CyclotomicField p ℚ)))
    (hfix : ∀ τ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ,
      ClassGroup.mulEquiv
        (galRestrict ℤ ℚ (CyclotomicField p ℚ) (𝓞 (CyclotomicField p ℚ)) τ).toRingEquiv c = c) :
    c = 1 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have h2p : 2 < p := lt_of_le_of_ne hp.out.two_le hodd.symm
  have : NumberField.IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K h2p
  have : IsCyclic (K ≃ₐ[ℚ] K) :=
    isCyclic_of_surjective (IsCyclotomicExtension.Rat.galEquivZMod p K).symm
      (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.surjective
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := K ≃ₐ[ℚ] K)
  have hgen : ∀ τ : K ≃ₐ[ℚ] K, ∃ k : ℕ, σ ^ k = τ := by
    intro τ
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hσ τ)
    let n := orderOf σ
    have hn : 0 < n := orderOf_pos σ
    refine ⟨(m % (n : ℤ)).toNat, ?_⟩
    rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega)),
      zpow_mod_orderOf]
  obtain ⟨I₀, rfl⟩ := ClassGroup.mk0_surjective c
  set ρ := galRestrict ℤ ℚ K (𝓞 K) σ
  have hρ_fix : ClassGroup.mulEquiv ρ.toRingEquiv (ClassGroup.mk0 I₀) = ClassGroup.mk0 I₀ :=
    hfix σ
  rw [classGroup_mulEquiv_mk0] at hρ_fix
  obtain ⟨x, y, hx0, hy0, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hρ_fix.symm
  have hI0_ne : I₀.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I₀.2
  have hnorm_eq : Ideal.absNorm (Ideal.span {x}) = Ideal.absNorm (Ideal.span {y}) := by
    have h1 := congr_arg Ideal.absNorm hxy
    simp only [map_mul, absNorm_map_ringEquiv] at h1
    exact mul_right_cancel₀ (mt Ideal.absNorm_eq_zero_iff.mp hI0_ne) h1
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at hnorm_eq
  let α : K := (x : K) / (y : K)
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hα0 : α ≠ 0 := div_ne_zero hxK hyK
  have hnorm_pos : 0 < Algebra.norm ℚ α := norm_pos_of_isTotallyComplex hα0
  have hnorm_abs : |Algebra.norm ℚ α| = 1 := by
    have hαy : α * (y : K) = (x : K) := div_mul_cancel₀ _ hyK
    have hnorm_mul : Algebra.norm ℚ α * Algebra.norm ℚ (y : K) = Algebra.norm ℚ (x : K) := by
      rw [← map_mul, hαy]
    have hcast : |Algebra.norm ℚ (x : K)| = |Algebra.norm ℚ (y : K)| := by
      rw [← Algebra.coe_norm_int x, ← Algebra.coe_norm_int y]
      rcases Int.natAbs_eq_natAbs_iff.mp hnorm_eq with h | h <;> simp [h]
    have hny_pos : 0 < Algebra.norm ℚ (y : K) := norm_pos_of_isTotallyComplex hyK
    have habs_mul : |Algebra.norm ℚ α| * |Algebra.norm ℚ (y : K)| = 1 * |Algebra.norm ℚ (y : K)| := by
      rw [← abs_mul, hnorm_mul, hcast, one_mul]
    exact mul_right_cancel₀ (abs_ne_zero.mpr hny_pos.ne') habs_mul
  have hnorm_one : Algebra.norm ℚ α = 1 := by
    rwa [abs_of_pos hnorm_pos] at hnorm_abs
  obtain ⟨β, hβ0, hβ_eq⟩ := hilbert90_cyclic σ hgen hnorm_one
  obtain ⟨a, ⟨b, hb⟩, hβ_mk⟩ := IsLocalization.exists_mk'_eq (𝓞 K)⁰ β
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hdvd : b ∣ algebraMap ℤ (𝓞 K) (Algebra.norm ℤ b) := by
    have h1 := RingOfIntegers.dvd_norm ℚ b
    have heq : algebraMap (𝓞 ℚ) (𝓞 K) (RingOfIntegers.norm ℚ b) =
        algebraMap ℤ (𝓞 K) (Algebra.norm ℤ b) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      change ((algebraMap (𝓞 ℚ) (𝓞 K) (RingOfIntegers.norm ℚ b) : 𝓞 K) : K) =
        ((algebraMap ℤ (𝓞 K) (Algebra.norm ℤ b) : 𝓞 K) : K)
      rw [RingOfIntegers.coe_algebraMap_norm, ← Algebra.coe_norm_int]
      simp
    rwa [heq] at h1
  obtain ⟨b', hb'⟩ := hdvd
  let d : ℤ := Algebra.norm ℤ b
  have hd0 : d ≠ 0 := by
    intro h0
    dsimp only [d] at h0
    have h1 : Algebra.norm ℚ (b : K) = 0 := by rw [← Algebra.coe_norm_int, h0]; simp
    exact (norm_pos_of_isTotallyComplex (show (b : K) ≠ 0 by exact_mod_cast hb0)).ne' h1
  let u : 𝓞 K := a * b'
  have hu_eq : (u : K) = (d : K) * β := by
    have hbK : (b : K) ≠ 0 := by exact_mod_cast hb0
    have hβ_div : β = (a : K) / (b : K) := by
      rw [← hβ_mk, IsFractionRing.mk'_eq_div]
    have hbb' : (b : K) * (b' : K) = (d : K) := by
      have := congr_arg (algebraMap (𝓞 K) K) hb'.symm
      simpa [d] using this
    rw [hβ_div, mul_div_assoc', eq_div_iff hbK, show (u : K) = (a : K) * (b' : K) by simp [u]]
    linear_combination (a : K) * hbb'
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : (u : K) = 0 := by simp [h0]
    rw [hu_eq, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hd0 (Int.cast_eq_zero.mp h1)
    · exact hβ0 h1
  have hxyu : x * ρ u = y * u := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hρu : (algebraMap (𝓞 K) K) (ρ u) = σ (u : K) :=
      algebraMap_galRestrict_apply (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K) σ u
    simp only [map_mul, hρu]
    change (x : K) * σ (u : K) = (y : K) * (u : K)
    rw [hu_eq, map_mul, map_intCast]
    have hstep : (x : K) * σ β = (y : K) * β := by
      have := congr_arg (fun z : K => (y : K) * z) hβ_eq
      dsimp only [α] at this
      field_simp [hyK] at this
      exact this
    linear_combination (d : K) * hstep
  let A : Ideal (𝓞 K) := Ideal.span {u} * I₀.1
  have hA0 : A ≠ ⊥ := by
    rw [ne_eq, Ideal.mul_eq_bot]
    push Not
    exact ⟨mt Ideal.span_singleton_eq_bot.mp hu0, hI0_ne⟩
  have hA_ρ : A.map ρ.toRingHom = A := by
    have hmul : Ideal.span {y} * A.map ρ.toRingHom = Ideal.span {y} * A := by
      calc Ideal.span {y} * A.map ρ.toRingHom
          = Ideal.span {y} * (Ideal.span {ρ u} * I₀.1.map ρ.toRingHom) := by
            simp only [A, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
            rfl
        _ = Ideal.span {ρ u} * (Ideal.span {y} * I₀.1.map ρ.toRingHom) := by ring
        _ = Ideal.span {ρ u} * (Ideal.span {x} * I₀.1) := by rw [← hxy]
        _ = Ideal.span {x * ρ u} * I₀.1 := by
            rw [← mul_assoc, mul_comm (Ideal.span {ρ u}), Ideal.span_singleton_mul_span_singleton]
        _ = Ideal.span {y * u} * I₀.1 := by rw [hxyu]
        _ = Ideal.span {y} * A := by
            rw [← Ideal.span_singleton_mul_span_singleton, mul_assoc]
    exact mul_left_cancel₀ (mt Ideal.span_singleton_eq_bot.mp hy0) hmul
  have hA_inv : ∀ τ : K ≃ₐ[ℚ] K, A.map (galRestrict ℤ ℚ K (𝓞 K) τ).toRingHom = A := by
    intro τ
    obtain ⟨k, rfl⟩ := hgen τ
    induction k with
    | zero =>
      rw [pow_zero, map_one]
      exact Ideal.map_id A
    | succ k ih =>
      rw [pow_succ', map_mul]
      have hcomp : (galRestrict ℤ ℚ K (𝓞 K) σ * galRestrict ℤ ℚ K (𝓞 K) (σ ^ k)).toRingHom =
          (galRestrict ℤ ℚ K (𝓞 K) σ).toRingHom.comp
            (galRestrict ℤ ℚ K (𝓞 K) (σ ^ k)).toRingHom := rfl
      rw [hcomp, ← Ideal.map_map, ih]
      exact hA_ρ
  have hAprin : A.IsPrincipal := isPrincipal_of_gal_invariant A hA0 hA_inv
  have hmkA : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_iff_ne_zero.mpr hA0⟩ = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr hAprin
  have hmkA_eq : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_iff_ne_zero.mpr hA0⟩ =
      ClassGroup.mk0 I₀ := by
    have hsplit : (⟨A, mem_nonZeroDivisors_iff_ne_zero.mpr hA0⟩ : (Ideal (𝓞 K))⁰) =
        ⟨Ideal.span {u}, mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.span_singleton_eq_bot.mp hu0)⟩ *
          I₀ := by
      apply Subtype.ext; rfl
    rw [hsplit, map_mul, (ClassGroup.mk0_eq_one_iff _).mpr ⟨u, rfl⟩, one_mul]
  exact hmkA_eq.symm.trans hmkA

private lemma isPrincipalIdealRing_cyclotomic_two :
    IsPrincipalIdealRing (𝓞 (CyclotomicField 2 ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set K := CyclotomicField 2 ℚ
  have : IsCyclotomicExtension {2} ℚ K := CyclotomicField.isCyclotomicExtension 2 ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {2} ℚ K
  have hfin : Module.finrank ℚ K = 1 := by
    rw [IsCyclotomicExtension.Rat.finrank 2 K, Nat.totient_two]
  have hsurj_Q : Function.Surjective (algebraMap ℚ K) := by
    have htop : LinearMap.range (Algebra.linearMap ℚ K) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap ℚ K)),
          Module.finrank_self, hfin])
    intro x
    have hx : x ∈ LinearMap.range (Algebra.linearMap ℚ K) := htop ▸ Submodule.mem_top
    exact hx
  have hsurj_Z : Function.Surjective (algebraMap ℤ (𝓞 K)) := by
    intro x
    obtain ⟨q, hq⟩ := hsurj_Q (x : K)
    have hint : IsIntegral ℤ q :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp (hq.symm ▸ x.2)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨z, ?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, IsScalarTower.algebraMap_apply ℤ ℚ K, hz, hq]
  exact IsPrincipalIdealRing.of_surjective (algebraMap ℤ (𝓞 K)) hsurj_Z

end OMA_mo_484543

open scoped NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484543.main) := by
  rintro ⟨p, hp, c, hc_ne, hfix⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have : IsIntegralClosure (CyclotomicRing p ℤ ℚ) ℤ K :=
    IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure_of_prime
  have : IsDedekindDomain (CyclotomicRing p ℤ ℚ) :=
    IsIntegralClosure.isDedekindDomain ℤ ℚ K (CyclotomicRing p ℤ ℚ)
  let e : CyclotomicRing p ℤ ℚ ≃ₐ[ℤ] 𝓞 K :=
    IsIntegralClosure.equiv ℤ (CyclotomicRing p ℤ ℚ) K (𝓞 K)
  let c' : ClassGroup (𝓞 K) := ClassGroup.mulEquiv e.toRingEquiv c
  have hc'_ne : c' ≠ 1 := by
    intro h1
    apply hc_ne
    exact (ClassGroup.mulEquiv e.toRingEquiv).injective (by simpa [c'] using h1)
  by_cases hp2 : p = 2
  · subst hp2
    have : IsPrincipalIdealRing (𝓞 (CyclotomicField 2 ℚ)) :=
      OMA_mo_484543.isPrincipalIdealRing_cyclotomic_two
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective c'
    exact hc'_ne (hI ▸ (ClassGroup.mk0_eq_one_iff _).mpr (IsPrincipalIdealRing.principal I.1))
  · have hc'_fix : ∀ τ : K ≃ₐ[ℚ] K,
        ClassGroup.mulEquiv (galRestrict ℤ ℚ K (𝓞 K) τ).toRingEquiv c' = c' := by
      intro τ
      let ρ := galRestrict ℤ ℚ K (𝓞 K) τ
      let σ : CyclotomicRing p ℤ ℚ ≃ₐ[ℤ] CyclotomicRing p ℤ ℚ := e.trans (ρ.trans e.symm)
      have hcomm : e.toRingEquiv.trans ρ.toRingEquiv = σ.toRingEquiv.trans e.toRingEquiv := by
        ext x
        simp [σ]
      calc ClassGroup.mulEquiv ρ.toRingEquiv c'
          = ClassGroup.mulEquiv (e.toRingEquiv.trans ρ.toRingEquiv) c :=
            (OMA_mo_484543.classGroup_mulEquiv_trans e.toRingEquiv ρ.toRingEquiv c).symm
        _ = ClassGroup.mulEquiv (σ.toRingEquiv.trans e.toRingEquiv) c := by rw [hcomm]
        _ = ClassGroup.mulEquiv e.toRingEquiv (ClassGroup.mulEquiv σ.toRingEquiv c) :=
            OMA_mo_484543.classGroup_mulEquiv_trans σ.toRingEquiv e.toRingEquiv c
        _ = ClassGroup.mulEquiv e.toRingEquiv c := by rw [hfix σ]
        _ = c' := rfl
    exact hc'_ne (OMA_mo_484543.classGroup_eq_one_of_gal_fixed_odd hp2 c' hc'_fix)
