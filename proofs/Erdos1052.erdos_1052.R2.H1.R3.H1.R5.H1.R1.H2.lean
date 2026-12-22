import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1

open scoped NumberField
open IsDedekindDomain

namespace OMA.H2Proof

open Polynomial Finset NumberField

private lemma norm_nat_sub_primitiveRoot {j : ℕ} (hj : 3 ≤ j)
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {j} ℚ K]
    {μ : K} (hμ : IsPrimitiveRoot μ j) (x : ℕ) :
    Algebra.norm ℚ ((x : K) - μ) = ↑(eval (x : ℤ) (cyclotomic j ℤ)) := by
  have : NeZero j := ⟨by omega⟩
  have hirr := cyclotomic.irreducible_rat (NeZero.pos j)
  let E := AlgebraicClosure K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic j E)
    (degree_cyclotomic_pos j E (NeZero.pos j)).ne.symm
  apply (algebraMap ℚ E).injective
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {j} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {j} ℚ K
  rw [Algebra.norm_eq_prod_embeddings]
  have Hprod : (Finset.univ.prod fun σ : K →ₐ[ℚ] E => σ ((x : K) - μ)) =
      eval (x : E) (cyclotomic' j E) := by
    rw [cyclotomic', eval_prod, ← Finset.prod_attach (primitiveRoots j E), ← Finset.univ_eq_attach]
    refine Fintype.prod_equiv (hμ.embeddingsEquivPrimitiveRoots E hirr) _ _ fun σ => ?_
    simp [map_sub, map_natCast]
  have : NeZero (j : E) := NeZero.of_faithfulSMul ℚ E j
  rw [Hprod, cyclotomic', ← cyclotomic_eq_prod_X_sub_primitiveRoots (isRoot_cyclotomic_iff.1 hz),
    ← map_cyclotomic_int, ← Int.cast_natCast x, eval_intCast_map, eq_intCast, _root_.map_intCast]
  norm_cast

private lemma natCard_primesOver_int_le {j : ℕ} [NeZero j]
    {p : ℕ} (hp : p.Prime) :
    Nat.card ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 (CyclotomicField j ℚ))) ≤ j := by
  have : NeZero (j : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne j)⟩
  have : IsCyclotomicExtension {j} ℚ (CyclotomicField j ℚ) :=
    CyclotomicField.isCyclotomicExtension j ℚ
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpI_prime : pI.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hp0 : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  have hpI_max : pI.IsMaximal := hpI_prime.isMaximal hp0
  have : Module.Finite ℤ (𝓞 (CyclotomicField j ℚ)) := inferInstance
  have : Module.Flat ℤ (𝓞 (CyclotomicField j ℚ)) := Module.Flat.of_free
  letI : Fintype (pI.primesOver (𝓞 (CyclotomicField j ℚ))) :=
    (IsDedekindDomain.primesOver_finite pI (𝓞 (CyclotomicField j ℚ))).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank pI (𝓞 (CyclotomicField j ℚ))
  have hle : Nat.card (pI.primesOver (𝓞 (CyclotomicField j ℚ))) ≤
      Module.finrank ℤ (𝓞 (CyclotomicField j ℚ)) := by
    rw [Nat.card_eq_fintype_card, ← hsum, Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun P _ => ?_
    have hP1 : P.1.IsPrime := P.2.1
    exact Nat.mul_pos (Ideal.ramificationIdx_pos P.1 ℤ) (Ideal.inertiaDeg_pos P.1 ℤ)
  refine hle.trans ?_
  rw [NumberField.RingOfIntegers.rank,
    IsCyclotomicExtension.finrank (n := j) (CyclotomicField j ℚ)
      (cyclotomic.irreducible_rat (NeZero.pos j))]
  exact Nat.totient_le j

private lemma finite_heightOne_over_prime {j : ℕ} [NeZero j] (p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 (CyclotomicField j ℚ)) |
      (p : 𝓞 (CyclotomicField j ℚ)) ∈ v.asIdeal}.Finite := by
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpI_prime : pI.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hp0 : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  have : pI.IsMaximal := hpI_prime.isMaximal hp0
  refine ((IsDedekindDomain.primesOver_finite pI (𝓞 (CyclotomicField j ℚ))).preimage
    (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)).subset ?_
  intro v hv
  refine ⟨v.isPrime, ?_⟩
  rw [Ideal.liesOver_iff_dvd_map v.isPrime.ne_top, Ideal.map_span, Set.image_singleton,
    eq_intCast, Ideal.dvd_span_singleton]
  exact_mod_cast hv

private noncomputable def primesOverFinsetInt {j : ℕ} [NeZero j] (p : ℕ) (hp : p.Prime) :
    Finset (HeightOneSpectrum (𝓞 (CyclotomicField j ℚ))) :=
  (finite_heightOne_over_prime p hp).toFinset

private lemma mem_primesOverFinsetInt {j : ℕ} [NeZero j] {p : ℕ} (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 (CyclotomicField j ℚ)))
    (hpv : (p : 𝓞 (CyclotomicField j ℚ)) ∈ v.asIdeal) :
    v ∈ primesOverFinsetInt (j := j) p hp := by
  rw [primesOverFinsetInt, Set.Finite.mem_toFinset]
  exact hpv

private lemma card_primesOverFinsetInt_le {j : ℕ} [NeZero j] (p : ℕ) (hp : p.Prime) :
    (primesOverFinsetInt (j := j) p hp).card ≤ j := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpI_prime : pI.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hp0 : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  have : pI.IsMaximal := hpI_prime.isMaximal hp0
  letI : Fintype (pI.primesOver (𝓞 (CyclotomicField j ℚ))) :=
    (IsDedekindDomain.primesOver_finite pI (𝓞 (CyclotomicField j ℚ))).fintype
  have hle : (primesOverFinsetInt (j := j) p hp).card ≤
      (Finset.univ.image (Subtype.val : pI.primesOver (𝓞 (CyclotomicField j ℚ)) →
        Ideal (𝓞 (CyclotomicField j ℚ)))).card := by
    refine Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal ?_ ?_
    · intro v hv
      rw [primesOverFinsetInt, Finset.mem_coe, Set.Finite.mem_toFinset] at hv
      refine Finset.mem_image.mpr ⟨⟨v.asIdeal, v.isPrime, ?_⟩, Finset.mem_univ _, rfl⟩
      rw [Ideal.liesOver_iff_dvd_map v.isPrime.ne_top, Ideal.map_span, Set.image_singleton,
        eq_intCast, Ideal.dvd_span_singleton]
      exact_mod_cast hv
    · intro a _ b _ h
      exact HeightOneSpectrum.ext_iff.mpr h
  refine hle.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact natCard_primesOver_int_le hp

end OMA.H2Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R1.H2 := by
  classical
  intro j hj T
  have : NeZero j := ⟨by omega⟩
  have : NeZero (j : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne j)⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {j} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {j} ℚ K
  have hζK := IsCyclotomicExtension.zeta_spec j ℚ K
  let ζK := IsCyclotomicExtension.zeta j ℚ K
  have hζ0 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / j)) j :=
    Complex.isPrimitiveRoot_exp j (NeZero.ne j)
  let φ : K →ₐ[ℚ] ℂ := (hζK.powerBasis ℚ).lift (Complex.exp (2 * Real.pi * Complex.I / j)) (by
    rw [IsPrimitiveRoot.powerBasis_gen,
      ← hζK.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos j))]
    exact (Polynomial.aeval_def _ _).trans (by
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ0.isRoot_cyclotomic (NeZero.pos j)))
  have hφζ : φ ζK = Complex.exp (2 * Real.pi * Complex.I / j) :=
    (hζK.powerBasis ℚ).lift_gen _ _
  -- Build S_ideals: finite set of HeightOneSpectrum (𝓞 K) lying over primes in T
  let primesT := T.filter Nat.Prime
  let S_ideals : Finset (HeightOneSpectrum (𝓞 K)) :=
    primesT.attach.biUnion (fun p => OMA.H2Proof.primesOverFinsetInt p.1 (Finset.mem_filter.mp p.2).2)
  have hS_card : S_ideals.card ≤ j * T.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ p ∈ primesT.attach,
            (OMA.H2Proof.primesOverFinsetInt (j := j) p.1 (Finset.mem_filter.mp p.2).2).card
        ≤ ∑ _p ∈ primesT.attach, j :=
          Finset.sum_le_sum fun p _ =>
            OMA.H2Proof.card_primesOverFinsetInt_le p.1 (Finset.mem_filter.mp p.2).2
      _ = primesT.card * j := by simp
      _ ≤ T.card * j := Nat.mul_le_mul_right j (Finset.card_filter_le _ _)
      _ = j * T.card := Nat.mul_comm _ _
  -- S-unit subgroup U_S of Kˣ
  let U_S : Subgroup Kˣ :=
    { carrier := {x : Kˣ | ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S_ideals → v.valuation K (x : K) = 1}
      mul_mem' := fun hx hy v hv => by simp [hx v hv, hy v hv]
      one_mem' := fun v _ => by simp
      inv_mem' := fun hx v hv => by simp [hx v hv] }
  -- Valuation homomorphism from Additive U_S to (S_ideals → ℤ)
  let Φ : Additive U_S →+ (S_ideals → ℤ) :=
    { toFun := fun x v => WithZero.log (v.1.valuation K ((x.toMul : U_S) : Kˣ))
      map_zero' := by ext v; simp
      map_add' := fun x y => by
        ext v
        simp only [toMul_add, Pi.add_apply]
        have hx0 : v.1.valuation K (((x.toMul : U_S) : Kˣ) : K) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr ((x.toMul : U_S) : Kˣ).ne_zero
        have hy0 : v.1.valuation K (((y.toMul : U_S) : Kˣ) : K) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr ((y.toMul : U_S) : Kˣ).ne_zero
        simpa [Subgroup.coe_mul, Units.val_mul, map_mul] using WithZero.log_mul hx0 hy0 }
  let M : Submodule ℤ (S_ideals → ℤ) := LinearMap.range Φ.toIntLinearMap
  obtain ⟨r, o, hro, bO, bM, _, _⟩ :=
    Submodule.exists_smith_normal_form_of_le (Pi.basisFun ℤ S_ideals) M ⊤ le_top
  have ho : o = S_ideals.card := by
    have hcard := Fintype.card_eq.mpr
      ⟨(bO.map (LinearEquiv.ofTop ⊤ rfl)).indexEquiv (Pi.basisFun ℤ S_ideals)⟩
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard
  have hr_card : r ≤ j * T.card := (hro.trans_eq ho).trans hS_card
  have hgenM : ∀ i : Fin r, ∃ g : U_S, Φ (Additive.ofMul g) = (bM i : S_ideals → ℤ) := by
    intro i
    have hi : (bM i : S_ideals → ℤ) ∈ M := (bM i).2
    obtain ⟨x, hx⟩ := hi
    exact ⟨x.toMul, hx⟩
  choose g hg using hgenM
  -- Torsion generator and fundamental system of (𝓞 K)ˣ
  obtain ⟨ζt, hζt⟩ := IsCyclic.exists_monoid_generator (α := NumberField.Units.torsion K)
  let inc : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  let G_K : Finset Kˣ :=
    {inc (ζt : (𝓞 K)ˣ)} ∪
      (Finset.univ.image (fun i : Fin (NumberField.Units.rank K) =>
        inc (NumberField.Units.fundSystem K i))) ∪
      (Finset.univ.image (fun i : Fin r => (g i : Kˣ)))
  let φU : Kˣ →* ℂˣ := Units.map φ.toRingHom.toMonoidHom
  refine ⟨G_K.image φU, ?_, ?_⟩
  · have hrank : 1 + NumberField.Units.rank K ≤ j := by
      have hpos : 0 < Fintype.card (NumberField.InfinitePlace K) := Fintype.card_pos
      rw [NumberField.Units.rank, Nat.add_sub_of_le hpos]
      rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := j) K (by omega),
        IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two j K, zero_add]
      exact (Nat.div_le_self _ 2).trans (Nat.totient_le j)
    refine Finset.card_image_le.trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
    have hc1 : ({inc (ζt : (𝓞 K)ˣ)} : Finset Kˣ).card = 1 := Finset.card_singleton _
    have hc2 : (Finset.univ.image (fun i : Fin (NumberField.Units.rank K) =>
        inc (NumberField.Units.fundSystem K i))).card ≤ NumberField.Units.rank K :=
      Finset.card_image_le.trans (by simp)
    have hc3 : (Finset.univ.image (fun i : Fin r => (g i : Kˣ))).card ≤ r :=
      Finset.card_image_le.trans (by simp)
    rw [mul_add, mul_one]
    omega
  · intro x hx2 hfac ζ hζ
    rw [_root_.mem_primitiveRoots (NeZero.pos j)] at hζ
    obtain ⟨k, _, hk⟩ := hζ0.eq_pow_of_pow_eq_one hζ.pow_eq_one
    let μ : K := ζK ^ k
    have hφμ : φ μ = ζ := by
      dsimp [μ]
      rw [map_pow, hφζ, hk]
    have hμ : IsPrimitiveRoot μ j :=
      IsPrimitiveRoot.of_map_of_injective (by simpa [hφμ] using hζ) φ.injective
    have hμ_int : IsIntegral ℤ μ := hμ.isIntegral (NeZero.pos j)
    let y : 𝓞 K := (x : 𝓞 K) - ⟨μ, hμ_int⟩
    have hyK_eq : ((y : 𝓞 K) : K) = (x : K) - μ := rfl
    have hφy : φ (y : K) = (x : ℂ) - ζ := by
      rw [hyK_eq, map_sub, map_natCast, hφμ]
    have hne_C : (x : ℂ) - ζ ≠ 0 := by
      intro h0
      have heq : (x : ℂ) = ζ := sub_eq_zero.mp h0
      have hn1 : ‖(x : ℂ)‖ = x := by simp
      have hn2 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (NeZero.ne j)
      have hx1 : (x : ℝ) = 1 := by rw [← hn1, heq, hn2]
      have hx2' : (2 : ℝ) ≤ x := by exact_mod_cast hx2
      linarith
    have hyK_ne : (y : K) ≠ 0 := fun h0 => hne_C (by rw [← hφy, h0, map_zero])
    have hy_ne : y ≠ 0 := fun h0 => hyK_ne (by simp [h0])
    let uK : Kˣ := Units.mk0 (y : K) hyK_ne
    have hu_mem : uK ∈ U_S := by
      intro v hvS
      by_contra hval
      have hle : v.valuation K (y : K) ≤ 1 := v.valuation_le_one y
      have hlt : v.valuation K (y : K) < 1 := lt_of_le_of_ne hle hval
      have hdvd : v.asIdeal ∣ Ideal.span {y} := (v.valuation_lt_one_iff_dvd y).mp hlt
      have : v.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime v.ne_bot v.isPrime
      obtain ⟨p, n, hn, hpv, hp, habs⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
      have hnorm_dvd : v.asIdeal.absNorm ∣ (Ideal.span {y}).absNorm :=
        Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
      have hp_dvd_abs : p ∣ (Ideal.span {y}).absNorm :=
        (dvd_pow_self p hn.ne').trans (habs ▸ hnorm_dvd)
      rw [Ideal.absNorm_span_singleton] at hp_dvd_abs
      have hnorm_eq : (Algebra.norm ℤ y : ℚ) =
          Polynomial.eval (x : ℤ) (Polynomial.cyclotomic j ℤ) := by
        rw [Algebra.coe_norm_int]
        rw [show ((y : 𝓞 K) : K) = (x : K) - μ from hyK_eq]
        exact OMA.H2Proof.norm_nat_sub_primitiveRoot hj hμ x
      have hnorm_int : Algebra.norm ℤ y = Polynomial.eval (x : ℤ) (Polynomial.cyclotomic j ℤ) := by
        exact_mod_cast hnorm_eq
      rw [hnorm_int] at hp_dvd_abs
      have heval_ne : (Polynomial.eval (x : ℤ) (Polynomial.cyclotomic j ℤ)).natAbs ≠ 0 := by
        rw [← hnorm_int, Int.natAbs_ne_zero, Algebra.norm_ne_zero_iff]
        exact hy_ne
      have hpT : p ∈ T := hfac (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_abs, heval_ne⟩)
      have hpT' : p ∈ primesT := Finset.mem_filter.mpr ⟨hpT, hp⟩
      apply hvS
      refine Finset.mem_biUnion.mpr ⟨⟨p, hpT'⟩, Finset.mem_attach _ _, ?_⟩
      exact OMA.H2Proof.mem_primesOverFinsetInt hp v hpv
    -- Express uK in U_S via generators
    let uS : U_S := ⟨uK, hu_mem⟩
    let c : Fin r → ℤ := bM.repr ⟨Φ (Additive.ofMul uS), LinearMap.mem_range_self _ _⟩
    have hΦ : Φ (Additive.ofMul uS) = Φ (Additive.ofMul (∏ i : Fin r, (g i) ^ (c i))) := by
      have hsum : (⟨Φ (Additive.ofMul uS), LinearMap.mem_range_self _ _⟩ : M) =
          ∑ i : Fin r, c i • bM i := (bM.sum_repr _).symm
      have hsum' : Φ (Additive.ofMul uS) = ∑ i : Fin r, c i • (bM i : S_ideals → ℤ) := by
        simpa using congrArg Subtype.val hsum
      rw [hsum']
      have hrhs : Φ (Additive.ofMul (∏ i : Fin r, (g i) ^ (c i))) =
          ∑ i : Fin r, c i • Φ (Additive.ofMul (g i)) := by
        rw [ofMul_prod, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ofMul_zpow, map_zsmul]
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg i]
    let wS : U_S := uS * (∏ i : Fin r, (g i) ^ (c i))⁻¹
    have hw_val1 : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((wS : Kˣ) : K) = 1 := by
      intro v
      by_cases hv : v ∈ S_ideals
      · have hlog : WithZero.log (v.valuation K ((wS : Kˣ) : K)) = 0 := by
          have hwΦ : Φ (Additive.ofMul wS) = 0 := by
            rw [show wS = uS * (∏ i : Fin r, (g i) ^ (c i))⁻¹ from rfl,
              ofMul_mul, map_add, ofMul_inv, map_neg, hΦ, add_neg_cancel]
          simpa [Φ] using congrFun hwΦ ⟨v, hv⟩
        have hv0 : v.valuation K ((wS : Kˣ) : K) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr (wS : Kˣ).ne_zero
        rw [← WithZero.exp_log hv0, hlog, WithZero.exp_zero]
      · exact wS.2 v hv
    have hw_int : ((wS : Kˣ) : K) ∈ (algebraMap (𝓞 K) K).range :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one K ((wS : Kˣ) : K)
        fun v => (hw_val1 v).le
    have hwinv_int : (((wS⁻¹ : U_S) : Kˣ) : K) ∈ (algebraMap (𝓞 K) K).range :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one K (((wS⁻¹ : U_S) : Kˣ) : K)
        fun v => by simp [map_inv₀, hw_val1 v]
    obtain ⟨w1, hw1⟩ := hw_int
    obtain ⟨w2, hw2⟩ := hwinv_int
    have hw12 : w1 * w2 = 1 := NumberField.RingOfIntegers.coe_injective (by
      rw [map_mul, hw1, hw2, map_one, Subgroup.coe_inv, Units.val_inv_eq_inv_val]
      exact mul_inv_cancel₀ (wS : Kˣ).ne_zero)
    have hw21 : w2 * w1 = 1 := by rw [mul_comm, hw12]
    let wO : (𝓞 K)ˣ := ⟨w1, w2, hw12, hw21⟩
    have hwO_eq : inc wO = (wS : Kˣ) := by
      ext
      exact hw1
    -- Show inc wO is in closure of G_K
    have hmem_unit : ∀ z : (𝓞 K)ˣ, inc z ∈ Subgroup.closure (G_K : Set Kˣ) := by
      intro z
      have hz : z ∈ Subgroup.closure (Set.range (NumberField.Units.fundSystem K)) ⊔
          NumberField.Units.torsion K := by
        rw [NumberField.Units.closure_fundSystem_sup_torsion_eq_top K]
        trivial
      rw [Subgroup.mem_sup] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [map_mul]
      refine Subgroup.mul_mem _ ?_ ?_
      · refine Subgroup.closure_induction (p := fun u _ => inc u ∈ Subgroup.closure (G_K : Set Kˣ))
          ?_ (by simp) (fun _ _ _ _ hu hv => by rw [map_mul]; exact Subgroup.mul_mem _ hu hv)
          (fun _ _ hu => by rw [map_inv]; exact Subgroup.inv_mem _ hu) ha
        rintro u ⟨i, rfl⟩
        exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
      · obtain ⟨m, hm⟩ := hζt ⟨b, hb⟩
        have hb_eq : b = (ζt : (𝓞 K)ˣ) ^ m := by
          simpa using congrArg Subtype.val hm.symm
        rw [hb_eq, map_pow]
        refine Subgroup.pow_mem _ (Subgroup.subset_closure (Finset.mem_coe.mpr ?_)) _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have huK_mem : uK ∈ Subgroup.closure (G_K : Set Kˣ) := by
      have hu_eq : uK = (wS : Kˣ) * (∏ i : Fin r, (g i : Kˣ) ^ (c i)) := by
        dsimp [wS, uS]
        simp
      rw [hu_eq, ← hwO_eq]
      refine Subgroup.mul_mem _ (hmem_unit wO) ?_
      refine Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ ?_ _
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    have hφu_mem : φU uK ∈ Subgroup.closure ((G_K.image φU : Finset ℂˣ) : Set ℂˣ) := by
      rw [Finset.coe_image, ← MonoidHom.map_closure]
      exact Subgroup.mem_map_of_mem φU huK_mem
    refine ⟨φU uK, hφu_mem, ?_⟩
    change φ (y : K) = (x : ℂ) - ζ
    exact hφy
