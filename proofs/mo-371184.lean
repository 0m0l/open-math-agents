import OMAStatements.S_mo_371184
import Mathlib

open MvPolynomial

namespace OMA.P_mo_371184

private lemma exists_minimalPrime_notMem_of_locallyClosed {n : ℕ}
    {X : Set (Fin n → ℂ)} {I J : Ideal (MvPolynomial (Fin n) ℂ)}
    (hX : X = zeroLocus ℂ I \ zeroLocus ℂ J)
    {x : Fin n → ℂ} (hx_cl : x ∈ zeroLocus ℂ (vanishingIdeal ℂ X)) :
    ∃ P₀ ∈ (vanishingIdeal ℂ X).minimalPrimes,
      P₀ ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom ∧
      ∃ g ∈ J, g ∉ P₀ := by
  let I₀ := vanishingIdeal ℂ X
  let mx : Ideal (MvPolynomial (Fin n) ℂ) :=
    RingHom.ker (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom
  have hmx : mx.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P₀, hP₀_min, hP₀_mx⟩ :=
    Ideal.exists_minimalPrimes_le (fun p hp => RingHom.mem_ker.mpr (hx_cl p hp) : I₀ ≤ mx)
  refine ⟨P₀, hP₀_min, hP₀_mx, ?_⟩
  by_contra! hJP₀
  have hfin : I₀.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I₀
  have hfin_diff : (I₀.minimalPrimes \ {P₀}).Finite := hfin.subset Set.sdiff_subset
  let others : Finset (Ideal (MvPolynomial (Fin n) ℂ)) := hfin_diff.toFinset
  have hex : ∀ P ∈ others, ∃ h ∈ P, h ∉ P₀ := by
    intro P hP
    have hP' : P ∈ I₀.minimalPrimes \ {P₀} := hfin_diff.mem_toFinset.mp hP
    exact SetLike.not_le_iff_exists.mp fun hle =>
      hP'.2 (le_antisymm hle (hP₀_min.2 hP'.1.1 hle))
  let pick : Ideal (MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ := fun P =>
    if hP : P ∈ others then (hex P hP).choose else 1
  have hpickP : ∀ P ∈ others, pick P ∈ P := fun P hP => by
    simp only [pick, dif_pos hP]; exact (hex P hP).choose_spec.1
  have hpickP₀ : ∀ P ∈ others, pick P ∉ P₀ := fun P hP => by
    simp only [pick, dif_pos hP]; exact (hex P hP).choose_spec.2
  let h : MvPolynomial (Fin n) ℂ := ∏ P ∈ others, pick P
  have hh_not_P₀ : h ∉ P₀ := by
    intro hh; obtain ⟨P, hP, hmem⟩ := hP₀_min.1.1.prod_mem_iff.mp hh; exact hpickP₀ P hP hmem
  have hh_not_I₀ : h ∉ I₀ := fun hh => hh_not_P₀ (hP₀_min.1.2 hh)
  rw [mem_vanishingIdeal_iff] at hh_not_I₀; push Not at hh_not_I₀
  obtain ⟨y, hyX, hyh⟩ := hh_not_I₀
  have hyJ : y ∈ zeroLocus ℂ J := by
    intro g hgJ
    have hgh_rad : g * h ∈ I₀.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro Q ⟨hI₀Q, _⟩
      obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le hI₀Q
      by_cases hPeq : P = P₀
      · subst hPeq; exact hPQ (Ideal.mul_mem_right _ P (hJP₀ g hgJ))
      · have hmem : P ∈ others := hfin_diff.mem_toFinset.mpr ⟨hP_min, hPeq⟩
        have hhP : h ∈ P := by
          obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem pick hmem
          have hh_eq : h = pick P * u := hu
          exact hh_eq ▸ Ideal.mul_mem_right u P (hpickP P hmem)
        exact hPQ (Ideal.mul_mem_left P g hhP)
    obtain ⟨k, hk⟩ := hgh_rad
    have hpow : (aeval y (g * h)) ^ k = 0 := by rw [← map_pow]; exact hk y hyX
    rw [map_mul] at hpow
    exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)).resolve_right hyh
  rw [hX] at hyX; exact hyX.2 hyJ

private lemma exists_const_mul_dvd {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    [IsDomain S] [Algebra R S] {x : S} (hx : x ≠ 0) (hint : IsIntegral R x) :
    ∃ a₀ : R, a₀ ≠ 0 ∧ ∃ u : S, algebraMap R S a₀ = x * u := by
  obtain ⟨P, hP_mon, hP_ev⟩ := hint
  obtain ⟨Qp, hP_eq⟩ := Polynomial.X_pow_dvd_iff.mpr fun d (hd : d < P.natTrailingDegree) =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hQp_ev : Polynomial.aeval x Qp = 0 := by
    have h0 := congrArg (Polynomial.aeval x) hP_eq
    simp only [Polynomial.aeval_def, hP_ev, map_mul, map_pow, Polynomial.eval₂_X] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ hx)
  refine ⟨Qp.coeff 0, fun ha0 => ?_, -Polynomial.aeval x Qp.divX, ?_⟩
  · have hk_ne : P.coeff P.natTrailingDegree ≠ 0 :=
      Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP_mon.ne_zero
    have hcoeff : (Polynomial.X ^ P.natTrailingDegree * Qp).coeff (0 + P.natTrailingDegree) = Qp.coeff 0 :=
      Polynomial.coeff_X_pow_mul Qp P.natTrailingDegree 0
    rw [zero_add, ← hP_eq] at hcoeff; exact hk_ne (hcoeff.trans ha0)
  · have hsplit := congrArg (Polynomial.aeval x) (Polynomial.divX_mul_X_add Qp)
    simp only [hQp_ev, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hsplit
    calc algebraMap R S (Qp.coeff 0)
      _ = algebraMap R S (Qp.coeff 0) - (Polynomial.aeval x Qp.divX * x + algebraMap R S (Qp.coeff 0)) := by
          rw [hsplit, sub_zero]
      _ = x * -Polynomial.aeval x Qp.divX := by ring

private lemma dvr_to_powerSeries {D : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Algebra ℂ D]
    (res : D →ₐ[ℂ] ℂ) (hker : RingHom.ker res.toRingHom = IsLocalRing.maximalIdeal D) :
    ∃ Φ : D →ₐ[ℂ] PowerSeries ℂ,
      Function.Injective Φ ∧
      PowerSeries.constantCoeff.comp Φ.toRingHom = res.toRingHom := by
  obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hϖ_max : IsLocalRing.maximalIdeal D = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr
  have hϖ_ne : ϖ ≠ 0 := hϖ_irr.ne_zero
  have hres_ϖ : res ϖ = 0 := by
    change ϖ ∈ RingHom.ker res.toRingHom; rw [hker, hϖ_max]; exact Ideal.subset_span rfl
  have hstep : ∀ d : D, ∃ d' : D, d = algebraMap ℂ D (res d) + ϖ * d' := by
    intro d
    have hd : d - algebraMap ℂ D (res d) ∈ IsLocalRing.maximalIdeal D := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hϖ_max, Ideal.mem_span_singleton] at hd
    exact hd.imp fun d' hd' => by linear_combination hd'
  let step : D → D := fun d => (hstep d).choose
  have hstep_eq : ∀ d : D, d = algebraMap ℂ D (res d) + ϖ * step d := fun d => (hstep d).choose_spec
  let coeff : D → ℕ → ℂ := fun d k => res (step^[k] d)
  have happrox : ∀ (N : ℕ) (d : D),
      d = ∑ k ∈ Finset.range N, algebraMap ℂ D (coeff d k) * ϖ ^ k + ϖ ^ N * step^[N] d := by
    intro N; induction N with
    | zero => intro d; simp
    | succ N ih =>
      intro d; rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      have h1 := ih d; have h2 := hstep_eq (step^[N] d)
      calc d = ∑ k ∈ Finset.range N, algebraMap ℂ D (coeff d k) * ϖ ^ k + ϖ ^ N * step^[N] d := h1
        _ = ∑ k ∈ Finset.range N, algebraMap ℂ D (coeff d k) * ϖ ^ k +
            ϖ ^ N * (algebraMap ℂ D (res (step^[N] d)) + ϖ * step (step^[N] d)) := by rw [← h2]
        _ = (∑ k ∈ Finset.range N, algebraMap ℂ D (coeff d k) * ϖ ^ k +
            algebraMap ℂ D (coeff d N) * ϖ ^ N) + ϖ ^ (N + 1) * step (step^[N] d) := by
          simp only [coeff, pow_succ']; ring
  have hunique : ∀ (N : ℕ) (c₁ c₂ : ℕ → ℂ) (x₁ x₂ : D),
      ∑ k ∈ Finset.range N, algebraMap ℂ D (c₁ k) * ϖ ^ k + ϖ ^ N * x₁ =
      ∑ k ∈ Finset.range N, algebraMap ℂ D (c₂ k) * ϖ ^ k + ϖ ^ N * x₂ →
      ∀ k < N, c₁ k = c₂ k := by
    intro N; induction N with
    | zero => intro _ _ _ _ _ k hk; omega
    | succ N ih =>
      intro c₁ c₂ x₁ x₂ heq k hk
      have hc0 : c₁ 0 = c₂ 0 := by
        have hres := congrArg res heq
        simp only [map_add, map_sum, map_mul, map_pow, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, hres_ϖ] at hres
        have hz : ∀ (c : ℕ → ℂ) (x : D),
            ∑ i ∈ Finset.range (N + 1), c i * (0 : ℂ) ^ i + (0 : ℂ) ^ (N + 1) * res x = c 0 := by
          intro c x; rw [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero, Finset.sum_range_succ']; simp
        rw [hz c₁ x₁, hz c₂ x₂] at hres; exact hres
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hc0
      · have hs : ∀ (c : ℕ → ℂ) (x : D),
            ∑ i ∈ Finset.range (N + 1), algebraMap ℂ D (c i) * ϖ ^ i + ϖ ^ (N + 1) * x =
            algebraMap ℂ D (c 0) +
            ϖ * (∑ i ∈ Finset.range N, algebraMap ℂ D (c (i + 1)) * ϖ ^ i + ϖ ^ N * x) := by
          intro c x; rw [Finset.sum_range_succ', pow_zero, mul_one, mul_add, Finset.mul_sum]
          have hsum : ∑ i ∈ Finset.range N, algebraMap ℂ D (c (i + 1)) * ϖ ^ (i + 1) =
              ∑ i ∈ Finset.range N, ϖ * (algebraMap ℂ D (c (i + 1)) * ϖ ^ i) :=
            Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
          rw [hsum, pow_succ']; ring
        rw [hs c₁ x₁, hs c₂ x₂, hc0] at heq
        have heq'' := mul_left_cancel₀ hϖ_ne (add_left_cancel heq)
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
          ih (fun i => c₁ (i + 1)) (fun i => c₂ (i + 1)) x₁ x₂ heq'' (k - 1) (by omega)
  let Φfun : D → PowerSeries ℂ := fun d => PowerSeries.mk (coeff d)
  have hadd : ∀ d₁ d₂ : D, Φfun (d₁ + d₂) = Φfun d₁ + Φfun d₂ := by
    intro d₁ d₂; ext k; simp only [Φfun, map_add, PowerSeries.coeff_mk]
    have hcomb : ∑ i ∈ Finset.range (k + 1), algebraMap ℂ D (coeff (d₁ + d₂) i) * ϖ ^ i +
        ϖ ^ (k + 1) * step^[k + 1] (d₁ + d₂) =
        ∑ i ∈ Finset.range (k + 1), algebraMap ℂ D (coeff d₁ i + coeff d₂ i) * ϖ ^ i +
        ϖ ^ (k + 1) * (step^[k + 1] d₁ + step^[k + 1] d₂) := by
      rw [← happrox (k + 1) (d₁ + d₂)]; conv_lhs => rw [happrox (k + 1) d₁, happrox (k + 1) d₂]
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    exact hunique (k + 1) _ _ _ _ hcomb k (Nat.lt_succ_self k)
  have hmul : ∀ d₁ d₂ : D, Φfun (d₁ * d₂) = Φfun d₁ * Φfun d₂ := by
    intro d₁ d₂; ext k; simp only [Φfun, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    let N := k + 1
    let cprod : ℕ → ℂ := fun m => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff d₁ ij.1 * coeff d₂ ij.2
    let term : ℕ × ℕ → D := fun ij => algebraMap ℂ D (coeff d₁ ij.1 * coeff d₂ ij.2) * ϖ ^ (ij.1 + ij.2)
    have hsum_eq : (∑ i ∈ Finset.range N, algebraMap ℂ D (coeff d₁ i) * ϖ ^ i) *
        (∑ j ∈ Finset.range N, algebraMap ℂ D (coeff d₂ j) * ϖ ^ j) =
        ∑ m ∈ Finset.range N, algebraMap ℂ D (cprod m) * ϖ ^ m +
        ϖ ^ N * (∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => N ≤ ij.1 + ij.2),
          algebraMap ℂ D (coeff d₁ ij.1 * coeff d₂ ij.2) * ϖ ^ (ij.1 + ij.2 - N)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N) (fun ij => ij.1 + ij.2 < N)]
      have hterm : ∀ ij ∈ Finset.range N ×ˢ Finset.range N,
          (algebraMap ℂ D (coeff d₁ ij.1) * ϖ ^ ij.1) * (algebraMap ℂ D (coeff d₂ ij.2) * ϖ ^ ij.2) = term ij := by
        intro ij _; simp only [term, map_mul, pow_add]; ring
      rw [Finset.sum_congr rfl (fun ij hij => hterm ij (Finset.filter_subset _ _ hij))]
      rw [Finset.sum_congr rfl (fun ij hij => hterm ij (Finset.filter_subset _ _ hij))]
      congr 1
      · have hflt : (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 < N) =
            (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal := by
          ext ij; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨fun ⟨_, hlt⟩ => ⟨ij.1 + ij.2, hlt, rfl⟩, fun ⟨m, hm, hij⟩ => ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
        rw [hflt, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun m _ => ?_
          simp only [cprod, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; simp [hij]
        · intro m₁ _ m₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro ij h1 h2
          exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp h1).symm.trans
            (Finset.HasAntidiagonal.mem_antidiagonal.mp h2))
      · have hle_flt : (Finset.range N ×ˢ Finset.range N).filter (fun ij => ¬ ij.1 + ij.2 < N) =
            (Finset.range N ×ˢ Finset.range N).filter (fun ij => N ≤ ij.1 + ij.2) := by ext ij; simp [not_lt]
        rw [hle_flt, Finset.mul_sum]; refine Finset.sum_congr rfl fun ij hij => ?_
        have hle : N ≤ ij.1 + ij.2 := (Finset.mem_filter.mp hij).2
        simp only [term]; rw [mul_left_comm (ϖ ^ N), ← pow_add, Nat.add_sub_cancel' hle]
    let S₁ := ∑ i ∈ Finset.range N, algebraMap ℂ D (coeff d₁ i) * ϖ ^ i
    let S₂ := ∑ j ∈ Finset.range N, algebraMap ℂ D (coeff d₂ j) * ϖ ^ j
    let R_tail := ∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => N ≤ ij.1 + ij.2),
      algebraMap ℂ D (coeff d₁ ij.1 * coeff d₂ ij.2) * ϖ ^ (ij.1 + ij.2 - N)
    have hcomb : ∑ m ∈ Finset.range N, algebraMap ℂ D (coeff (d₁ * d₂) m) * ϖ ^ m + ϖ ^ N * step^[N] (d₁ * d₂) =
        ∑ m ∈ Finset.range N, algebraMap ℂ D (cprod m) * ϖ ^ m +
        ϖ ^ N * (R_tail + S₁ * step^[N] d₂ + S₂ * step^[N] d₁ + ϖ ^ N * step^[N] d₁ * step^[N] d₂) := by
      rw [← happrox N (d₁ * d₂)]; conv_lhs => rw [happrox N d₁, happrox N d₂]
      calc (S₁ + ϖ ^ N * step^[N] d₁) * (S₂ + ϖ ^ N * step^[N] d₂)
        _ = S₁ * S₂ + ϖ ^ N * (S₁ * step^[N] d₂ + S₂ * step^[N] d₁ + ϖ ^ N * step^[N] d₁ * step^[N] d₂) := by ring
        _ = _ := by rw [hsum_eq]; ring
    exact hunique N _ _ _ _ hcomb k (Nat.lt_succ_self k)
  have hcomm : ∀ c : ℂ, Φfun (algebraMap ℂ D c) = algebraMap ℂ (PowerSeries ℂ) c := by
    intro c; ext k
    simp only [Φfun, PowerSeries.coeff_mk, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    have hc_eq : algebraMap ℂ D c = ∑ i ∈ Finset.range (k + 1),
        algebraMap ℂ D (if i = 0 then c else 0) * ϖ ^ i + ϖ ^ (k + 1) * 0 := by
      rw [Finset.sum_range_succ']; simp
    exact hunique (k + 1) (coeff (algebraMap ℂ D c)) (fun i => if i = 0 then c else 0)
      (step^[k + 1] (algebraMap ℂ D c)) 0 (by rw [← happrox (k + 1) (algebraMap ℂ D c), hc_eq])
      k (Nat.lt_succ_self k)
  let Φ : D →ₐ[ℂ] PowerSeries ℂ :=
    { toFun := Φfun, map_one' := by simpa only [map_one] using hcomm 1, map_mul' := hmul,
      map_zero' := by simpa only [map_zero] using hcomm 0, map_add' := hadd, commutes' := hcomm }
  refine ⟨Φ, ?_, by ext d; simp [Φ, Φfun, coeff]⟩
  rw [injective_iff_map_eq_zero]; intro d hd
  have hd_mem : ∀ N : ℕ, d ∈ (IsLocalRing.maximalIdeal D) ^ N := by
    intro N; have h0 : coeff d = 0 := by ext k; simpa [Φ, Φfun] using congrArg (PowerSeries.coeff k) hd
    have happroxN := happrox N d
    simp only [h0, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add] at happroxN
    rw [happroxN, hϖ_max, Ideal.span_singleton_pow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hbot : (⨅ N : ℕ, (IsLocalRing.maximalIdeal D) ^ N) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal D) Ideal.IsPrime.ne_top'
  rwa [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]

private lemma finiteDimensional_fractionRing {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    (hfin : Module.Finite R S) :
    @FiniteDimensional (FractionRing R) (FractionRing S) _ _
      (FractionRing.liftAlgebra R (FractionRing S)).toModule := by
  classical
  let K := FractionRing R; let L := FractionRing S
  letI : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine ⟨⟨T.image (algebraMap S L), eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective S x
  have hs0 : (s : S) ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨a₀, ha₀_ne, u, hu⟩ := exists_const_mul_dvd hs0 (Algebra.IsIntegral.isIntegral (R := R) (s : S))
  have hbu_spanL : algebraMap S L (b * u) ∈ Submodule.span K ((T.image (algebraMap S L) : Finset L) : Set L) := by
    have hbu : b * u ∈ Submodule.span R (T : Set S) := by rw [hT]; exact Submodule.mem_top
    refine Submodule.span_induction (fun t ht => Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))) (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx => ?_) hbu
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx
  have hdiv_eq : algebraMap S L b / algebraMap S L (s : S) =
      (algebraMap R K a₀)⁻¹ • algebraMap S L (b * u) := by
    have ha₀S : algebraMap R S a₀ ≠ 0 := by simpa using (FaithfulSMul.algebraMap_injective R S).ne ha₀_ne
    have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ ha₀S)
    have hsL : algebraMap S L (s : S) ≠ 0 := by simpa using (IsFractionRing.injective S L).ne hs0
    have huL : algebraMap S L u ≠ 0 := by simpa using (IsFractionRing.injective S L).ne hu0
    rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R S L, hu, map_mul, map_mul, div_eq_mul_inv, mul_inv]
    calc algebraMap S L b * (algebraMap S L (s : S))⁻¹
      _ = ((algebraMap S L u)⁻¹ * algebraMap S L u) * (algebraMap S L b * (algebraMap S L (s : S))⁻¹) := by
          rw [inv_mul_cancel₀ huL, one_mul]
      _ = (algebraMap S L s)⁻¹ * (algebraMap S L u)⁻¹ * (algebraMap S L b * algebraMap S L u) := by ring
  exact hdiv_eq ▸ Submodule.smul_mem _ _ hbu_spanL

private lemma dedekind_dvr_curve {C : Type*} [CommRing C] [IsDedekindDomain C]
    [Algebra ℂ C] {M : Ideal C} (_hM_max : M.IsMaximal) (hM_ne : M ≠ ⊥)
    (hint : Algebra.IsIntegral ℂ (C ⧸ M)) :
    ∃ (resC : C →ₐ[ℂ] ℂ) (Φ : C →ₐ[ℂ] PowerSeries ℂ),
      RingHom.ker resC.toRingHom = M ∧
      Function.Injective Φ ∧
      PowerSeries.constantCoeff.comp Φ.toRingHom = resC.toRingHom := by
  let D := Localization.AtPrime M
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hM_ne D
  let eCM : ℂ ≃ₐ[ℂ] (C ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (C ⧸ M)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let resC : C →ₐ[ℂ] ℂ := eCM.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)
  have hresC_ker : RingHom.ker resC.toRingHom = M := by
    ext c; simp [resC, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hresC_unit : ∀ s : M.primeCompl, IsUnit (resC s.1) := by
    rintro ⟨s, hs⟩; rw [isUnit_iff_ne_zero]; intro h0; apply hs; rw [← hresC_ker]; exact h0
  let resD : D →ₐ[ℂ] ℂ :=
    { toRingHom := IsLocalization.lift hresC_unit
      commutes' := fun c => by
        change IsLocalization.lift hresC_unit (algebraMap ℂ D c) = c
        rw [IsScalarTower.algebraMap_apply ℂ C D, IsLocalization.lift_eq]; exact resC.commutes c }
  have hresD_ker : RingHom.ker resD.toRingHom = IsLocalRing.maximalIdeal D :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ D c, resD.commutes c⟩)
  obtain ⟨ΦD, hΦD_inj, hΦD_res⟩ := dvr_to_powerSeries resD hresD_ker
  let toD : C →ₐ[ℂ] D :=
    { toRingHom := algebraMap C D, commutes' := fun c => (IsScalarTower.algebraMap_apply ℂ C D c).symm }
  refine ⟨resC, ΦD.comp toD, hresC_ker,
    hΦD_inj.comp (IsLocalization.injective D M.primeCompl_le_nonZeroDivisors), ?_⟩
  ext c
  have hconst := RingHom.congr_fun hΦD_res (toD c)
  change PowerSeries.constantCoeff (ΦD (toD c)) = resD (toD c) at hconst
  change PowerSeries.constantCoeff (ΦD (toD c)) = resC c
  rw [hconst]; exact IsLocalization.lift_eq hresC_unit c

private lemma exists_curve_in_domain_of_poly {B : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] (evB : B →ₐ[ℂ] ℂ) (j : Polynomial ℂ →ₐ[ℂ] B)
    (hj_inj : Function.Injective j) (hj_int : j.IsIntegral)
    (hfin : @Module.Finite (Polynomial ℂ) B _ _ j.toAlgebra.toModule) :
    ∃ Φ : B →ₐ[ℂ] PowerSeries ℂ,
      Function.Injective Φ ∧
      PowerSeries.constantCoeff.comp Φ.toRingHom = evB.toRingHom := by
  let mB : Ideal B := RingHom.ker evB.toRingHom
  letI : Algebra (Polynomial ℂ) B := j.toAlgebra
  have : IsScalarTower ℂ (Polynomial ℂ) B := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have : FaithfulSMul (Polynomial ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hj_inj
  have : Algebra.IsIntegral (Polynomial ℂ) B := ⟨hj_int⟩
  have : Module.Finite (Polynomial ℂ) B := hfin
  let K := FractionRing (Polynomial ℂ); let L := FractionRing B
  letI : Algebra K L := FractionRing.liftAlgebra (Polynomial ℂ) L
  have : IsScalarTower (Polynomial ℂ) K L := FractionRing.isScalarTower_liftAlgebra (Polynomial ℂ) L
  have : FiniteDimensional K L := finiteDimensional_fractionRing hfin
  let C := integralClosure (Polynomial ℂ) L
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (Polynomial ℂ) K L
  let toC_hom : B →ₐ[Polynomial ℂ] C :=
    { toFun := fun b => ⟨algebraMap B L b, (hj_int b).map (IsScalarTower.toAlgHom (Polynomial ℂ) B L).toRingHom⟩
      map_one' := by ext; simp, map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp, map_add' := fun x y => by ext; simp
      commutes' := fun r => by ext; simp [IsScalarTower.algebraMap_apply (Polynomial ℂ) B L] }
  let toC : B →ₐ[ℂ] C := toC_hom.restrictScalars ℂ
  have htoC_inj : Function.Injective toC := fun _ _ h => IsFractionRing.injective B L (congrArg Subtype.val h)
  letI : Algebra B C := toC.toRingHom.toAlgebra
  have : Algebra.IsIntegral B C := ⟨fun c => by
    obtain ⟨P, hPm, hPe⟩ := c.2
    refine ⟨P.map j.toRingHom, hPm.map _, Subtype.ext ?_⟩
    have hcomp : C.val.toRingHom.comp ((algebraMap B C).comp j.toRingHom) = algebraMap (Polynomial ℂ) L :=
      RingHom.ext fun r => by
        change algebraMap B L (j r) = algebraMap (Polynomial ℂ) L r
        exact (IsScalarTower.algebraMap_apply (Polynomial ℂ) B L r).symm
    change C.val (Polynomial.eval₂ (algebraMap B C) c (P.map j.toRingHom)) = 0
    rw [Polynomial.eval₂_map]
    change C.val.toRingHom (Polynomial.eval₂ ((algebraMap B C).comp j.toRingHom) c P) = 0
    rw [Polynomial.hom_eval₂ P ((algebraMap B C).comp j.toRingHom) C.val.toRingHom c, hcomp]; exact hPe⟩
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective _ _).mpr htoC_inj
  have hmB_max : mB.IsMaximal := RingHom.ker_isMaximal_of_surjective evB.toRingHom
    fun c => ⟨algebraMap ℂ B c, by simp⟩
  obtain ⟨M, hM_max, hM_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := C) mB
  have hM_ne : M ≠ ⊥ := by
    intro hMbot
    have hmB_bot : mB = ⊥ := by
      rw [hM_over.over, hMbot]; ext b
      refine ⟨fun hb => ?_, fun hb => by rw [Ideal.mem_bot.mp hb]; exact Ideal.zero_mem _⟩
      exact htoC_inj ((Ideal.mem_bot.mp (by rw [Ideal.mem_under] at hb; exact hb)).trans (map_zero toC).symm)
    have hcomp_inj : Function.Injective (evB.comp j) :=
      ((RingHom.injective_iff_ker_eq_bot _).mpr hmB_bot).comp hj_inj
    exact Polynomial.X_sub_C_ne_zero (evB (j Polynomial.X)) (hcomp_inj (by
      rw [map_zero]; change evB (j (Polynomial.X - Polynomial.C (evB (j Polynomial.X)))) = 0
      rw [map_sub, ← Polynomial.algebraMap_eq, j.commutes, map_sub, evB.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]))
  have hintCM : Algebra.IsIntegral ℂ (C ⧸ M) := by
    refine ⟨fun q => Quotient.inductionOn q fun c => ?_⟩
    obtain ⟨Pc, hPc_mon, hPc_ev⟩ := c.2
    refine ⟨Pc.map (evB.comp j).toRingHom, hPc_mon.map _, ?_⟩
    have hrel : ∀ r : Polynomial ℂ,
        Ideal.Quotient.mk M (algebraMap (Polynomial ℂ) C r) = algebraMap ℂ (C ⧸ M) ((evB.comp j) r) := by
      intro r
      have hjr : j r - algebraMap ℂ B (evB (j r)) ∈ M.under B := by
        rw [← hM_over.over]; simp [mB, RingHom.mem_ker]
      have hcr : toC (j r) - algebraMap ℂ C (evB (j r)) ∈ M := by rw [← toC.commutes, ← map_sub]; exact hjr
      have heq_sub := (Ideal.Quotient.eq_zero_iff_mem).mpr hcr
      rw [map_sub, sub_eq_zero] at heq_sub; exact heq_sub
    have hcomp_ring : (algebraMap ℂ (C ⧸ M)).comp (evB.comp j).toRingHom =
        (Ideal.Quotient.mk M).comp (algebraMap (Polynomial ℂ) C) := RingHom.ext fun r => (hrel r).symm
    have hC_ev : Polynomial.eval₂ (algebraMap (Polynomial ℂ) C) c Pc = 0 := by
      ext
      change Polynomial.eval₂ (C.val.toRingHom.comp (algebraMap (Polynomial ℂ) C)) (C.val.toRingHom c) Pc = 0 at hPc_ev
      rw [← Polynomial.hom_eval₂ Pc (algebraMap (Polynomial ℂ) C) C.val.toRingHom c] at hPc_ev; exact hPc_ev
    change Polynomial.eval₂ (algebraMap ℂ (C ⧸ M)) (Ideal.Quotient.mk M c) (Pc.map (evB.comp j).toRingHom) = 0
    rw [Polynomial.eval₂_map, hcomp_ring,
      ← Polynomial.hom_eval₂ Pc (algebraMap (Polynomial ℂ) C) (Ideal.Quotient.mk M) c, hC_ev, map_zero]
  obtain ⟨resC, ΦC, hresC_ker, hΦC_inj, hΦC_res⟩ := dedekind_dvr_curve hM_max hM_ne hintCM
  refine ⟨ΦC.comp toC, hΦC_inj.comp htoC_inj, ?_⟩
  ext b
  have hconst := RingHom.congr_fun hΦC_res (toC b)
  change PowerSeries.constantCoeff (ΦC (toC b)) = resC (toC b) at hconst
  change PowerSeries.constantCoeff (ΦC (toC b)) = evB b
  rw [hconst]
  have hb_mem : b - algebraMap ℂ B (evB b) ∈ M.under B := by rw [← hM_over.over]; simp [mB, RingHom.mem_ker]
  have hc : toC b - algebraMap ℂ C (evB b) ∈ M := by rw [← toC.commutes, ← map_sub]; exact hb_mem
  have hc0 : resC (toC b - algebraMap ℂ C (evB b)) = 0 := by
    change toC b - algebraMap ℂ C (evB b) ∈ RingHom.ker resC.toRingHom; rw [hresC_ker]; exact hc
  rwa [map_sub, resC.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hc0

private lemma exists_curve_in_domain {n : ℕ} (P₀ : Ideal (MvPolynomial (Fin n) ℂ))
    [P₀.IsPrime] (x : Fin n → ℂ)
    (hP₀_le : P₀ ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom)
    {g : MvPolynomial (Fin n) ℂ} (hgP₀ : g ∉ P₀) (hgx : aeval x g = 0) :
    ∃ Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] PowerSeries ℂ,
      (∀ p ∈ P₀, Φ p = 0) ∧ (∀ i, PowerSeries.constantCoeff (Φ (X i)) = x i) ∧ Φ g ≠ 0 := by
  let A := MvPolynomial (Fin n) ℂ ⧸ P₀
  let πA : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ P₀
  let evA : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P₀ (aeval x) fun p hp => hP₀_le hp
  let mA : Ideal A := RingHom.ker evA.toRingHom
  have hmA_max : mA.IsMaximal := RingHom.ker_isMaximal_of_surjective evA.toRingHom
    fun c => ⟨algebraMap ℂ A c, by simp [evA]⟩
  let gA : A := πA g
  have hgA_ne : gA ≠ 0 := fun h => hgP₀ ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  have hgA_mem : gA ∈ mA := by simp only [mA, AlgHom.toRingHom_eq_coe, RingHom.mem_ker, RingHom.coe_coe, gA, πA, evA]; exact hgx
  have hfinA : Algebra.FiniteType ℂ A := Algebra.FiniteType.of_surjective πA Ideal.Quotient.mk_surjective
  obtain ⟨s, ι₀, hι₀_inj, hι₀_int⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let shift : MvPolynomial (Fin s) ℂ ≃ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
    AlgEquiv.ofAlgHom (aeval fun i => X i - C (evA (ι₀ (X i)))) (aeval fun i => X i + C (evA (ι₀ (X i))))
      (by ext i; simp) (by ext i; simp)
  let ι : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A := ι₀.comp shift.toAlgHom
  have hι_inj : Function.Injective ι := hι₀_inj.comp shift.injective
  have hι_int : ι.IsIntegral :=
    (RingHom.isIntegral_of_surjective _ shift.surjective).trans _ _ hι₀_int
  have hs_pos : 0 < s := by
    by_contra hs0; have hs_eq : s = 0 := by omega
    subst hs_eq
    letI : Algebra (MvPolynomial (Fin 0) ℂ) A := ι.toAlgebra
    have : FaithfulSMul (MvPolynomial (Fin 0) ℂ) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hι_inj
    have : Algebra.IsIntegral (MvPolynomial (Fin 0) ℂ) A := ⟨hι_int⟩
    have hfieldR : IsField (MvPolynomial (Fin 0) ℂ) :=
      (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toMulEquiv.isField (Field.toIsField ℂ)
    have hfieldA : IsField A := (Algebra.IsIntegral.isField_iff_isField hι_inj).mp hfieldR
    obtain ⟨y, hy⟩ := hfieldA.mul_inv_cancel hgA_ne
    exact hmA_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hgA_mem ⟨⟨gA, y, hy, (mul_comm y gA).trans hy⟩, rfl⟩)
  have hι_ev0 : ∀ r : MvPolynomial (Fin s) ℂ, evA (ι r) = eval 0 r :=
    AlgHom.congr_fun (show evA.comp ι = aeval (0 : Fin s → ℂ) by ext i; simp [ι, shift])
  letI : Algebra (MvPolynomial (Fin s) ℂ) A := ι.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hι_inj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A := ⟨hι_int⟩
  obtain ⟨b₀, hb₀_ne, hb₀_dvd⟩ := exists_const_mul_dvd hgA_ne (hι_int gA)
  have hprod_ne : (X ⟨0, hs_pos⟩ : MvPolynomial (Fin s) ℂ) * b₀ ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero _) hb₀_ne
  obtain ⟨c, hc⟩ : ∃ c : Fin s → ℂ, eval c ((X ⟨0, hs_pos⟩ : MvPolynomial (Fin s) ℂ) * b₀) ≠ 0 := by
    by_contra! hc
    exact hprod_ne (funext_set (fun _ => Set.univ) (fun _ => Set.infinite_univ)
      fun c _ => by rw [map_zero]; exact hc c)
  rw [map_mul, eval_X] at hc
  let σ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] Polynomial ℂ := aeval fun i => c i • Polynomial.X
  have hσ_surj : Function.Surjective σ := by
    intro p; refine ⟨p.aeval ((c ⟨0, hs_pos⟩)⁻¹ • X ⟨0, hs_pos⟩), ?_⟩
    have hX : σ ((c ⟨0, hs_pos⟩)⁻¹ • X ⟨0, hs_pos⟩) = Polynomial.X := by
      simp only [σ, map_smul, aeval_X, smul_smul, inv_mul_cancel₀ (left_ne_zero_of_mul hc), one_smul]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial m a => simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, hX,
        Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
  have hσ_b₀ : σ b₀ ≠ 0 := by
    intro h0; have h1 := congrArg (fun p : Polynomial ℂ => p.eval 1) h0
    have hev : ∀ r, (σ r).eval 1 = eval c r :=
      AlgHom.congr_fun (show (Polynomial.aeval (1 : ℂ)).comp σ = aeval c by ext i; simp [σ])
    rw [hev, Polynomial.eval_zero] at h1; exact right_ne_zero_of_mul hc h1
  let p₁ : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker σ.toRingHom
  have : p₁.IsPrime := RingHom.ker_isPrime _
  have hp₁_le : p₁ ≤ mA.under (MvPolynomial (Fin s) ℂ) := by
    intro r hr; change evA (ι r) = 0; rw [hι_ev0]
    have h0 : (σ r).eval 0 = 0 := by have hr0 : σ r = 0 := hr; rw [hr0, Polynomial.eval_zero]
    have hev0 : ∀ q, (σ q).eval 0 = eval 0 q :=
      AlgHom.congr_fun (show (Polynomial.aeval (0 : ℂ)).comp σ = aeval (0 : Fin s → ℂ) by ext i; simp [σ])
    rwa [hev0] at h0
  have : mA.IsPrime := hmA_max.isPrime
  obtain ⟨Qid, hQid_le, hQid_prime, hQid_over⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le mA (q := mA.under (MvPolynomial (Fin s) ℂ)) hp₁_le
  have hgA_not_Qid : gA ∉ Qid := by
    intro hgQ; obtain ⟨u, hu⟩ := hb₀_dvd
    have hb₀_mem : b₀ ∈ Qid.under (MvPolynomial (Fin s) ℂ) := by
      change ι b₀ ∈ Qid; change ι b₀ = gA * u at hu; rw [hu]; exact Qid.mul_mem_right u hgQ
    rw [← hQid_over.over] at hb₀_mem; exact hσ_b₀ (RingHom.mem_ker.mp hb₀_mem)
  let B := A ⧸ Qid; let πB : A →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ Qid
  let evB : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ Qid evA fun a ha => hQid_le ha
  let σeq := Ideal.quotientKerAlgEquivOfSurjective hσ_surj
  let j_quot : (MvPolynomial (Fin s) ℂ ⧸ p₁) →ₐ[ℂ] B :=
    Ideal.Quotient.liftₐ p₁ (πB.comp ι) fun r hr => by
      have hr' : r ∈ Qid.under (MvPolynomial (Fin s) ℂ) := hQid_over.over.symm ▸ hr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hr')
  let j : Polynomial ℂ →ₐ[ℂ] B := j_quot.comp σeq.symm.toAlgHom
  have hj_inj : Function.Injective j := by
    change Function.Injective (⇑j_quot ∘ ⇑σeq.symm)
    refine Function.Injective.comp ?_ σeq.symm.injective
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro q hq; refine Quotient.inductionOn q (fun r => ?_) hq; intro hqr
    change Ideal.Quotient.mk Qid (ι r) = 0 at hqr; rw [Ideal.Quotient.eq_zero_iff_mem] at hqr
    have hr : r ∈ p₁ := hQid_over.over ▸ (hqr : r ∈ Qid.under (MvPolynomial (Fin s) ℂ))
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hj_int : j.IsIntegral := by
    have hj_quot_int : j_quot.IsIntegral := fun b => Quotient.inductionOn b fun a => by
      obtain ⟨P, hP_mon, hP_ev⟩ := hι_int a
      refine ⟨P.map (Ideal.Quotient.mk p₁), hP_mon.map _, ?_⟩
      have hcomp : j_quot.toRingHom.comp (Ideal.Quotient.mk p₁) = πB.toRingHom.comp ι.toRingHom :=
        RingHom.ext fun _ => rfl
      rw [Polynomial.eval₂_map, hcomp]
      change Polynomial.eval₂ (πB.toRingHom.comp ι.toRingHom) (πB.toRingHom a) P = 0
      rw [← Polynomial.hom_eval₂ P ι.toRingHom πB.toRingHom a, hP_ev, map_zero]
    exact (RingHom.isIntegral_of_surjective _ σeq.symm.surjective).trans _ _ hj_quot_int
  have hfinB : Algebra.FiniteType ℂ B := hfinA.of_surjective πB Ideal.Quotient.mk_surjective
  have hmodFin : @Module.Finite (Polynomial ℂ) B _ _ j.toAlgebra.toModule := by
    letI : Algebra (Polynomial ℂ) B := j.toAlgebra
    have : IsScalarTower ℂ (Polynomial ℂ) B := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    exact hj_int.to_finite (hfinB.of_restrictScalars_finiteType ℂ (Polynomial ℂ) B)
  obtain ⟨ΦB, hΦB_inj, hΦB_res⟩ := exists_curve_in_domain_of_poly evB j hj_inj hj_int hmodFin
  refine ⟨ΦB.comp (πB.comp πA), ?_, ?_, ?_⟩
  · intro p hp; have hp0 : πA p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    simp only [AlgHom.coe_comp, Function.comp_apply, hp0, map_zero]
  · intro i; have hconst := RingHom.congr_fun hΦB_res (πB (πA (X i)))
    change PowerSeries.constantCoeff ((ΦB.comp (πB.comp πA)) (X i)) = evB (πB (πA (X i))) at hconst
    rw [hconst]; exact aeval_X x i
  · intro h0; have h1 : πB (πA g) = 0 := hΦB_inj (h0.trans (map_zero _).symm)
    exact hgA_not_Qid ((Ideal.Quotient.eq_zero_iff_mem).mp h1)

end OMA.P_mo_371184

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_371184.main := by
  intro n X ⟨I, J, hX⟩ x hx_cl hx_not
  obtain ⟨P₀, hP₀_min, hP₀_le, g, hgJ, hgP₀⟩ :=
    OMA.P_mo_371184.exists_minimalPrime_notMem_of_locallyClosed hX hx_cl
  have hy_J : ∀ y ∈ zeroLocus ℂ (vanishingIdeal ℂ X) \ X, aeval y g = 0 := by
    intro y hy
    have hyI : y ∈ zeroLocus ℂ I := zeroLocus_anti_mono
      ((le_vanishingIdeal_zeroLocus I).trans (vanishingIdeal_anti_mono (hX ▸ Set.sdiff_subset))) hy.1
    by_contra hyg; apply hy.2; rw [hX]; exact ⟨hyI, fun hyJ => hyg (hyJ g hgJ)⟩
  have hP₀_prime : P₀.IsPrime := hP₀_min.1.1
  obtain ⟨Φ, hΦ_P₀, hΦ_const, hΦ_g⟩ :=
    OMA.P_mo_371184.exists_curve_in_domain P₀ x hP₀_le hgP₀ (hy_J x ⟨hx_cl, hx_not⟩)
  let f : Fin n → PowerSeries ℂ := fun i => Φ (MvPolynomial.X i)
  have hΦ_eq : Φ = aeval f := by ext i; simp [f]
  refine ⟨f, fun p hp => hΦ_eq ▸ hΦ_P₀ p (hP₀_min.1.2 hp), hΦ_const, g,
    fun y hy => by simpa using hy_J y hy, hΦ_eq ▸ hΦ_g⟩
