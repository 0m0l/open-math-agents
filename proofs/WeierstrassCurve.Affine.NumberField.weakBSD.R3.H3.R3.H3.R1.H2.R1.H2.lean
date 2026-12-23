import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1
import Mathlib

/-!
Finite abscissa of absolute convergence for elliptic curve L-series over number fields.

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H2`: for every
number field `K` and elliptic curve `E` over `K`, the L-series of `E` has finite abscissa of
absolute convergence (in fact at most `5`).

* `local_bound`: the crude point count `|W(F)| ≤ |F| ^ 2 + 1` (via `nonsingularPointEquiv`) gives
  `|a|, |b| ≤ q ^ 2` for the local polynomial `1 - a X + b X ^ 2`, hence `|c_r| ≤ (2 q ^ 2) ^ r` for
  the inverse power series, and the weighted local sum `∑ |λ(m)| / m ^ 4` is at most `exp (4 / q ^ 2)`.
* `conv`, `prod_le`: the weighted finite sums are submultiplicative under Dirichlet convolution.
* `card_res`: the residue field of the completion at `v` has `absNorm v` elements.
* `card_le`, `sum_le`: at most `[K : ℚ]` places share a norm, so `∑ 4 / N(v) ^ 2` is uniformly bounded.
* `OMA.solution`: Euler-product convergence (`tendsTo_eulerProduct_ofPowerSeries`, Northcott for
  `absNorm`) gives `|a_n| ≤ C n ^ 4`, hence abscissa `≤ 5 < ⊤`.
-/

open Polynomial in
theorem local_bound (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) {q : ℕ}
    (hq : Nat.card (IsLocalRing.ResidueField R) = q) (h1 : 1 < q) (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, |(W.localEulerFactor R m : ℝ)| / m ^ 4 ≤ Real.exp (4 / q ^ 2) := by
  classical
  have := Nat.finite_of_card_ne_zero (by omega : Nat.card (IsLocalRing.ResidueField R) ≠ 0)
  obtain ⟨a, b, ha, hb, hP⟩ : ∃ a b : ℤ, |a| ≤ q ^ 2 ∧ |b| ≤ q ^ 2 ∧
      W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
    have := Nat.card_le_card_of_injective _ ((Option.map_injective Subtype.val_injective).comp
      ((W.minimal R).reduction R).toAffine.nonsingularPointEquiv.injective)
    rw [Finite.card_option, Nat.card_prod, hq] at this
    simp only [WeierstrassCurve.localPolynomial, hq]
    split_ifs
    · exact ⟨_, _, abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩, rfl⟩
    · exact ⟨1, 0, by simp; nlinarith, by simp, by simp⟩
    · exact ⟨-1, 0, by simp; nlinarith, by simp, by simp [sub_neg_eq_add]⟩
    · exact ⟨0, 0, by simp, by simp, by simp⟩
  have hS : (↑(W.localPolynomial R) : PowerSeries ℤ) * W.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp [hP])
  rw [hP] at hS
  push_cast at hS
  generalize e : W.localPowerSeries R = S at hS
  have hc : ∀ r, |PowerSeries.coeff r S| ≤ (2 * q ^ 2) ^ r ∧
      |PowerSeries.coeff (r + 1) S| ≤ (2 * q ^ 2) ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hS
      have h1 := congrArg (PowerSeries.coeff 1) hS
      simp [-eq_intCast, sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul'] at h0 h1
      simp [h0, sub_eq_zero] at h1 ⊢
      rw [h1]
      linarith [abs_nonneg a]
    | succ r ih =>
      have := congrArg (PowerSeries.coeff (r + 2)) hS
      simp [-eq_intCast, sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul'] at this
      refine ⟨ih.2, ?_⟩
      rw [show PowerSeries.coeff (r + 1 + 1) S = a * PowerSeries.coeff (r + 1) S - b * PowerSeries.coeff r S by linarith]
      calc _ ≤ |a| * |PowerSeries.coeff (r + 1) S| + |b| * |PowerSeries.coeff r S| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ q ^ 2 * (2 * q ^ 2) ^ (r + 1) + q ^ 2 * (2 * q ^ 2) ^ r :=
            add_le_add (mul_le_mul ha ih.2 (abs_nonneg _) (by positivity))
              (mul_le_mul hb ih.1 (abs_nonneg _) (by positivity))
        _ ≤ (2 * q ^ 2) ^ (r + 1 + 1) := by
            nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith : (1:ℤ) ≤ 2 * q ^ 2)
              (r.le_add_right 1)) (by positivity : (0:ℤ) ≤ q ^ 2), pow_succ (2 * (q:ℤ) ^ 2) (r + 1)]
  have hq2 : (2:ℝ) / q ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2:ℝ) ≤ q := by exact_mod_cast h1
    nlinarith
  have hy0 : (0:ℝ) ≤ 2 / q ^ 2 := by positivity
  rw [← Finset.sum_preimage (q ^ ·) _ (Nat.pow_right_injective h1).injOn _ fun m _ hm ↦ by
    simp [WeierstrassCurve.localEulerFactor, hq, ArithmeticFunction.ofPowerSeries_apply h1,
      Function.extend_apply' _ _ _ hm]]
  calc _ ≤ ∑ r ∈ _, ((2:ℝ) / q ^ 2) ^ r := Finset.sum_le_sum fun r _ ↦ ?_
    _ ≤ (1 - 2 / (q : ℝ) ^ 2)⁻¹ := (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
        (summable_geometric_of_lt_one hy0 (by linarith))).trans_eq (tsum_geometric_of_lt_one hy0 (by linarith))
    _ ≤ 1 + 2 * (2 / (q : ℝ) ^ 2) := by
      generalize (2:ℝ) / q ^ 2 = y at hy0 hq2 ⊢
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    _ ≤ _ := (Real.add_one_le_exp _).trans_eq' (by ring)
  rw [WeierstrassCurve.localEulerFactor, hq, ArithmeticFunction.ofPowerSeries_apply_pow h1, e,
    div_le_iff₀ (by positivity)]
  calc |((PowerSeries.coeff r S : ℤ) : ℝ)| ≤ (2 * (q : ℝ) ^ 2) ^ r := by
        exact_mod_cast (hc r).1
    _ = _ := by
      rw [Nat.cast_pow, ← pow_mul, mul_comm r 4, pow_mul, ← mul_pow]
      congr 1
      field_simp

theorem conv (f g : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, |((f * g) n : ℝ)| / n ^ 4 ≤
      (∑ n ∈ Finset.Ioc 0 N, |(f n : ℝ)| / n ^ 4) * ∑ n ∈ Finset.Ioc 0 N, |(g n : ℝ)| / n ^ 4 := by
  let F : ArithmeticFunction ℝ := ⟨fun n ↦ |(f n : ℝ)| / n ^ 4, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun n ↦ |(g n : ℝ)| / n ^ 4, by simp⟩
  calc _ ≤ ∑ n ∈ Finset.Ioc 0 N, (F * G) n := Finset.sum_le_sum fun n _ ↦ ?_
    _ ≤ _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by dsimp [F, G]; positivity
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Int.cast_sum]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← (Nat.mem_divisorsAntidiagonal.1 hp).1]
  simp [F, G, abs_mul, mul_pow]
  ring

theorem prod_le {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, |((∏ i ∈ s, f i) n : ℝ)| / n ^ 4 ≤
      ∏ i ∈ s, ∑ n ∈ Finset.Ioc 0 N, |(f i n : ℝ)| / n ^ 4 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ArithmeticFunction.one_apply, apply_ite, ite_div]
    split_ifs <;> simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (conv _ _ N).trans (by gcongr)

section
open NumberField IsDedekindDomain Ideal
variable {K : Type*} [Field K] [NumberField K]

theorem card_res (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = absNorm v.asIdeal := by
  let φ := (IsLocalRing.residue _).comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hm (y : v.adicCompletionIntegers K) : IsLocalRing.residue _ y = 0 ↔ Valued.v y.1 < 1 :=
    (IsLocalRing.residue_eq_zero_iff y).trans (Valuation.mem_maximalIdeal_iff _ _)
  have hv := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := K) v
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K), ← hv]
    exact hm _
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).exists_mem_open
      ((Valued.isOpen_ball _ 1).preimage (continuous_sub_right z.1)) ⟨z, by simp⟩
    simp at hx
    have h1 := (hv x).symm.trans_le (sub_add_cancel (algebraMap K (v.adicCompletion K) x) z.1 ▸
      Valued.v.map_add_le hx.le z.2)
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj v.asIdeal.primeCompl
      (⟨x, by rwa [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]⟩ :
        v.valuationSubringAtPrime K)
    obtain ⟨t, i, hi, e⟩ := v.isMaximal.exists_inv s.2
    refine ⟨a * t, sub_eq_zero.1 ?_⟩
    rw [RingHom.comp_apply, ← map_sub, hm]
    have has' : x * algebraMap (𝓞 K) K s = algebraMap (𝓞 K) K a := congrArg Subtype.val has
    have e' := congrArg (algebraMap (𝓞 K) K) e
    simp at e'
    have : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K i) := by
      rw [map_mul]; linear_combination x * e' - algebraMap (𝓞 K) K t * has'
    have h2 : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) < 1 := by
      refine (hv (algebraMap (𝓞 K) K (a * t) - x)).trans_lt ?_
      rw [this, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_left' h1).trans_lt ((HeightOneSpectrum.valuation_lt_one_iff_mem v i).2 hi)
    have := Valued.v.map_add_lt h2 hx
    rw [map_sub, sub_add_sub_cancel] at this
    exact this
  rw [← Nat.card_congr ((quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)).toEquiv, ← Submodule.cardQuot_apply, ← absNorm_apply]

theorem card_le (k : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) (h : ∀ v ∈ S, absNorm v.asIdeal = k) :
    S.card ≤ Module.finrank ℤ (𝓞 K) := by
  obtain rfl | ⟨w, hw⟩ := S.eq_empty_or_nonempty
  · simp
  have := map_dvd absNorm (Finset.prod_dvd_of_coprime (s := HeightOneSpectrum.asIdeal)
    (z := span {(k : 𝓞 K)}) (fun v _ w _ hvw ↦ isCoprime_iff_sup_eq.2
      (v.isMaximal.coprime_of_ne w.isMaximal (mt HeightOneSpectrum.ext hvw)))
    fun v hv ↦ dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 (h v hv ▸ absNorm_mem _)))
  rw [map_prod, absNorm_span_natCast, Finset.prod_congr rfl h, Finset.prod_const] at this
  exact (Nat.pow_dvd_pow_iff_le_right (h w hw ▸ HeightOneSpectrum.one_lt_absNorm w)).1 this

theorem sum_le (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, (4:ℝ) / absNorm v.asIdeal ^ 2 ≤ Module.finrank ℤ (𝓞 K) * ∑' n : ℕ, (4:ℝ) / n ^ 2 := by
  classical
  rw [Finset.sum_comp (s := s) (fun n : ℕ ↦ (4:ℝ) / n ^ 2) fun v ↦ absNorm v.asIdeal]
  refine (Finset.sum_le_sum fun k _ ↦ nsmul_le_nsmul_left (by positivity)
    (card_le k _ fun v hv ↦ (Finset.mem_filter.1 hv).2)).trans ?_
  rw [← Finset.smul_sum, nsmul_eq_mul]
  gcongr
  exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
    (by simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 4)


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H2 := by
  intro K _ _ _ E _
  have hN : Northcott fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
    simp_rw [card_res]; infer_instance
  refine (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 4)
    ⟨Real.exp (Module.finrank ℤ (𝓞 K) * ∑' n : ℕ, (4:ℝ) / n ^ 2),
      fun n hn ↦ ?_⟩).trans_lt (by exact_mod_cast EReal.coe_lt_top (4 + 1))
  obtain ⟨s, hs⟩ := ((Finset.Ioc 0 n).eventually_all.2 fun m _ ↦
    ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries _
      (fun v ↦ (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      (fun v ↦ by simp [WeierstrassCurve.localPowerSeries]) m (hq := hN)).exists
  have h1n : n ∈ Finset.Ioc 0 n := by simp; omega
  rw [Complex.norm_intCast, show E.LFunction n = _ from (hs n h1n).symm, Real.rpow_ofNat,
    ← div_le_iff₀ (by positivity)]
  refine (Finset.single_le_sum (fun m _ ↦ by positivity) h1n).trans ((prod_le s _ n).trans ?_)
  refine (Finset.prod_le_prod (fun _ _ ↦ by positivity)
    fun v _ ↦ local_bound _ _ (card_res v) (HeightOneSpectrum.one_lt_absNorm v) n).trans ?_
  rw [← Real.exp_sum]
  exact Real.exp_le_exp.2 (sum_le s)

end
