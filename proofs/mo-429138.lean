import OMAStatements.S_mo_429138

open scoped BigOperators
open ArithmeticFunction Finset

namespace OMA.P_mo_429138

open OMA.S_mo_429138

private lemma productValue_one_le {r : ℕ → ℝ} (hr : ∀ k, 1 < r k) (n : ℕ) :
    1 ≤ productValue r n := by
  classical
  change 1 ≤ ∏ p ∈ n.factorization.support, r (Nat.count Nat.Prime p) ^ n.factorization p
  exact Finset.one_le_prod fun p _ ↦ one_le_pow₀ (hr (Nat.count Nat.Prime p)).le

private noncomputable def seriesTerm (r : ℕ → ℝ) (hr : ∀ k, 1 < r k) (s : ℂ) :
    ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (productValue r n : ℂ) ^ (-s)
  map_zero' := if_pos rfl
  map_one' := by simp [productValue]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have hprod : productValue r (m * n) = productValue r m * productValue r n := by
      simp only [productValue, Nat.factorization_mul hm hn]
      exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    simp only [if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn), hprod, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg
      (zero_le_one.trans (productValue_one_le hr m))
      (zero_le_one.trans (productValue_one_le hr n)) _

private lemma seriesTerm_posArg {r : ℕ → ℝ} (hr : ∀ k, 1 < r k) (s : ℂ)
    {n : ℕ} (hn : n ≠ 0) :
    seriesTerm r hr s n = (productValue r n : ℂ) ^ (-s) :=
  if_neg hn

private lemma seriesTerm_prime {r : ℕ → ℝ} (hr : ∀ k, 1 < r k) (s : ℂ) (p : Nat.Primes) :
    seriesTerm r hr s p = (r (Nat.count Nat.Prime p) : ℂ) ^ (-s) := by
  have hp : Nat.Prime (p : ℕ) := p.prop
  have hfac : (p : ℕ).factorization = Finsupp.single (p : ℕ) 1 := by
    simpa only [pow_one] using hp.factorization_pow (k := 1)
  rw [seriesTerm_posArg hr s hp.ne_zero, productValue, hfac, Finsupp.prod_single_index] <;> simp

private noncomputable def primeEnum : ℕ ≃ Nat.Primes where
  toFun k := ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩
  invFun p := Nat.count Nat.Prime p
  left_inv := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime
  right_inv p := Subtype.ext (Nat.nth_count p.prop)

private lemma multipliable_inv_one_sub {ι : Type} {q : ι → ℝ}
    (hq : ∀ i, q i < 1) (hSum : Summable fun i ↦ ‖q i‖) :
    Multipliable (fun i ↦ (1 - q i)⁻¹) := by
  have hNorm : Summable fun i ↦ ‖-q i‖ := by simpa only [norm_neg] using hSum
  have hm : Multipliable (fun i ↦ 1 - q i) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hNorm
  have hne (i : ι) : 1 + -q i ≠ 0 := by linarith [hq i]
  have hn : (∏' i, (1 - q i)) ≠ 0 := by
    simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hne hNorm
  exact (hm.hasProd.inv₀ hn).multipliable

private lemma summable_norm_of_prime {f : ℕ →*₀ ℂ}
    (hq : ∀ p : Nat.Primes, ‖f p‖ < 1)
    (hSum : Summable fun p : Nat.Primes ↦ ‖f p‖) :
    Summable (fun n : ℕ ↦ ‖f n‖) := by
  classical
  let g : ℕ →* ℝ := ((normHom : ℂ →*₀ ℝ).comp f).toMonoidHom
  have hg (n : ℕ) : g n = ‖f n‖ := rfl
  have hm := multipliable_inv_one_sub hq (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hSum)
  refine summable_of_sum_le (c := ∏' p : Nat.Primes, (1 - ‖f p‖)⁻¹)
    (fun n ↦ norm_nonneg _) fun t ↦ ?_
  let u := t.biUnion Nat.primeFactors
  have hmem (n : ℕ) (h : n ∈ t.erase 0) : n ∈ Nat.factoredNumbers u := by
    obtain ⟨hn, ht⟩ := mem_erase.mp h
    apply Nat.mem_factoredNumbers_of_primeFactors_subset hn
    exact fun p hp ↦ mem_biUnion.mpr ⟨n, ht, hp⟩
  let v : Finset (Nat.factoredNumbers u) := (t.erase 0).attach.map
    ⟨fun (n : {n // n ∈ t.erase 0}) ↦ ⟨n.1, hmem n.1 n.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun n : Nat.factoredNumbers u ↦ n.1) h)⟩
  have hgeo := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := g) (fun {p} hp ↦ by simpa [hg, Real.norm_of_nonneg (norm_nonneg _)] using hq ⟨p, hp⟩) u
  have hv : (∑ n ∈ v, g n) = ∑ n ∈ t, ‖f n‖ := by
    dsimp only [v]
    rw [sum_map]
    change (∑ n ∈ (t.erase 0).attach, ‖f n.1‖) = _
    rw [sum_attach (t.erase 0) (fun n : ℕ ↦ ‖f n‖)]
    by_cases ht : 0 ∈ t
    · rw [sum_erase_eq_sub ht, _root_.map_zero f, norm_zero, sub_zero]
    · rw [erase_eq_of_notMem ht]
  let w : Finset Nat.Primes := (u.filter Nat.Prime).attach.map
    ⟨fun (p : {p // p ∈ u.filter Nat.Prime}) ↦ ⟨p.1, (mem_filter.mp p.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩
  have hw : (∏ p ∈ w, (1 - ‖f p‖)⁻¹) = ∏ p ∈ u with p.Prime, (1 - g p)⁻¹ := by
    dsimp only [w]
    rw [prod_map]
    change (∏ p ∈ (u.filter Nat.Prime).attach, (1 - ‖f p.1‖)⁻¹) = _
    simpa only [hg] using prod_attach (u.filter Nat.Prime) (fun p : ℕ ↦ (1 - ‖f p‖)⁻¹)
  rw [← hv]
  calc
    _ ≤ ∑' n : Nat.factoredNumbers u, g n :=
      hgeo.2.summable.sum_le_tsum v (fun n _ ↦ hg n ▸ norm_nonneg _)
    _ = ∏ p ∈ w, (1 - ‖f p‖)⁻¹ := hgeo.2.tsum_eq.trans hw.symm
    _ ≤ _ := by
      have hlim := hm.hasProd
      rw [HasProd, SummationFilter.unconditional] at hlim
      refine ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨w, fun w' hww' ↦ ?_⟩)
      have hOne (p : Nat.Primes) : 1 ≤ (1 - ‖f p‖)⁻¹ :=
        (one_le_inv₀ (sub_pos.mpr (hq p))).mpr (sub_le_self _ (norm_nonneg _))
      exact Finset.prod_le_prod_of_subset_of_one_le hww'
        (fun p _ ↦ zero_le_one.trans (hOne p)) (fun p _ _ ↦ hOne p)

private lemma moebius_prime_series (f : ℕ →*₀ ℂ) (p : Nat.Primes) :
    (∑' e : ℕ, (moebius ((p : ℕ) ^ e) : ℂ) * f ((p : ℕ) ^ e)) = 1 - f p := by
  rw [tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ, moebius_apply_prime p.prop, sub_eq_add_neg]
  · intro n hn
    have hn' : 2 ≤ n := Nat.le_of_not_gt (fun h ↦ hn (mem_range.mpr h))
    simp [moebius_apply_prime_pow p.prop (by omega : n ≠ 0), show n ≠ 1 by omega]

private lemma moebius_norm_summable {f : ℕ →*₀ ℂ} (hf : Summable fun n ↦ ‖f n‖) :
    Summable (fun n ↦ ‖(moebius n : ℂ) * f n‖) := by
  refine hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one (n := n)

private lemma tsum_posNat {f : ℕ → ℂ} (hf : Summable f) (h0 : f 0 = 0) :
    (∑' n : ℕ+, f n) = ∑' n : ℕ, f n := by
  rw [tsum_pnat_eq_tsum_succ, hf.tsum_eq_zero_add, h0, zero_add]

end OMA.P_mo_429138

open OMA.S_mo_429138 OMA.P_mo_429138 in
theorem OMA.solution : type_of% @OMA.S_mo_429138.main := by
  intro r hr hrMono hrInf hUnique c hc hDecay s hs
  let f := seriesTerm r hr s
  let e : ℕ+ ≃ productSet r := Equiv.ofInjective _ hUnique
  let q : ℕ → ℂ := fun k ↦ (r k : ℂ) ^ (-s)
  let g : ℕ → ℂ := fun n ↦ (moebius n : ℂ) * f n
  have hNorm (k : ℕ) : ‖q k‖ = r k ^ (-s.re) := by
    rw [show q k = (r k : ℂ) ^ (-s) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (hr k)), Complex.neg_re]
  have hqSmall (k : ℕ) : ‖q k‖ < 1 := by
    rw [hNorm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (hr k) (neg_neg_of_pos (hc.trans_lt hs))
  have hqSum : Summable (fun k ↦ ‖q k‖) := by
    refine hDecay.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [hNorm]
    exact Real.rpow_le_rpow_of_exponent_le (hr k).le (neg_le_neg hs.le)
  have hprime (p : Nat.Primes) : f p = q (primeEnum.symm p) := seriesTerm_prime hr s p
  have hfSum : Summable (fun n ↦ ‖f n‖) := by
    refine summable_norm_of_prime (fun p ↦ by rw [hprime]; exact hqSmall _) ?_
    simpa only [Function.comp_def, hprime] using primeEnum.symm.summable_iff.mpr hqSum
  have hgSum : Summable (fun n ↦ ‖g n‖) := moebius_norm_summable hfSum
  have he (n : ℕ+) : ((e n : ℝ) : ℂ) ^ (-s) = f n :=
    (seriesTerm_posArg hr s n.prop.ne').symm
  have heg (n : ℕ+) :
      (productMoebius r hUnique (e n) : ℂ) * ((e n : ℝ) : ℂ) ^ (-s) = g n := by
    rw [he]
    simp only [productMoebius, show (Equiv.ofInjective _ hUnique).symm (e n) = n from
      e.symm_apply_apply n, g]
  have hfProd := EulerProduct.eulerProduct_completely_multiplicative_hasProd hfSum
  have hgProd : HasProd (fun p : Nat.Primes ↦ 1 - f p) (∑' n : ℕ, g n) := by
    refine (EulerProduct.eulerProduct_hasProd (f := g) ?_ ?_ hgSum ?_).congr_fun ?_
    · simp [g]
    · intro m n hmn
      simp only [g, isMultiplicative_moebius.2 hmn, Int.cast_mul, map_mul]
      ring
    · simp [g]
    · exact fun p ↦ (moebius_prime_series f p).symm
  have hp (k : ℕ) : f (primeEnum k) = q k := by
    rw [hprime, primeEnum.symm_apply_apply]
  have hz : (∑' a : productSet r, (a.1 : ℂ) ^ (-s)) = ∑' n : ℕ, f n := calc
    _ = ∑' n : ℕ+, f n := by rw [← e.tsum_eq]; simp only [he]
    _ = _ := tsum_posNat hfSum.of_norm (map_zero f)
  have hm : (∑' a : productSet r, (productMoebius r hUnique a : ℂ) *
      (a.1 : ℂ) ^ (-s)) = ∑' n : ℕ, g n := calc
    _ = ∑' n : ℕ+, g n := by rw [← e.tsum_eq]; simp only [heg]
    _ = _ := tsum_posNat hgSum.of_norm (by simp [g])
  have hmul : (∑' n : ℕ, f n) * (∑' n : ℕ, g n) = 1 := by
    have h := hfProd.mul hgProd
    have hOne : HasProd (fun _ : Nat.Primes ↦ (1 : ℂ))
        ((∑' n : ℕ, f n) * (∑' n : ℕ, g n)) := by
      refine h.congr_fun fun p ↦ ?_
      have hn : 1 - f p ≠ 0 := by
        intro hzero
        have hEq := sub_eq_zero.mp hzero
        have hlt := hqSmall (primeEnum.symm p)
        rw [← hprime, ← hEq, norm_one] at hlt
        exact (lt_irrefl _ hlt)
      exact (inv_mul_cancel₀ hn).symm
    exact hOne.unique hasProd_one
  have hzNe : (∑' n : ℕ, f n) ≠ 0 := fun h ↦ by simp [h] at hmul
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply e.summable_iff.mp
    simpa only [Function.comp_def, he] using hfSum.comp_injective (fun x y h ↦ Subtype.ext h :
      Function.Injective (fun n : ℕ+ ↦ (n : ℕ)))
  · apply e.summable_iff.mp
    simpa only [Function.comp_def, heg] using hgSum.comp_injective (fun x y h ↦ Subtype.ext h :
      Function.Injective (fun n : ℕ+ ↦ (n : ℕ)))
  · rw [hz]
    change HasProd (fun k ↦ (1 - q k)⁻¹) _
    simpa only [Function.comp_def, hp] using primeEnum.hasProd_iff.mpr hfProd
  · rw [hm]
    change HasProd (fun k ↦ 1 - q k) _
    simpa only [Function.comp_def, hp] using primeEnum.hasProd_iff.mpr hgProd
  · rw [hz]
    exact hzNe
  · rw [hz, hm]
    calc
      _ = (∑' n : ℕ, f n)⁻¹ * ((∑' n : ℕ, f n) * (∑' n : ℕ, g n)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hzNe, one_mul]
      _ = _ := by rw [hmul, mul_one]
