import FormalConjectures.ErdosProblems.«1064»

/-!
# Erdős Problem 1064

A sieve makes each fixed prime divide almost all totients. Two cutoffs control
the contribution of large prime factors and keep the totient ratio away from zero.
-/

open Filter Finset
open scoped Classical Nat Topology

namespace OMA1064

private noncomputable def count (S : Set ℕ) (N : ℕ) : ℕ :=
  ((range N).filter (· ∈ S)).card

private noncomputable def freq (S : Set ℕ) (N : ℕ) : ℝ := (count S N : ℝ) / N

private lemma density_iff {S : Set ℕ} {d : ℝ} :
    S.HasDensity d ↔ Tendsto (freq S) atTop (𝓝 d) := by
  have h (N : ℕ) : S ∩ Set.Iio N = ↑((range N).filter (· ∈ S)) := by
    ext n
    simp [and_comm]
  unfold freq count
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, h,
    Set.ncard_coe_finset, Nat.ncard_Iio]

private lemma freq_mono {S T : Set ℕ} (h : S ⊆ T) (N : ℕ) : freq S N ≤ freq T N := by
  have hc : count S N ≤ count T N :=
    card_le_card fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, h (mem_filter.mp hn).2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private lemma freq_union (S T : Set ℕ) (N : ℕ) : freq (S ∪ T) N ≤ freq S N + freq T N := by
  have h : count (S ∪ T) N ≤ count S N + count T N := by
    unfold count
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro n hn
    simp only [mem_filter, Set.mem_union, mem_union] at hn ⊢
    tauto
  unfold freq
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private def UpperBound (S : Set ℕ) (d : ℝ) : Prop := ∀ᶠ N in atTop, freq S N ≤ d

private lemma UpperBound.mono {S T : Set ℕ} {d : ℝ} (h : UpperBound T d) (hST : S ⊆ T) :
    UpperBound S d := Eventually.mono h fun N hN => (freq_mono hST N).trans hN

private lemma UpperBound.union {S T : Set ℕ} {a b : ℝ}
    (hS : UpperBound S a) (hT : UpperBound T b) : UpperBound (S ∪ T) (a + b) :=
  (hS.and hT).mono fun N h => (freq_union S T N).trans (add_le_add h.1 h.2)

private lemma density_zero {S : Set ℕ} :
    S.HasDensity 0 ↔ ∀ ε > 0, UpperBound S ε := by
  rw [density_iff, tendsto_order]
  refine ⟨fun h ε hε => (h.2 ε hε).mono fun _ hn => hn.le, fun h => ⟨?_, ?_⟩⟩
  · exact fun _ ha => Eventually.of_forall fun _ => ha.trans_le (by unfold freq; positivity)
  · exact fun ε hε => Eventually.mono (h _ (half_pos hε)) fun _ hn =>
      hn.trans_lt (half_lt_self hε)

private lemma zero_union {S T : Set ℕ} (hS : S.HasDensity 0) (hT : T.HasDensity 0) :
    (S ∪ T).HasDensity 0 := by
  refine density_zero.mpr fun ε hε => ?_
  simpa only [add_halves] using
    (density_zero.mp hS _ (half_pos hε)).union (density_zero.mp hT _ (half_pos hε))

private lemma density_one {S : Set ℕ} (h : Sᶜ.HasDensity 0) : S.HasDensity 1 := by
  rw [density_iff] at *
  have h' : Tendsto (fun N => 1 - freq Sᶜ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hc : count S N + count Sᶜ N = N := by
    simpa [count] using card_filter_add_card_filter_not (s := range N) (· ∈ S)
  change 1 - freq Sᶜ N = freq S N
  rw [sub_eq_iff_eq_add, freq, freq, ← add_div, ← Nat.cast_add, hc, div_self (by positivity)]

private noncomputable def g (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - 1 / (p : ℝ))

private lemma factor_nonneg (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (Nat.one_le_cast_iff_ne_zero.mpr hp))

private lemma g_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < g s :=
  prod_pos fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (hs p hp).pos)).mpr (by exact_mod_cast (hs p hp).one_lt))

private lemma g_anti {s t : Finset ℕ} (h : s ⊆ t) : g t ≤ g s :=
  prod_le_prod_of_subset_of_le_one h (fun p _ => factor_nonneg p)
    (fun _ _ _ => sub_le_self _ (by positivity))

private lemma g_lower (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ g s := by
  induction s using Finset.induction_on with
  | empty => simp [g]
  | insert p s hp ih =>
    simp only [g, sum_insert hp, prod_insert hp] at ih ⊢
    have h : 0 ≤ ∑ q ∈ s, 1 / (q : ℝ) := sum_nonneg fun _ _ => by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih (factor_nonneg p),
      mul_nonneg h (show 0 ≤ 1 / (p : ℝ) by positivity)]

private lemma totient_prod (n : ℕ) : (φ n : ℝ) = n * g n.primeFactors := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  simpa [g, one_div] using h

private lemma totient_ratio {n : ℕ} (hn : n ≠ 0) : (φ n : ℝ) / n = g n.primeFactors := by
  rw [totient_prod, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

-- The sum over all large divisors also bounds the sum over large prime divisors.
private noncomputable def tail (K n : ℕ) : ℝ :=
  ∑ p ∈ n.divisors.filter (K < ·), 1 / (p : ℝ)

private lemma tail_sum (K N : ℕ) :
    ∑ n ∈ Ioc 0 N, tail K n ≤ (N : ℝ) * ∑ p ∈ Ioc K N, 1 / (p : ℝ) ^ 2 := by
  have h (n : ℕ) (hn : n ∈ Ioc 0 N) :
      n.divisors.filter (K < ·) = (Ioc K N).filter (· ∣ n) := by
    simp only [mem_Ioc] at hn
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hd, _⟩, hk⟩ => ⟨⟨hk, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩, hd⟩,
      fun ⟨⟨hk, _⟩, hd⟩ => ⟨⟨hd, hn.1.ne'⟩, hk⟩⟩
  rw [sum_congr rfl (fun n hn => by rw [tail, h n hn, sum_filter]), sum_comm, mul_sum]
  apply sum_le_sum
  intro p _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  calc ((N / p : ℕ) : ℝ) * (1 / (p : ℝ)) ≤ (N / (p : ℝ)) * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    _ = _ := by ring

private lemma tail_sparse {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K, UpperBound {n | δ < tail K n} ε := by
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨s, hsum⟩ := summable_iff_vanishing_norm.mp hs (ε * δ) (by positivity)
  let K := s.sup id
  refine ⟨K, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hdis : Disjoint (Ioc K N) s := disjoint_left.mpr fun p hp hps =>
    (not_lt_of_ge (le_sup (f := id) hps)) (mem_Ioc.mp hp).1
  have ht := (Real.le_norm_self _).trans (hsum _ hdis).le
  let B := (range N).filter (fun n => δ < tail K n)
  have hB : B ⊆ Ioc 0 N := by
    intro n hn
    obtain ⟨hnN, hnδ⟩ := mem_filter.mp hn
    refine mem_Ioc.mpr ⟨?_, (mem_range.mp hnN).le⟩
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, tail] at hnδ
    linarith
  have hM : (B.card : ℝ) * δ ≤ (N : ℝ) * (ε * δ) := calc
    _ = ∑ _n ∈ B, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, tail K n := sum_le_sum fun _ hn => (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ Ioc 0 N, tail K n :=
      sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sum_nonneg fun _ _ => by positivity
    _ ≤ _ := (tail_sum K N).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  change (B.card : ℝ) / N ≤ ε
  apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
  apply le_of_mul_le_mul_right _ hδ
  simpa [mul_assoc, mul_left_comm, mul_comm] using hM

-- Summable reciprocals would make the normalized residue-class L-series tend to zero.
open ArithmeticFunction.vonMangoldt in
private lemma ap_not_summable (p : ℕ) (hp : p.Prime) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod p) = 1 then 1 / (n : ℝ) else 0) := by
  intro hs
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let r := residueClass (1 : ZMod p)
  let u : ℝ → ℕ → ℝ := fun x n => (x - 1) * (r n / (n : ℝ) ^ x)
  have hlim : Tendsto (fun x => ∑' n, u x n) (𝓝[>] 1) (𝓝 0) := by
    have hg := (summable_residueClass_non_primes_div (1 : ZMod p)).add hs
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (f := u) (g := fun _ => 0) hg (by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [u, r]
        have hpow := Real.continuous_const_rpow (by exact_mod_cast hn : (n : ℝ) ≠ 0)
        have hu : Continuous fun x : ℝ => (x - 1) * (r n / (n : ℝ) ^ x) :=
          (continuous_id.sub continuous_const).mul (continuous_const.div hpow fun x => by positivity)
        simpa [u] using (hu.tendsto 1).mono_left nhdsWithin_le_nhds) (by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx n
        obtain ⟨hx, hx2⟩ := hx
        rcases eq_or_ne n 0 with rfl | hn
        · simp [u, r, Nat.not_prime_zero]
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast_iff_ne_zero.mpr hn
        have hn0 : (0 : ℝ) < n := by positivity
        have hnr := residueClass_nonneg (1 : ZMod p) n
        rw [show u x n = (x - 1) * (r n / (n : ℝ) ^ x) from rfl,
          Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) (div_nonneg hnr (by positivity)))]
        by_cases hpr : n.Prime
        · by_cases hmod : (n : ZMod p) = 1
          · simp only [hpr, hmod, if_true, and_self, zero_div, zero_add,
              residueClass, Set.indicator_of_mem (show n ∈ {n : ℕ | (n : ZMod p) = 1} from hmod),
              ArithmeticFunction.vonMangoldt_apply_prime hpr]
            have hpow : (n : ℝ) ^ x = n * (n : ℝ) ^ (x - 1) := by
              nth_rw 1 [show x = 1 + (x - 1) by ring]
              rw [Real.rpow_add hn0, Real.rpow_one]
            have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (x - 1))
            rw [Real.log_rpow hn0] at hlog
            rw [hpow, mul_comm (n : ℝ), ← mul_div_assoc, ← div_div,
              div_le_div_iff_of_pos_right hn0, div_le_one (by positivity)]
            linarith
          · simp [hpr, hmod, residueClass]
        · have hpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
            simpa using Real.rpow_le_rpow_of_exponent_le hn1 hx.le
          simpa [hpr] using
            (mul_le_of_le_one_left (div_nonneg hnr (by positivity)) (by linarith : x - 1 ≤ 1)).trans
              (div_le_div_of_nonneg_left hnr hn0 hpow)))
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (a := (1 : ZMod p)) isUnit_one
  let A : ℝ := (φ p : ℝ)⁻¹
  have hc : Continuous (fun x : ℝ => A - C * (x - 1)) := by fun_prop
  have hlim' : Tendsto (fun x : ℝ => A - C * (x - 1)) (𝓝[>] 1) (𝓝 A) := by
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hA : A ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim' hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
    have hh := mul_le_mul_of_nonneg_left (hC ⟨hx.1, hx.2.le⟩) (sub_nonneg.mpr hx.1.le)
    rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr hx.1.ne')] at hh
    simpa [u, tsum_mul_left, A, mul_comm C] using hh
  have hpos : 0 < φ p := Nat.totient_pos.mpr hp.pos
  exact hA.not_gt (by dsimp [A]; positivity)

private lemma coprime_freq {a N : ℕ} (ha : a ≠ 0) (hN : 0 < N) :
    freq {n | a.Coprime n} N ≤ (φ a : ℝ) / a + (φ a : ℝ) / N := by
  have h : count {n | a.Coprime n} N ≤ φ a * (N / a + 1) := by
    simpa only [count, Set.mem_ofPred_eq, range_eq_Ico, zero_add] using
      Nat.Ico_filter_coprime_le 0 N ha
  apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
  calc (count {n | a.Coprime n} N : ℝ) ≤ (φ a : ℝ) * (((N / a : ℕ) : ℝ) + 1) := by
        exact_mod_cast h
    _ ≤ (φ a : ℝ) * ((N : ℝ) / a + 1) := by gcongr; exact Nat.cast_div_le
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ (by positivity)]; ring

private lemma prime_bad (p : ℕ) (hp : p.Prime) : {n | ¬ p ∣ φ n}.HasDensity 0 := by
  refine density_zero.mpr fun ε hε => ?_
  let Q (L : ℕ) := (range L).filter (fun q : ℕ => q.Prime ∧ (q : ZMod p) = 1)
  obtain ⟨L, hL⟩ : ∃ L, (ε / 2)⁻¹ ≤ ∑ q ∈ Q L, 1 / (q : ℝ) := by
    by_contra! h
    apply ap_not_summable p hp
    refine summable_of_sum_range_le (c := (ε / 2)⁻¹) (fun n => ?_) (fun n => ?_)
    · split_ifs <;> positivity
    · rw [← sum_filter]
      exact (h n).le
  let a := ∏ q ∈ Q L, q
  have hQ : ∀ q ∈ Q L, q.Prime := fun _ hq => (mem_filter.mp hq).2.1
  have ha : 0 < a := prod_pos fun q hq => (hQ q hq).pos
  have hsub : {n | ¬ p ∣ φ n} ⊆ {n | a.Coprime n} := by
    intro n hn
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    refine (hQ q hq).coprime_iff_not_dvd.mpr fun hqn => hn ?_
    have hmod : (q : ZMod p) = (1 : ℕ) := by simpa using (mem_filter.mp hq).2.2
    have hd := (Nat.modEq_iff_dvd' (hQ q hq).one_le).mp
      ((ZMod.natCast_eq_natCast_iff q 1 p).mp hmod).symm
    rw [← Nat.totient_prime (hQ q hq)] at hd
    exact hd.trans (Nat.totient_dvd_of_dvd hqn)
  have hφ : (φ a : ℝ) / a ≤ ε / 2 := by
    rw [totient_ratio ha.ne', Nat.primeFactors_prod hQ]
    calc g (Q L) ≤ Real.exp (-∑ q ∈ Q L, 1 / (q : ℝ)) := by
          rw [← sum_neg_distrib, Real.exp_sum]
          exact prod_le_prod (fun q _ => factor_nonneg q) fun q _ => by
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (q : ℝ)))
      _ ≤ _ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (half_pos hε)]
        linarith [Real.add_one_le_exp (∑ q ∈ Q L, 1 / (q : ℝ))]
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (φ a : ℝ)).eventually_le_const (half_pos hε)] with N hN hh
  exact (freq_mono hsub N).trans (by linarith [coprime_freq ha.ne' hN])

private lemma finite_bad (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    {n | ∃ p ∈ s, ¬ p ∣ φ n}.HasDensity 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have he : {n | ∃ q ∈ insert p s, ¬ q ∣ φ n} =
        {n | ¬ p ∣ φ n} ∪ {n | ∃ q ∈ s, ¬ q ∣ φ n} := by ext n; simp
    rw [he]
    exact zero_union (prime_bad p (hs _ (mem_insert_self _ _)))
      (ih fun q hq => hs _ (mem_insert_of_mem hq))

private def smallFactors (K n : ℕ) : Finset ℕ := n.primeFactors.filter (· ≤ K)
private def largeFactors (K n : ℕ) : Finset ℕ := n.primeFactors.filter (K < ·)

private lemma split_ratio {n : ℕ} (hn : n ≠ 0) (K : ℕ) :
    (φ n : ℝ) / n = g (smallFactors K n) * g (largeFactors K n) := by
  rw [totient_ratio hn]
  simp only [g, smallFactors, largeFactors, ← not_le]
  rw [prod_filter_mul_prod_filter_not]

private lemma large_lower (K n : ℕ) : 1 - tail K n ≤ g (largeFactors K n) := by
  refine (sub_le_sub_left (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) 1).trans
    (g_lower _)
  intro p hp
  simp only [largeFactors, mem_filter, Nat.mem_primeFactors, Nat.mem_divisors] at hp ⊢
  exact ⟨⟨hp.1.2.1, hp.1.2.2⟩, hp.2⟩

private lemma ratio_lower {J n : ℕ} (hn : n ≠ 0) (h : tail J n ≤ 1 / 2) :
    g (Nat.primesLE J) / 2 ≤ (φ n : ℝ) / n := by
  rw [split_ratio hn J]
  have hsub : smallFactors J n ⊆ Nat.primesLE J := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hg := g_anti hsub
  have hl := large_lower J n
  have hg0 := (g_pos (fun _ => Nat.prime_of_mem_primesLE) : 0 < g (Nat.primesLE J)).le
  calc _ = g (Nat.primesLE J) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hg (by linarith) (by norm_num) (hg0.trans hg)

private lemma pointwise {K n : ℕ} (hn : 1 < n)
    (hp : ∀ p ∈ n.primeFactors, p ≤ K → p ∣ φ n)
    (ht : tail K n < (φ n : ℝ) / n) : φ (n - φ n) < φ n := by
  let m := n - φ n
  let P := g (smallFactors K n)
  let L := g (largeFactors K n)
  have hP : 0 < P := g_pos fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : m ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.totient_lt n hn)
  have hmφ : (φ m : ℝ) ≤ m * P := by
    rw [totient_prod]
    refine mul_le_mul_of_nonneg_left (g_anti ?_) (by positivity)
    intro p hp'
    obtain ⟨hpf, hpk⟩ := mem_filter.mp hp'
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hpf
    exact Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_sub hd (hp p hpf hpk), hm⟩
  have hL : 1 - (φ n : ℝ) / n < L := by
    have := large_lower K n
    dsimp [L]
    linarith
  have h1 := mul_lt_mul_of_pos_right hL hnR
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hnR.ne'] at h1
  have hφ : (φ n : ℝ) / n = P * L := split_ratio (by omega) K
  have h2 := (mul_lt_mul_of_pos_right h1 hP)
  rw [show L * (n : ℝ) * P = (P * L) * n by ring, ← hφ, div_mul_cancel₀ _ hnR.ne'] at h2
  rw [show (m : ℝ) = n - φ n from Nat.cast_sub (Nat.totient_le n)] at hmφ
  exact_mod_cast hmφ.trans_lt h2

end OMA1064

open OMA1064 in
theorem OMA.solution : type_of% @Erdos1064.erdos_1064 := by
  change {n : ℕ | φ (n - φ n) < φ n}.HasDensity 1
  apply density_one
  refine density_zero.mpr fun ε hε => ?_
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨J, hJ⟩ := tail_sparse (show (0 : ℝ) < 1 / 2 by norm_num) hη
  let c := g (Nat.primesLE J) / 2
  have hc : 0 < c := half_pos (g_pos (fun _ => Nat.prime_of_mem_primesLE))
  obtain ⟨K, hK⟩ := tail_sparse (half_pos hc) hη
  have hB := density_zero.mp (finite_bad (Nat.primesLE K) fun _ => Nat.prime_of_mem_primesLE) η hη
  have hF := density_zero.mp (Nat.hasDensity_zero_of_finite (Set.finite_Iio (2 : ℕ))) η hη
  rw [← show η + η + η + η = ε by dsimp [η]; ring]
  apply (((hF.union hJ).union hK).union hB).mono
  intro n hn
  by_contra! h
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_ofPred_eq, not_or, not_lt,
    not_exists, not_and, not_not] at h
  obtain ⟨⟨⟨hn2, hj⟩, hk⟩, hb⟩ := h
  apply hn
  refine pointwise (by omega) (fun p hp hpk => hb p
    (Nat.mem_primesLE.mpr ⟨hpk, Nat.prime_of_mem_primeFactors hp⟩)) ?_
  have hcn : c ≤ (φ n : ℝ) / n := ratio_lower (by omega) hj
  linarith
