import OMAReductions.R_oeis_a337476_R1


namespace OeisA337476

open scoped BigOperators Chebyshev
open Finset Real OMA.S_oeis_a337476

/-! ### Section 1: Prime indexing, primorial inflation, and iterated prime shift -/

/-- The `j`-th prime (0-indexed: `nthP 0 = 2`, `nthP 1 = 3`, ...). -/
private noncomputable def nthP (j : ℕ) : ℕ := Nat.nth Nat.Prime j

private lemma nthP_prime (j : ℕ) : (nthP j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

private lemma nthP_strictMono : StrictMono nthP :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthP_injective : Function.Injective nthP :=
  nthP_strictMono.injective

private lemma nthP_pos (j : ℕ) : 0 < nthP j := (nthP_prime j).pos

private lemma nthP_two_le (j : ℕ) : 2 ≤ nthP j := (nthP_prime j).two_le

private lemma nthP_zero : nthP 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma nthP_odd {j : ℕ} (hj : 1 ≤ j) : Odd (nthP j) := by
  have hgt : 2 < nthP j := by
    rw [← nthP_zero]
    exact nthP_strictMono (by omega)
  exact (nthP_prime j).odd_of_ne_two (by omega)

private lemma nthP_count_prime {p : ℕ} (hp : p.Prime) : nthP (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

private def sigmaNat (x : ℕ) : ℕ := ∑ d ∈ x.divisors, d

private noncomputable def abund (x : ℕ) : ℝ := (sigmaNat x : ℝ) / (x : ℝ)

private lemma abundant_iff_abund {x : ℕ} (hx : 0 < x) :
    2 * x < ∑ d ∈ x.divisors, d ↔ 2 < abund x := by
  unfold abund sigmaNat
  have hxr : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  rw [lt_div_iff₀ hxr]
  exact_mod_cast Iff.rfl

private lemma sigmaNat_eq_apply (x : ℕ) : sigmaNat x = ArithmeticFunction.sigma 1 x := by
  simp [sigmaNat, ArithmeticFunction.sigma_apply]

private lemma sigmaNat_mul_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    sigmaNat (x * y) = sigmaNat x * sigmaNat y := by
  simp only [sigmaNat_eq_apply]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sigmaNat_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaNat (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  rw [sigmaNat, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigmaNat_prime {p : ℕ} (hp : p.Prime) : sigmaNat p = p + 1 := by
  have h := sigmaNat_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add] at h
  omega

private lemma sigmaNat_prod_primes {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f s) :
    sigmaNat (∏ i ∈ s, f i) = ∏ i ∈ s, (f i + 1) := by
  induction s using Finset.cons_induction with
  | empty => simp [sigmaNat]
  | cons a s has ih =>
    have hpa : (f a).Prime := hp a (mem_cons_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hp i (mem_cons_of_mem hi)
    have hinjs : Set.InjOn f s := hinj.mono (by intro x hx; exact mem_cons_of_mem hx)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      refine (Nat.coprime_primes hpa (hps i hi)).mpr fun heq => has ?_
      have : a = i := hinj (mem_cons_self a s) (mem_cons_of_mem hi) heq
      exact this ▸ hi
    rw [Finset.prod_cons, Finset.prod_cons, sigmaNat_mul_coprime hcop, sigmaNat_prime hpa,
      ih hps hinjs]

private lemma sigmaNat_prod_prime_pows {ι : Type*} (s : Finset ι) (f : ι → ℕ) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f s) :
    sigmaNat (∏ i ∈ s, f i ^ e i) = ∏ i ∈ s, sigmaNat (f i ^ e i) := by
  induction s using Finset.cons_induction with
  | empty => simp [sigmaNat]
  | cons a s has ih =>
    have hpa : (f a).Prime := hp a (mem_cons_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hp i (mem_cons_of_mem hi)
    have hinjs : Set.InjOn f s := hinj.mono (by intro x hx; exact mem_cons_of_mem hx)
    have hcop : Nat.Coprime (f a ^ e a) (∏ i ∈ s, f i ^ e i) := by
      refine Nat.Coprime.prod_right fun i hi => Nat.Coprime.pow (e a) (e i) ?_
      refine (Nat.coprime_primes hpa (hps i hi)).mpr fun heq => has ?_
      have : a = i := hinj (mem_cons_self a s) (mem_cons_of_mem hi) heq
      exact this ▸ hi
    rw [Finset.prod_cons, Finset.prod_cons, sigmaNat_mul_coprime hcop, ih hps hinjs]

private lemma abund_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abund (p ^ e) = ∑ i ∈ range (e + 1), ((p : ℝ)⁻¹) ^ i := by
  have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  unfold abund
  rw [sigmaNat_prime_pow hp e, ← Finset.sum_range_reflect, Nat.cast_sum, Nat.cast_pow,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hsub : e + 1 - 1 - i = e - i := by omega
  have he : e = (e - i) + i := by omega
  rw [hsub, Nat.cast_pow, inv_pow]
  conv_lhs => rw [show (p : ℝ) ^ e = (p : ℝ) ^ (e - i) * (p : ℝ) ^ i by rw [← pow_add, ← he]]
  rw [← div_div, div_self (pow_ne_zero (e - i) hpr.ne'), one_div]

private lemma abund_prime {p : ℕ} (hp : p.Prime) : abund p = 1 + (p : ℝ)⁻¹ := by
  simpa [Finset.sum_range_succ] using abund_prime_pow hp 1

private lemma abund_prod_prime_pows {ι : Type*} (s : Finset ι) (f : ι → ℕ) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f s) :
    abund (∏ i ∈ s, f i ^ e i) = ∏ i ∈ s, abund (f i ^ e i) := by
  unfold abund
  simp only [sigmaNat_prod_prime_pows s f e hp hinj, Nat.cast_prod, Finset.prod_div_distrib,
    Nat.cast_pow]

/-- Consecutive-prime abundancy product `F n0 k = ∏_{j < k} (1 + 1 / nthP (n0 + j))`. -/
private noncomputable def consProd (n0 k : ℕ) : ℝ :=
  ∏ j ∈ range k, (1 + (nthP (n0 + j) : ℝ)⁻¹)

private lemma consProd_mono_right (n0 : ℕ) : Monotone (consProd n0) := by
  intro k₁ k₂ hle
  unfold consProd
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
  rw [Finset.prod_range_add]
  refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity) ?_
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ]
    have h1 : (1 : ℝ) ≤ 1 + (nthP (n0 + (k₁ + d)) : ℝ)⁻¹ :=
      le_add_of_nonneg_right (by positivity)
    nlinarith

private lemma abund_prod_cons (n0 k : ℕ) :
    abund (∏ j ∈ range k, nthP (n0 + j)) = consProd n0 k := by
  have h1 : ∏ j ∈ range k, nthP (n0 + j) = ∏ j ∈ range k, nthP (n0 + j) ^ 1 := by simp
  rw [h1, abund_prod_prime_pows (range k) (fun j => nthP (n0 + j)) (fun _ => 1)
    (fun j _ => nthP_prime _) (fun a _ b _ h => by have := nthP_injective h; omega)]
  unfold consProd
  refine Finset.prod_congr rfl fun j _ => by rw [pow_one, abund_prime (nthP_prime _)]

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hfa : 0 ≤ f a := hf a (mem_cons_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_cons_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_cons, Finset.prod_cons]
    calc 1 + (f a + ∑ i ∈ s, f i)
        ≤ (1 + f a) * (1 + ∑ i ∈ s, f i) := by nlinarith
      _ ≤ (1 + f a) * ∏ i ∈ s, (1 + f i) :=
          mul_le_mul_of_nonneg_left (ih hfs) (by linarith)

private lemma exists_consProd_gt_two (n0 : ℕ) : ∃ k : ℕ, 2 < consProd n0 k := by
  by_contra hall
  push Not at hall
  have hsum_bdd : ∀ K : ℕ, ∑ j ∈ range K, (nthP j : ℝ)⁻¹ ≤
      (∑ j ∈ range n0, (nthP j : ℝ)⁻¹) + 1 := by
    intro K
    by_cases hK : K ≤ n0
    · have hsub : ∑ j ∈ range K, (nthP j : ℝ)⁻¹ ≤ ∑ j ∈ range n0, (nthP j : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => by positivity
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, K = n0 + k := ⟨K - n0, by omega⟩
      rw [Finset.sum_range_add]
      have htail : 1 + ∑ j ∈ range k, (nthP (n0 + j) : ℝ)⁻¹ ≤ consProd n0 k :=
        one_add_sum_le_prod (range k) _ fun _ _ => by positivity
      have hk := hall k
      linarith
  have hsummable_nthP : Summable (fun j : ℕ => (nthP j : ℝ)⁻¹) :=
    summable_of_sum_range_le (fun _ => by positivity) hsum_bdd
  let hequiv : ℕ ≃ Nat.Primes :=
    Equiv.ofBijective (fun j => ⟨nthP j, nthP_prime j⟩) ⟨
      fun a b h => nthP_injective (congrArg Subtype.val h),
      fun ⟨p, hp⟩ => ⟨Nat.count Nat.Prime p, Subtype.ext (nthP_count_prime hp)⟩⟩
  have hsummable_primes : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ)) := by
    rw [← hequiv.summable_iff]
    exact hsummable_nthP.congr fun j => by change _ = (1 : ℝ) / (nthP j : ℝ); rw [one_div]
  exact Nat.Primes.not_summable_one_div hsummable_primes

/-- No odd squarefree product of consecutive primes has abundancy exactly `2`. -/
private lemma consProd_ne_two {n0 : ℕ} (hn0 : 1 ≤ n0) (k : ℕ) : consProd n0 k ≠ 2 := by
  intro heq
  set M := ∏ j ∈ range k, nthP (n0 + j)
  have hMpos : 0 < M := Finset.prod_pos fun j _ => nthP_pos _
  have hab : abund M = 2 := by rwa [abund_prod_cons]
  unfold abund at hab
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hsigR : (sigmaNat M : ℝ) = (2 * M : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (div_eq_iff hMr).mp hab
  have hsig : sigmaNat M = 2 * M := Nat.cast_injective hsigR
  rw [sigmaNat_prod_primes (range k) (fun j => nthP (n0 + j)) (fun j _ => nthP_prime _)
    (fun a _ b _ h => by have := nthP_injective h; omega)] at hsig
  rcases k with _ | _ | k'
  · simp [M] at hsig
  · have hM1 : M = nthP n0 := by simp [M]
    rw [hM1, Finset.prod_range_one, add_zero] at hsig
    have := nthP_two_le n0
    omega
  · have hodd_prod : ∀ (s : Finset ℕ), (∀ j ∈ s, Odd (nthP (n0 + j))) →
        Odd (∏ j ∈ s, nthP (n0 + j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact odd_one
      | cons a s has ih =>
        intro hs
        rw [Finset.prod_cons]
        exact (hs a (mem_cons_self a s)).mul (ih fun j hj => hs j (mem_cons_of_mem hj))
    have hoddM : Odd M := hodd_prod (range (k' + 2)) fun j _ => nthP_odd (by omega)
    have h4 : 4 ∣ ∏ j ∈ range (k' + 2), (nthP (n0 + j) + 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
      rcases nthP_odd (show 1 ≤ n0 + k' by omega) with ⟨u, hu⟩
      rcases nthP_odd (show 1 ≤ n0 + (k' + 1) by omega) with ⟨v, hv⟩
      have hdvd : 4 ∣ (nthP (n0 + k') + 1) * (nthP (n0 + (k' + 1)) + 1) :=
        ⟨(u + 1) * (v + 1), by rw [hu, hv]; ring⟩
      exact dvd_mul_of_dvd_right hdvd _
    rw [hsig] at h4
    rcases hoddM with ⟨w, hw⟩
    rcases h4 with ⟨z, hz⟩
    omega

private lemma witness_mem_A396829 {n k : ℕ} (hk : 1 ≤ k)
    (hgt : 2 < consProd (n - 1) k) :
    ∃ m : ℕ, Squarefree m ∧ m.minFac = nthP (n - 1) ∧
      m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d := by
  set n0 := n - 1
  set M := ∏ j ∈ range k, nthP (n0 + j)
  have hMpos : 0 < M := Finset.prod_pos fun j _ => nthP_pos _
  have hsq : Squarefree M := by
    have : ∀ (s : Finset ℕ), Squarefree (∏ j ∈ s, nthP (n0 + j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact squarefree_one
      | cons a s has ih =>
        rw [Finset.prod_cons]
        refine (Nat.squarefree_mul ?_).mpr ⟨(nthP_prime _).squarefree, ih⟩
        refine Nat.Coprime.prod_right fun j hj => ?_
        refine (Nat.coprime_primes (nthP_prime _) (nthP_prime _)).mpr fun heq => has ?_
        have : a = j := by have := nthP_injective heq; omega
        exact this ▸ hj
    exact this (range k)
  have hpf : M.primeFactors = (range k).image (fun j => nthP (n0 + j)) := by
    have : ∀ (s : Finset ℕ),
        (∏ j ∈ s, nthP (n0 + j)).primeFactors = s.image (fun j => nthP (n0 + j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.cons_eq_insert, Finset.image_insert,
          Nat.primeFactors_mul (nthP_pos _).ne'
            (Finset.prod_ne_zero_iff.mpr fun j _ => (nthP_pos _).ne'),
          (nthP_prime _).primeFactors, ih, Finset.singleton_union]
    exact this (range k)
  have hcard : M.primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injOn
      (fun a _ b _ h => by have := nthP_injective h; omega), Finset.card_range]
  have hmin : M.minFac = nthP n0 := by
    have hne1 : M ≠ 1 := by
      intro h1
      have : M.primeFactors.card = 0 := by simp [h1]
      omega
    have hmfp : M.minFac.Prime := Nat.minFac_prime hne1
    have hmem : M.minFac ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmfp, Nat.minFac_dvd M, hMpos.ne'⟩
    rw [hpf, mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hge : nthP n0 ≤ M.minFac := by
      rw [← hj]
      exact nthP_strictMono.monotone (by omega)
    have hdvd0 : nthP n0 ∣ M := by
      have h0 : 0 ∈ range k := mem_range.mpr hk
      simpa using Finset.dvd_prod_of_mem (fun j => nthP (n0 + j)) h0
    have hle : M.minFac ≤ nthP n0 := Nat.minFac_le_of_dvd (nthP_prime n0).two_le hdvd0
    omega
  have habund : 2 * M < ∑ d ∈ M.divisors, d := by
    rw [abundant_iff_abund hMpos, abund_prod_cons]
    exact hgt
  exact ⟨M, hsq, hmin, hcard, habund⟩

private lemma squarefree_abund_le_consProd {m n0 k : ℕ} (hsq : Squarefree m)
    (hmin : m.minFac = nthP n0) (hcard : m.primeFactors.card = k) :
    abund m ≤ consProd n0 k := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = k := by rw [Finset.length_sort, hcard]
  have hnodup : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
      (Finset.pairwise_sort m.primeFactors (· ≤ ·)) hnodup
  have hget_mem : ∀ j (hj : j < k), L[j]'(hlen ▸ hj) ∈ m.primeFactors := by
    intro j hj
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hget_ge : ∀ j (hj : j < k), nthP (n0 + j) ≤ L[j]'(hlen ▸ hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmem := hget_mem 0 hj
      rw [add_zero, ← hmin]
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hmem).two_le
        (Nat.dvd_of_mem_primeFactors hmem)
    | succ j ih =>
      intro hj
      have hj0 : j < k := by omega
      have hlt : L[j]'(hlen ▸ hj0) < L[j + 1]'(hlen ▸ hj) :=
        List.pairwise_iff_getElem.mp hsorted j (j + 1) (hlen ▸ hj0) (hlen ▸ hj) (by omega)
      have hp1 : (L[j + 1]'(hlen ▸ hj)).Prime :=
        Nat.prime_of_mem_primeFactors (hget_mem (j + 1) hj)
      set c := Nat.count Nat.Prime (L[j + 1]'(hlen ▸ hj))
      have hc : nthP c = L[j + 1]'(hlen ▸ hj) := nthP_count_prime hp1
      have hgt : nthP (n0 + j) < nthP c := lt_of_le_of_lt (ih hj0) (hc.symm ▸ hlt)
      have hcj : n0 + j + 1 ≤ c := by
        by_contra hle
        exact absurd (nthP_strictMono.monotone (show c ≤ n0 + j by omega)) (by omega)
      rw [← hc]
      exact nthP_strictMono.monotone (by omega)
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ 1 := by
    simpa using (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hab : abund m = ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) := by
    have h1 := abund_prod_prime_pows m.primeFactors (fun p => p) (fun _ => 1)
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun _ _ _ _ h => h)
    rw [← hm_eq] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [abund_prime (Nat.prime_of_mem_primeFactors hp)]
  have hbij : ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) =
      ∏ j : Fin k, (1 + (L[j.1]'(hlen ▸ j.2) : ℝ)⁻¹) := by
    symm
    refine Finset.prod_bij (fun (j : Fin k) _ => L[j.1]'(hlen ▸ j.2))
      (fun j _ => hget_mem j.1 j.2) ?_ ?_ (fun _ _ => rfl)
    · intro j₁ _ j₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    · intro p hp
      have hpL : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpL
      exact ⟨⟨j, hlen ▸ hj⟩, mem_univ _, rfl⟩
  rw [hab, hbij, consProd, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
  have hinv : (L[j.1]'(hlen ▸ j.2) : ℝ)⁻¹ ≤ (nthP (n0 + j.1) : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (nthP_pos _)) (Nat.cast_le.mpr (hget_ge j.1 j.2))
  linarith

private lemma A396829_spec {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ A396829 n ∧ 2 < consProd (n - 1) (A396829 n) ∧
      consProd (n - 1) (A396829 n - 1) < 2 := by
  set S : Set ℕ := {k | ∃ m : ℕ, Squarefree m ∧ m.minFac = nthP (n - 1) ∧
    m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d}
  have hne : S.Nonempty := by
    obtain ⟨k, hk⟩ := exists_consProd_gt_two (n - 1)
    have hk1 : 1 ≤ k := by
      rcases k with _ | k'
      · simp [consProd] at hk
      · omega
    exact ⟨k, witness_mem_A396829 hk1 hk⟩
  have hmem : A396829 n ∈ S := Nat.sInf_mem hne
  rcases hmem with ⟨m, hsq, hmin, hcard, hab⟩
  have hle : abund m ≤ consProd (n - 1) (A396829 n) :=
    squarefree_abund_le_consProd hsq hmin hcard
  have hgt2 : 2 < abund m := (abundant_iff_abund (Nat.pos_of_ne_zero hsq.ne_zero)).mp hab
  have hcp_gt : 2 < consProd (n - 1) (A396829 n) := lt_of_lt_of_le hgt2 hle
  have hR1 : 1 ≤ A396829 n := by
    by_contra h0
    have hz : A396829 n = 0 := by omega
    rw [hz] at hcp_gt
    simp [consProd] at hcp_gt
  have hprev_le : consProd (n - 1) (A396829 n - 1) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hr1 : 1 ≤ A396829 n - 1 := by
      by_contra h0
      have hz : A396829 n - 1 = 0 := by omega
      rw [hz] at hgt
      simp [consProd] at hgt
    have hmem' : A396829 n - 1 ∈ S := witness_mem_A396829 hr1 hgt
    have hmin' : A396829 n ≤ A396829 n - 1 := Nat.sInf_le hmem'
    omega
  have hne2 : consProd (n - 1) (A396829 n - 1) ≠ 2 := consProd_ne_two (by omega) _
  exact ⟨hR1, hcp_gt, lt_of_le_of_ne hprev_le hne2⟩

private lemma rat_cast_eq_consProd (k t : ℕ) :
    ((∏ j ∈ Finset.range t, (1 + 1 / (Nat.nth Nat.Prime (k + j) : ℚ)) : ℚ) : ℝ) =
      consProd k t := by
  unfold consProd nthP
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [one_div]

theorem h1_proved : OMA.R_oeis_a337476_R1.H1 := by
  intro n hn
  obtain ⟨h1, hgt, hlt⟩ := A396829_spec hn
  refine ⟨by omega, ?_, ?_⟩
  · have hr : (2 : ℝ) ≤
        ((∏ j ∈ Finset.range (A396829 n), (1 + 1 / (Nat.nth Nat.Prime (n - 1 + j) : ℚ)) : ℚ) : ℝ) := by
      rw [rat_cast_eq_consProd]
      exact hgt.le
    exact_mod_cast hr
  · intro u hu
    have hr : ((∏ j ∈ Finset.range u, (1 + 1 / (Nat.nth Nat.Prime (n - 1 + j) : ℚ)) : ℚ) : ℝ) < (2 : ℝ) := by
      rw [rat_cast_eq_consProd]
      exact lt_of_le_of_lt (consProd_mono_right (n - 1) (by omega)) hlt
    exact_mod_cast hr

end OeisA337476

theorem OMA.solution : OMA.R_oeis_a337476_R1.H1 :=
  OeisA337476.h1_proved
