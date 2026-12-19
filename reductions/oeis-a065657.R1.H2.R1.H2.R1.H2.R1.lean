import OMAReductions.R_oeis_a065657_R1_H2_R1_H2_R1

/-!
Comparison with 98845053 times a power of three bounds the totient ratio.
With eleven distinct primes and no prime below eleven, five small primes
are forced. Ten primes are at most 71, leaving 462 finite prefixes. Each
prefix gives an empty interval of integers for the last prime. Without
eleven, the separate product bound requires at least fifteen primes.
-/
namespace OMA.R_oeis_a065657_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a065657 Finset

private theorem golden_bounds : (1618033988 / 1000000000 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < 1618033989 / 1000000000 := by
  have hlo : (2236067976 / 1000000000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (2236067978 / 1000000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

set_option maxRecDepth 4096 in
private theorem totient_candidate (t : ℕ) : (98845053 * 3 ^ t).totient = 61089600 * 3 ^ t := by
  induction t with
  | zero =>
    change (98845053 : ℕ).totient = 61089600
    rw [show (98845053 : ℕ) = 3 * (23 * (53 * (151 * 179))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (23 * (53 * (151 * 179)))),
      Nat.totient_mul (by decide : (23 : ℕ).Coprime (53 * (151 * 179))),
      Nat.totient_mul (by decide : (53 : ℕ).Coprime (151 * 179)),
      Nat.totient_mul (by decide : (151 : ℕ).Coprime 179),
      Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 23),
      Nat.totient_prime (by decide : Nat.Prime 53),
      Nat.totient_prime (by decide : Nat.Prime 151),
      Nat.totient_prime (by decide +kernel : Nat.Prime 179)]
  | succ t ih =>
    have hd : 3 ∣ 98845053 * 3 ^ t := dvd_mul_of_dvd_left (by decide : (3 : ℕ) ∣ 98845053) _
    calc
      (98845053 * 3 ^ (t + 1)).totient = (3 * (98845053 * 3 ^ t)).totient := by
        congr 1
        rw [pow_succ]
        ring
      _ = 3 * (98845053 * 3 ^ t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = 61089600 * 3 ^ (t + 1) := by
        rw [ih, pow_succ]
        ring

private theorem candidate_distance (t : ℕ) :
    OMA.S_oeis_a065657.dist (98845053 * 3 ^ t) = 98845053 / 61089600 - Real.goldenRatio := by
  unfold OMA.S_oeis_a065657.dist
  rw [totient_candidate]
  push_cast
  have hr : ((98845053 : ℝ) * 3 ^ t) / (61089600 * 3 ^ t) = 98845053 / 61089600 := by
    field_simp [pow_ne_zero t (by norm_num : (3 : ℝ) ≠ 0)] <;> ring
  have hpos : 0 ≤ (98845053 / 61089600 : ℝ) - Real.goldenRatio := by
    linarith [golden_bounds.2]
  rw [hr, abs_of_nonneg hpos]

private theorem digit_candidate {r : ℕ} (hr : 8 ≤ r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ 98845053 * 3 ^ t ∧ 98845053 * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ 98845053 * 3 ^ t := by
    have pow_bound (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    exact ⟨t, (pow_bound t).trans (by omega : 3 ^ t ≤ 98845053 * 3 ^ t)⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero =>
    have hcap : 100000000 ≤ (10 : ℕ) ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
    simpa [he] using (show (98845053 : ℕ) < 10 ^ r by omega)
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : 98845053 * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      98845053 * 3 ^ (j + 1) = 3 * (98845053 * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          10 * 10 ^ (r - 1) = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = 10 ^ r := congrArg (fun t : ℕ => 10 ^ t) (by omega)

private theorem narrow_ratio {r n : ℕ} (hr : 8 ≤ r) (hn : n ∈ M r) :
    (161803392 / 100000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ 161803406 / 100000000 := by
  obtain ⟨t, hlow, hhigh⟩ := digit_candidate hr
  have hdist := hn.2.2 (98845053 * 3 ^ t) hlow hhigh
  rw [candidate_distance] at hdist
  unfold OMA.S_oeis_a065657.dist at hdist
  have hb := abs_le.mp hdist
  have hR : (161803392 / 100000000 : ℝ) ≤ (n : ℝ) / n.totient ∧
      (n : ℝ) / n.totient ≤ 161803406 / 100000000 := by
    constructor <;> linarith [hb.1, hb.2, golden_bounds.1]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.2

-- The parent reduction supplies this product estimate.
private def weight (q : ℕ) : ℚ := 1 - (q : ℚ)⁻¹

private theorem weight_nonneg (q : ℕ) : 0 ≤ weight q := by
  by_cases h : q = 0
  · simp [weight, h]
  · have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < q := by linarith
    have hi : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hq)
    simpa [weight, one_div] using sub_nonneg.mpr hi

private theorem weight_le_one (q : ℕ) : weight q ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg q))

private theorem weight_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    weight p ≤ weight q := by
  have h : (1 : ℚ) / q ≤ 1 / p := one_div_le_one_div_of_le
    (by exact_mod_cast hp) (by exact_mod_cast hpq)
  simpa [weight, one_div] using sub_le_sub_left h 1

/-- Use the individual factors of the small exceptional primes. Every other
factor is bounded below by the cutoff weight. -/
private theorem weight_product_bound {s small : Finset ℕ} {c : ℚ} {n : ℕ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hcard : s.card ≤ n)
    (hsmall : ∀ q ∈ small, weight q ≤ c)
    (hlarge : ∀ q ∈ s, q ∉ small → c ≤ weight q) :
    c ^ n * (∏ q ∈ small, weight q / c) ≤ ∏ q ∈ s, weight q := by
  let correction (q : ℕ) := if q ∈ small then weight q / c else 1
  have hpos (q : ℕ) : 0 ≤ correction q := by
    by_cases hq : q ∈ small
    · simpa only [correction, if_pos hq] using div_nonneg (weight_nonneg q) hc0.le
    · simp [correction, hq]
  have hle (q : ℕ) : correction q ≤ 1 := by
    by_cases hq : q ∈ small
    · simp only [correction, if_pos hq]
      exact (div_le_iff₀ hc0).2 (by simpa using hsmall q hq)
    · simp [correction, hq]
  have hsmall' : (∏ q ∈ small, correction q) = ∏ q ∈ small, weight q / c := by
    exact Finset.prod_congr rfl fun q hq => by simp [correction, hq]
  have hunion : (∏ q ∈ small, correction q) = ∏ q ∈ s ∪ small, correction q :=
    Finset.prod_subset Finset.subset_union_right (fun q _ hq => by simp [correction, hq])
  have hcorr : (∏ q ∈ small, weight q / c) ≤ ∏ q ∈ s, correction q := by
    rw [← hsmall', hunion]
    exact Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
      (fun q _ => hpos q) (fun q _ _ => hle q)
  calc
    _ ≤ c ^ s.card * (∏ q ∈ s, correction q) :=
      mul_le_mul (pow_le_pow_of_le_one hc0.le hc1 hcard) hcorr
        (Finset.prod_nonneg fun q _ => div_nonneg (weight_nonneg q) hc0.le)
        (pow_nonneg hc0.le _)
    _ = ∏ q ∈ s, c * correction q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun q _ => mul_nonneg hc0.le (hpos q))
      intro q hq
      by_cases hq' : q ∈ small
      · simp only [correction, if_pos hq']
        exact (by field_simp [hc0.ne'] : c * (weight q / c) = weight q).le
      · simpa only [correction, if_neg hq', mul_one] using hlarge q hq hq'

private def primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private def predProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, (p - 1)

private def weightLimit : ℚ := 618035 / 1000000

private def minWeight (n q : ℕ) (small : Finset ℕ) : ℚ :=
  weight q ^ n * (∏ p ∈ small, weight p / weight q)

private theorem minWeight_le {s small : Finset ℕ} {n q : ℕ} (hq : 2 ≤ q)
    (hc : s.card ≤ n) (hs : ∀ p ∈ small, 0 < p ∧ p ≤ q)
    (hl : ∀ p ∈ s, p ∉ small → q ≤ p) :
    minWeight n q small ≤ ∏ p ∈ s, weight p := by
  have hpos : 0 < weight q :=
    (show 0 < weight 2 by norm_num [weight]).trans_le (weight_mono (by decide) hq)
  exact weight_product_bound hpos (weight_le_one q) hc
    (fun p hp => weight_mono (hs p hp).1 (hs p hp).2)
    (fun p hp hn => weight_mono (show 0 < q by omega) (hl p hp hn))

private theorem primes_at_least_eleven {m p : ℕ}
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (h7 : ¬ 7 ∣ m)
    (hp : p ∈ m.primeFactors) : p.Prime ∧ 11 ≤ p := by
  have hPrime := Nat.prime_of_mem_primeFactors hp
  have hDvd := Nat.dvd_of_mem_primeFactors hp
  refine ⟨hPrime,?_⟩
  by_contra! h
  have small : ∀ q : Fin 11, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 ∨ q.val=7 := by decide
  rcases small ⟨p,h⟩ hPrime with he | he | he | he
  · exact h2 (he ▸ hDvd)
  · exact h3 (he ▸ hDvd)
  · exact h5 (he ▸ hDvd)
  · exact h7 (he ▸ hDvd)

private theorem digit_minimum {r m p k digits : ℕ} (hm : m ∈ M r) (hp : 0 < p)
    (hCard : k ≤ m.primeFactors.card) (hPr : ∀ q ∈ m.primeFactors, p ≤ q)
    (hThreshold : 10^(digits-1) ≤ p^k) : digits ≤ r := by
  have hmpos : 0 < m := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hm.1
  have hProd : p^m.primeFactors.card ≤ primeProduct m.primeFactors := by
    unfold primeProduct
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    exact hPr
  have hLeft := (Nat.pow_le_pow_right hp hCard).trans hProd
  have hDiv : primeProduct m.primeFactors ∣ m := Nat.prod_primeFactors_dvd m
  have hBig := hLeft.trans (Nat.le_of_dvd hmpos hDiv)
  by_contra! h
  have hRight := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ digits-1 by omega)
  exact (not_lt_of_ge (hThreshold.trans hBig)) (hm.2.1.trans_le hRight)

private theorem ratio_bounds {r m : ℕ} (hm : m ∈ M r) (hr : 8 ≤ r) :
    (16180339 / 10000000 : ℚ) < (m : ℚ)/m.totient ∧
      (m : ℚ)/m.totient < 16180341 / 10000000 := by
  obtain ⟨hlo,hhi⟩ := narrow_ratio hr hm
  constructor <;> linarith

private theorem weight_below_limit {m : ℕ} (hm : 0 < m)
    (h : (16180339 / 10000000 : ℚ) < (m : ℚ)/m.totient) :
    (∏ p ∈ m.primeFactors, weight p) < weightLimit := by
  have hM : (0 : ℚ) < m := by exact_mod_cast hm
  have hPhi : (0 : ℚ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hProd := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, weight p at hProd
  have hEq : (∏ p ∈ m.primeFactors, weight p) = (m.totient : ℚ)/(m : ℚ) :=
    (eq_div_iff hM.ne').mpr (by simpa only [mul_comm] using hProd.symm)
  rw [hEq,weightLimit]
  have hLo := (lt_div_iff₀ hPhi).mp h
  exact (div_lt_iff₀ hM).mpr (by linarith only [hLo,hPhi])

private def required : Finset ℕ := {11,13,17,19,23}

private def restPool : Finset ℕ := {29,31,37,41,43,47,53,59,61,67,71}

private def firstEleven : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47}

private def firstEight : Finset ℕ := {11,13,17,19,23,29,31,37}

private def withoutEleven : Finset ℕ := {13,17,19,23,29,31,37,41,43,47,53,59,61}

private theorem primes_before_29 : ∀ p : Fin 29, p.val.Prime → 11 ≤ p.val →
    p.val ∈ required := by decide

private theorem primes_before_53 : ∀ p : Fin 53, p.val.Prime → 11 ≤ p.val →
    p.val ∈ firstEleven := by decide

private theorem primes_before_41 : ∀ p : Fin 41, p.val.Prime → 11 ≤ p.val →
    p.val ∈ firstEight := by decide

private theorem primes_before_79 : ∀ p : Fin 79, p.val.Prime → 11 ≤ p.val →
    p.val ∈ required ∪ restPool ∨ p.val=73 := by decide

private theorem primes_before_67 : ∀ p : Fin 67, p.val.Prime → 11 ≤ p.val →
    p.val=11 ∨ p.val ∈ withoutEleven := by decide

set_option maxRecDepth 8192 in
private theorem lower_missing : ∀ p ∈ required, weightLimit <
    minWeight 11 53 (firstEleven.erase p) := by decide +kernel

private theorem required_subset {s : Finset ℕ} (hc : s.card = 11)
    (hPr : ∀ p ∈ s, p.Prime ∧ 11 ≤ p)
    (hWeight : (∏ p ∈ s, weight p) < weightLimit) : required ⊆ s := by
  intro p hp
  by_contra hpOut
  have hs : ∀ a ∈ firstEleven, 0 < a ∧ a ≤ 53 := by decide
  have hTail (a : ℕ) (ha : a ∈ s) (hNot : a ∉ firstEleven.erase p) : 53 ≤ a := by
    by_contra! h
    obtain ⟨hpa,h11⟩ := hPr a ha
    have hMem := primes_before_53 ⟨a,h⟩ hpa h11
    exact hNot (Finset.mem_erase.mpr ⟨fun he => hpOut (he ▸ ha),hMem⟩)
  have hLo := minWeight_le (n := 11) (by decide) hc.le
    (fun a ha => hs a (Finset.mem_of_mem_erase ha)) hTail
  exact lt_asymm hWeight ((lower_missing p hp).trans_le hLo)

private theorem nine_factor_bound {s : Finset ℕ} (hCard : s.card ≤ 9)
    (hPr : ∀ p ∈ s, p.Prime ∧ 11 ≤ p) :
    minWeight 9 41 firstEight ≤ ∏ p ∈ s, weight p := by
  refine minWeight_le (by decide) hCard (by decide) ?_
  intro p hp hNot
  by_contra! h
  obtain ⟨hPrime,h11⟩ := hPr p hp
  exact hNot (primes_before_41 ⟨p,h⟩ hPrime h11)

set_option maxRecDepth 8192 in
private theorem fewer_than_fifteen_without_eleven {s : Finset ℕ} (hc : s.card ≤ 14)
    (hPr : ∀ p ∈ s, p.Prime ∧ 11 ≤ p) (h11 : 11 ∉ s) :
    weightLimit < ∏ p ∈ s, weight p := by
  have hTail (p : ℕ) (hp : p ∈ s) (hNot : p ∉ withoutEleven) : 67 ≤ p := by
    by_contra! h
    obtain ⟨hPrime,hp11⟩ := hPr p hp
    rcases primes_before_67 ⟨p,h⟩ hPrime hp11 with he | he
    · exact h11 (he ▸ hp)
    · exact hNot he
  exact (by decide +kernel : weightLimit < minWeight 14 67 withoutEleven).trans_le
    (minWeight_le (by decide) hc (by decide) hTail)

set_option maxRecDepth 8192 in
private theorem prefix_in_pool {s : Finset ℕ} {q : ℕ} (hc : s.card = 11)
    (hPr : ∀ p ∈ s, p.Prime ∧ 11 ≤ p) (hq : q ∈ s) (hMax : ∀ p ∈ s, p ≤ q)
    (hWeight : (∏ p ∈ s, weight p) < weightLimit) : s.erase q ⊆ required ∪ restPool := by
  intro p hp
  obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp hp
  obtain ⟨hPrime,h11⟩ := hPr p hMem
  by_cases h73 : p < 73
  · rcases primes_before_79 ⟨p,by omega⟩ hPrime h11 with he | he
    · exact he
    · change p = 73 at he
      omega
  · exfalso
    have hpq := lt_of_le_of_ne (hMax p hMem) hNe
    have h79 : 79 ≤ q := by
      by_contra! h
      obtain ⟨hQPr,hQ11⟩ := hPr q hq
      rcases primes_before_79 ⟨q,h⟩ hQPr hQ11 with he | he
      · have hb : ∀ a ∈ required ∪ restPool, a ≤ 71 := by decide
        have hq71 : q ≤ 71 := hb q he
        omega
      · change q = 73 at he
        omega
    let tail := (s.erase q).erase p
    have hCount : tail.card ≤ 9 := by
      simpa only [tail,Finset.card_erase_of_mem hp,Finset.card_erase_of_mem hq,hc] using
        (show (11 : ℕ)-1-1 ≤ 9 by decide)
    have hNine := nine_factor_bound hCount
      (fun a ha => hPr a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)))
    have hpos : 0 ≤ minWeight 9 41 firstEight := by decide +kernel
    have hpWeight := weight_mono (by decide : 0 < (73 : ℕ)) (show 73 ≤ p by omega)
    have hqWeight := weight_mono (by decide : 0 < (79 : ℕ)) h79
    have hInside := mul_le_mul hpWeight hNine hpos (weight_nonneg p)
    have hOutside := mul_le_mul hqWeight hInside
      (mul_nonneg (weight_nonneg 73) hpos) (weight_nonneg q)
    have hLimit : weightLimit < weight 79 * (weight 73 * minWeight 9 41 firstEight) :=
      by decide +kernel
    change _ ≤ weight q * (weight p * ∏ a ∈ (s.erase q).erase p, weight a) at hOutside
    rw [Finset.mul_prod_erase (s.erase q) weight hp,Finset.mul_prod_erase s weight hq] at hOutside
    exact lt_asymm hWeight (hLimit.trans_le hOutside)

private theorem products_positive {s : Finset ℕ} (hp : ∀ p ∈ s, 2 ≤ p) :
    0 < primeProduct s ∧ 0 < predProduct s := by
  constructor
  · exact Finset.prod_pos fun p h => by have := hp p h; omega
  · exact Finset.prod_pos fun p h => by have := hp p h; omega

private theorem product_as_quotient {s : Finset ℕ} (hp : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, weight p) = (predProduct s : ℚ)/(primeProduct s : ℚ) := by
  unfold primeProduct predProduct
  simp only [Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p h
  have hp1 : 1 ≤ p := (by decide : 1 ≤ 2).trans (hp p h)
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [Nat.cast_sub hp1]
  change 1-(p : ℚ)⁻¹=((p : ℚ)-1)/(p : ℚ)
  field_simp [hpn] <;> ring

private theorem totient_ratio {m : ℕ} (hm : 0 < m)
    (hp : ∀ p ∈ m.primeFactors, 2 ≤ p) :
    (m : ℚ)/m.totient =
      (primeProduct m.primeFactors : ℚ)/(predProduct m.primeFactors : ℚ) := by
  have hR := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, weight p at hR
  rw [product_as_quotient hp] at hR
  have hM : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨hP,hD⟩ := products_positive hp
  have hpQ : (primeProduct m.primeFactors : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hdQ : (predProduct m.primeFactors : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hR]
  field_simp [hM,hpQ,hdQ] <;> ring

private def lowerGap (p d : ℕ) : ℕ := 16180339*d-10000000*p

private def upperGap (p d : ℕ) : ℕ := 16180341*d-10000000*p

private def emptyInterval (s : Finset ℕ) : Prop :=
  let p := primeProduct (required ∪ s)
  let d := predProduct (required ∪ s)
  0 < lowerGap p d ∧ 0 < upperGap p d ∧
    (16180339*d-1)/lowerGap p d ≤ (16180341*d)/upperGap p d

private instance (s : Finset ℕ) : Decidable (emptyInterval s) := by
  unfold emptyInterval
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem interval_certificate : ∀ s ∈ restPool.powersetCard 5, emptyInterval s := by
  decide +kernel

private theorem last_prime_interval {p d q : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (ha : 0 < lowerGap p d) (hb : 0 < upperGap p d)
    (hLo : (16180339 / 10000000 : ℚ) < ((p*q : ℕ) : ℚ)/((d*(q-1) : ℕ) : ℚ))
    (hHi : ((p*q : ℕ) : ℚ)/((d*(q-1) : ℕ) : ℚ) < (16180341 / 10000000 : ℚ)) :
    (16180341*d)/upperGap p d < q ∧ q ≤ (16180339*d-1)/lowerGap p d := by
  have hPos : (0 : ℚ) < ((d*(q-1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hd (show 0 < q-1 by omega)
  have hScale : (0 : ℚ) < 10000000 := by norm_num
  have hL : 16180339*(d*(q-1)) < (p*q)*10000000 := by
    exact_mod_cast (div_lt_div_iff₀ hScale hPos).mp hLo
  have hU : (p*q)*10000000 < 16180341*(d*(q-1)) := by
    exact_mod_cast (div_lt_div_iff₀ hPos hScale).mp hHi
  have hM : (p*q)*10000000=(10000000*p)*q := by ac_rfl
  have hExpand (c : ℕ) : c*(d*(q-1))=(c*d)*q-c*d := by
    rw [← Nat.mul_assoc,Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [hM,hExpand] at hL hU
  have hLeft : lowerGap p d*q < 16180339*d := by
    unfold lowerGap
    rw [Nat.sub_mul]
    omega
  have hRight : 16180341*d < upperGap p d*q := by
    unfold upperGap
    rw [Nat.sub_mul]
    omega
  constructor
  · by_contra! h
    have hd' := (Nat.le_div_iff_mul_le hb).mp h
    rw [mul_comm q] at hd'
    omega
  · apply (Nat.le_div_iff_mul_le ha).mpr
    rw [mul_comm q]
    omega

private theorem eleven_impossible {m : ℕ} (hm : 0 < m)
    (hPr : ∀ p ∈ m.primeFactors, p.Prime ∧ 11 ≤ p) (hc : m.primeFactors.card = 11)
    (hLo : (16180339 / 10000000 : ℚ) < (m : ℚ)/m.totient)
    (hHi : (m : ℚ)/m.totient < 16180341 / 10000000) : False := by
  let s := m.primeFactors
  have hWeight : (∏ p ∈ s, weight p) < weightLimit := weight_below_limit hm hLo
  have hs : s.Nonempty := Finset.card_pos.mp (by change 0 < m.primeFactors.card; omega)
  let q := s.max' hs
  have hq : q ∈ s := Finset.max'_mem s hs
  have hMax (p : ℕ) (hp : p ∈ s) : p ≤ q := Finset.le_max' s p hp
  let t := s.erase q
  have hSmall : t ⊆ required ∪ restPool := prefix_in_pool hc hPr hq hMax hWeight
  have hRequired : required ⊆ s := required_subset hc hPr hWeight
  have hqOut : q ∉ required := by
    intro hqIn
    have hLe : ∀ p ∈ required, p ≤ 23 := by decide
    have hSub : s ⊆ required := by
      intro p hp
      have h := (hMax p hp).trans (hLe q hqIn)
      obtain ⟨hP,h11⟩ := hPr p hp
      exact primes_before_29 ⟨p,by omega⟩ hP h11
    have hd := Finset.card_le_card hSub
    change m.primeFactors.card ≤ required.card at hd
    rw [hc,show required.card=5 by decide] at hd
    omega
  have hWithin : required ⊆ t :=
    fun p hp => Finset.mem_erase.mpr ⟨fun he => hqOut (he ▸ hp),hRequired hp⟩
  let u := t \ required
  have htCard : t.card=10 := by
    rw [show t=s.erase q from rfl,Finset.card_erase_of_mem hq,show s.card=11 from hc]
  have huCard : u.card=5 := by
    rw [show u=t\required from rfl,Finset.card_sdiff_of_subset hWithin,htCard,
      show required.card=5 by decide]
  have huSub : u ⊆ restPool := by
    intro p hp
    obtain ⟨ht,hNot⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp (hSmall ht)).resolve_left hNot
  have hEq : required ∪ u = t := by
    ext p
    simp only [u,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hp | hp)
      · exact hWithin hp
      · exact hp.1
    · intro hp
      by_cases hm : p ∈ required
      · exact Or.inl hm
      · exact Or.inr ⟨hp,hm⟩
  have hCert := interval_certificate u (Finset.mem_powersetCard.mpr ⟨huSub,huCard⟩)
  simp only [emptyInterval,hEq] at hCert
  obtain ⟨ha,hb,hEmpty⟩ := hCert
  have hNum : primeProduct s=primeProduct t*q := by
    calc
      _ = q*primeProduct t := (Finset.mul_prod_erase s id hq).symm
      _ = _ := Nat.mul_comm _ _
  have hDen : predProduct s=predProduct t*(q-1) := by
    calc
      _ = (q-1)*predProduct t := (Finset.mul_prod_erase s (fun a => a-1) hq).symm
      _ = _ := Nat.mul_comm _ _
  have hRatio := totient_ratio hm (fun p hp => (hPr p hp).1.two_le)
  change (m : ℚ)/m.totient = (primeProduct s : ℚ)/(predProduct s : ℚ) at hRatio
  rw [hNum,hDen] at hRatio
  rw [hRatio] at hLo hHi
  have hd := (products_positive (s := t)
    (fun p hp => (hPr p (Finset.mem_of_mem_erase hp)).1.two_le)).2
  obtain ⟨hFloor,hCeil⟩ := last_prime_interval (hPr q hq).1.two_le hd ha hb hLo hHi
  exact (not_le_of_gt hFloor) (hCeil.trans hEmpty)

/-- Counterexamples divisible by eleven would require at least twelve distinct primes. -/
def H1 : Prop := ∀ r : ℕ, 13 ≤ r → ∀ m ∈ M r,
  ¬ 2 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → 11 ∣ m → 12 ≤ m.primeFactors.card → 3 ∣ m

/-- Without eleven the support must have at least fifteen primes. -/
def H2 : Prop := ∀ r : ℕ, 17 ≤ r → ∀ m ∈ M r,
  ¬ 2 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → 15 ≤ m.primeFactors.card → 3 ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a065657_R1_H2_R1_H2_R1.H2 := by
  intro hOne hTwo r hr m hm h2 h5 h7 hCard
  by_contra h3
  have hPr (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ 11 ≤ p :=
    primes_at_least_eleven h2 h3 h5 h7 hp
  have hDigits : 8 ≤ r := digit_minimum hm (by decide : 0 < (11 : ℕ)) hCard
    (fun p hp => (hPr p hp).2) (by decide)
  obtain ⟨hLo,hHi⟩ := ratio_bounds hm hDigits
  have hmpos : 0 < m := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hm.1
  have hNoEleven : m.primeFactors.card ≠ 11 := fun h => eleven_impossible hmpos hPr h hLo hHi
  by_cases h11 : 11 ∣ m
  · have hCard12 : 12 ≤ m.primeFactors.card := by omega
    have hDigits13 : 13 ≤ r := digit_minimum hm (by decide : 0 < (11 : ℕ)) hCard12
      (fun p hp => (hPr p hp).2) (by decide)
    exact h3 (hOne r hDigits13 m hm h2 h5 h7 h11 hCard12)
  · have hNot : 11 ∉ m.primeFactors := fun h => h11 (Nat.dvd_of_mem_primeFactors h)
    have hCard15 : 15 ≤ m.primeFactors.card := by
      by_contra! h
      exact lt_asymm (weight_below_limit hmpos hLo)
        (fewer_than_fifteen_without_eleven (by omega) hPr hNot)
    have hLarge (p : ℕ) (hp : p ∈ m.primeFactors) : 13 ≤ p := by
      obtain ⟨hpPrime,hpMin⟩ := hPr p hp
      by_contra! h
      rcases (show p=11 ∨ p=12 by omega) with he | he
      · exact hNot (he ▸ hp)
      · exact (by decide : ¬ (12 : ℕ).Prime) (he ▸ hpPrime)
    have hDigits17 : 17 ≤ r := digit_minimum hm (by decide : 0 < (13 : ℕ)) hCard15 hLarge (by decide)
    exact h3 (hTwo r hDigits17 m hm h2 h5 h7 h11 hCard15)

end OMA.R_oeis_a065657_R1_H2_R1_H2_R1_H2_R1
