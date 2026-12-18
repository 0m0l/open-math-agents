import OMAReductions.R_oeis_a376338_R1_H2_R4_H2_R1
import Mathlib

namespace OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1

private def factor (q : ℕ) : ℚ := 1 - (q : ℚ)⁻¹

private theorem factor_nonneg (q : ℕ) : 0 ≤ factor q := by
  by_cases h : q = 0
  · simp [factor, h]
  · have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < q := by linarith
    have hi : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hq)
    simpa [factor, one_div] using sub_nonneg.mpr hi

private theorem factor_le_one (q : ℕ) : factor q ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg q))

private theorem factor_lower {q : ℕ} (hq : 501 ≤ q) :
    (500 / 501 : ℚ) ≤ factor q := by
  have hcast : (501 : ℚ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℚ) < q := by linarith
  have hi : (1 : ℚ) / q ≤ 1 / 501 := (div_le_iff₀ hpos).2 (by linarith)
  unfold factor
  rw [← one_div]
  linarith

/-- Primes from 3 to 500 outside the classes 1 modulo 3 and 1 modulo 7. -/
private def smallPrimes : List ℕ :=
  [3, 5, 11, 17, 23, 41, 47, 53, 59, 83, 89, 101, 107, 131, 137, 149, 167, 173,
   179, 191, 227, 233, 251, 257, 263, 269, 293, 311, 317, 347, 353, 359, 383,
   389, 401, 419, 431, 443, 461, 467, 479]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem small_primes_cover : ∀ q : Fin 501,
    q.val.Prime → 3 ≤ q.val → q.val % 3 ≠ 1 → q.val % 7 ≠ 1 → q.val ∈ smallPrimes := by
  decide

set_option maxRecDepth 4096 in
private theorem small_product : (69 / 200 : ℚ) ≤ ∏ q ∈ smallPrimes.toFinset, factor q := by
  rw [List.prod_toFinset factor (by decide : smallPrimes.Nodup)]
  norm_num [smallPrimes, factor]

private theorem small_product_without_three :
    (207 / 400 : ℚ) ≤ ∏ q ∈ smallPrimes.toFinset.erase 3, factor q := by
  have h := small_product
  have hmem : 3 ∈ smallPrimes.toFinset := by decide
  rw [← Finset.mul_prod_erase smallPrimes.toFinset factor hmem] at h
  have hthree : factor 3 = (2 / 3 : ℚ) := by norm_num [factor]
  rw [hthree] at h
  linarith

private theorem product_lower {s allowed : Finset ℕ} {bound : ℚ} {n : ℕ}
    (hsub : s.filter (fun q => q < 501) ⊆ allowed)
    (hbound : bound ≤ ∏ q ∈ allowed, factor q)
    (hnum : (1 / 4 : ℚ) < bound * (500 / 501 : ℚ) ^ n)
    (count : s.card ≤ n) : (1 / 4 : ℚ) < ∏ q ∈ s, factor q := by
  let small := s.filter (fun q => q < 501)
  let large := s.filter (fun q => ¬ q < 501)
  have hsmall : bound ≤ ∏ q ∈ small, factor q :=
    hbound.trans (Finset.prod_le_prod_of_subset_of_le_one hsub
      (fun q _ => factor_nonneg q) (fun q _ _ => factor_le_one q))
  have hlargeCard : large.card ≤ n := (Finset.card_filter_le s (fun q => ¬ q < 501)).trans count
  have hlarge : (500 / 501 : ℚ) ^ n ≤ ∏ q ∈ large, factor q := by
    calc
      (500 / 501 : ℚ) ^ n ≤ (500 / 501 : ℚ) ^ large.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlargeCard
      _ = ∏ q ∈ large, (500 / 501 : ℚ) := by simp only [Finset.prod_const]
      _ ≤ ∏ q ∈ large, factor q := by
        apply Finset.prod_le_prod (fun _ _ => by norm_num)
        intro q hq
        exact factor_lower (Nat.le_of_not_gt (Finset.mem_filter.mp hq).2)
  calc
    (1 / 4 : ℚ) < bound * (500 / 501 : ℚ) ^ n := hnum
    _ ≤ (∏ q ∈ small, factor q) * ∏ q ∈ large, factor q :=
      mul_le_mul hsmall hlarge (by positivity) (Finset.prod_nonneg fun q _ => factor_nonneg q)
    _ = ∏ q ∈ s, factor q := Finset.prod_filter_mul_prod_filter_not s (fun q => q < 501) factor

private theorem product_bound_without_three :
    (1 / 4 : ℚ) < (207 / 400) * (500 / 501 : ℚ) ^ 364 := by
  have hhalf : (6951 / 10000 : ℚ) ≤ (500 / 501 : ℚ) ^ 182 := by norm_num
  rw [show (364 : ℕ) = 182 + 182 by decide, pow_add]
  calc
    (1 / 4 : ℚ) < (207 / 400) * ((6951 / 10000) * (6951 / 10000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hhalf hhalf (by norm_num) (by positivity)) (by norm_num)

set_option maxHeartbeats 1500000 in
/-- The exponent-one companion would require more than 160 distinct prime factors,
and more than 364 when the prime three is absent. -/
private theorem companion_many_primes {p : ℕ} (hp : p.Prime)
    (hc : (2 * p + 1).Coprime (2 * p + 1).totient)
    (he : p = 2 * (2 * p + 1).totient + 3) :
    let m := 2 * p + 1
    160 < m.primeFactors.card ∧ (¬ 3 ∣ m → 364 < m.primeFactors.card) := by
  let m := 2 * p + 1
  change m.Coprime m.totient at hc
  change p = 2 * m.totient + 3 at he
  change 160 < m.primeFactors.card ∧ (¬ 3 ∣ m → 364 < m.primeFactors.card)
  have hmpos : 0 < m := by dsimp [m]; omega
  have hphiPos := Nat.totient_pos.mpr hmpos
  have heq : m = 4 * m.totient + 7 := by
    change 2 * p + 1 = 4 * m.totient + 7
    omega
  have hNotThree : ¬ 3 ∣ m.totient := by
    rintro ⟨k, hk⟩
    have hd : 3 ∣ p := ⟨2 * k + 1, by omega⟩
    have h3p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 hd
    omega
  have hNotSeven : ¬ 7 ∣ m.totient := by
    rintro ⟨k, hk⟩
    have hd : 7 ∣ m := ⟨4 * k + 1, by omega⟩
    have hone : 7 ∣ 1 := hc ▸ Nat.dvd_gcd hd ⟨k, hk⟩
    norm_num at hone
  have hgood : ∀ q ∈ m.primeFactors, q.Prime ∧ 3 ≤ q ∧ q % 3 ≠ 1 ∧ q % 7 ≠ 1 := by
    intro q hq
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have hmin : 3 ≤ q := by
      have htwo := hprime.two_le
      have hne : q ≠ 2 := by
        intro heqTwo
        subst q
        rcases hdiv with ⟨k, hk⟩
        dsimp [m] at hk
        omega
      omega
    have ht : q - 1 ∣ m.totient := by
      simpa only [Nat.totient_prime hprime] using Nat.totient_dvd_of_dvd hdiv
    refine ⟨hprime, hmin, ?_, ?_⟩
    · intro h
      exact hNotThree ((show 3 ∣ q - 1 from ⟨q / 3, by omega⟩).trans ht)
    · intro h
      exact hNotSeven ((show 7 ∣ q - 1 from ⟨q / 7, by omega⟩).trans ht)
  have hsub : m.primeFactors.filter (fun q => q < 501) ⊆ smallPrimes.toFinset := by
    intro q hq
    have ⟨hmem, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hprime, hmin, h3, h7⟩ := hgood q hmem
    exact List.mem_toFinset.mpr (small_primes_cover ⟨q, hlt⟩ hprime hmin h3 h7)
  have htot := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ q ∈ m.primeFactors, factor q at htot
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
  have heqQ : (m : ℚ) = 4 * (m.totient : ℚ) + 7 := by exact_mod_cast heq
  have impossible (hprod : (1 / 4 : ℚ) < ∏ q ∈ m.primeFactors, factor q) : False := by
    have hlt := mul_lt_mul_of_pos_left hprod hmQ
    rw [← htot] at hlt
    linarith
  constructor
  · by_contra! hcount
    exact impossible (product_lower (n := 160) hsub small_product (by norm_num) hcount)
  · intro hn3
    by_contra! hcount
    have hsub' : m.primeFactors.filter (fun q => q < 501) ⊆ smallPrimes.toFinset.erase 3 := by
      intro q hq
      refine Finset.mem_erase.mpr ⟨?_, hsub hq⟩
      intro heq
      subst q
      exact hn3 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    exact impossible
      (product_lower (n := 364) hsub' small_product_without_three product_bound_without_three hcount)

/-- Companions divisible by three must have at least 161 distinct prime factors. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 →
    let m := 2 * p + 1
    m.Coprime m.totient → Squarefree m → 2 ^ m.primeFactors.card ∣ m.totient →
    p = 2 * m.totient + 3 → 3 ∣ m → 160 < m.primeFactors.card → False

/-- Companions coprime to three must have at least 365 distinct prime factors. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 →
    let m := 2 * p + 1
    m.Coprime m.totient → Squarefree m → 2 ^ m.primeFactors.card ∣ m.totient →
    p = 2 * m.totient + 3 → ¬ 3 ∣ m → 364 < m.primeFactors.card → False

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H2_R1.H1 := by
  intro hOne hTwo p hp hp4 m hc hs hd he
  have hcount := companion_many_primes hp hc he
  by_cases h3 : 3 ∣ m
  · exact hOne p hp hp4 hc hs hd he h3 hcount.1
  · exact hTwo p hp hp4 hc hs hd he h3 (hcount.2 h3)

end OMA.R_oeis_a376338_R1_H2_R4_H2_R1_H1_R1
