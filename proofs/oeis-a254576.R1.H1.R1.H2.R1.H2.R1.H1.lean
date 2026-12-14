import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step H1 (bounded branch, omega(p-2) <= 96) of oeis-a254576.R1.H1.R1.H2.R1.H2.R1

Credit: @El-Mallakh

Set n = p - 2. The hypotheses (p prime, p % 96 = 1, Squarefree n, 3 ∤ n, 5 ∤ n,
5 <= omega(n) <= 96) force every prime factor of n to be >= 7. For squarefree n,
Euler's product formula gives phi(n)/n = ∏_{q | n} (1 - 1/q), which is smallest
when the prime factors are the smallest admissible primes. Let Bset be the 96
smallest primes >= 7, namely 7, 11, 13, ..., 523. Exact integer arithmetic gives

    16808 * ∏_{q in Bset} q  <  3 * 16807 * ∏_{q in Bset} (q - 1),

i.e. ∏_{q in Bset} (1 - 1/q) > 16808 / (3 * 16807) = 0.33335317...  Since
omega(n) >= 5 and each prime factor is >= 7 we have n >= 7^5 = 16807, hence
(n + 1)/n <= 16808/16807. So if p - 1 = 3 phi(n) (equivalently n + 1 = 3 phi(n))
then 3 phi(n) = 3 n * (phi(n)/n) > n * 16808/16807 = n (1 + 1/16807) >= n + 1,
a contradiction. Therefore p - 1 ≠ 3 phi(p - 2). The density cut is sharp at 96:
adjoining the 97th prime 541 drops the product below 1/3, which is exactly where
the sibling H2 lane (rigid tail omega >= 97, 2^97 ∣ p - 1) begins.
-/

namespace OMA.A254576W96

open Finset

/-- The 96 smallest primes >= 7; the largest is 523. -/
def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]

/-- Bset is the finset of those 96 primes. -/
def Bset : Finset ℕ := smallPrimes.toFinset

lemma nodup96 : smallPrimes.Nodup := by decide +kernel

lemma card96 : Bset.card = 96 := by decide +kernel

lemma bounds96 : ∀ q ∈ Bset, 7 ≤ q ∧ q ≤ 523 := by decide +kernel

/-- 541 is the first prime >= 7 missing from Bset: Bset contains every prime in [7, 541). -/
lemma covers96 : ∀ q < 541, 7 ≤ q → q ∉ Bset → ¬ q.Prime := by decide +kernel

/-- Exact integer form of the density cut over the list of 96 primes. -/
lemma density_ineq_list :
    16808 * smallPrimes.prod < 3 * 16807 * (smallPrimes.map (· - 1)).prod := by
  decide +kernel

/-- The same cut rewritten over the finset Bset. -/
lemma density_ineq : 16808 * ∏ q ∈ Bset, q < 3 * 16807 * ∏ q ∈ Bset, (q - 1) := by
  have h1 : ∏ q ∈ Bset, q = smallPrimes.prod := by
    rw [Bset, List.prod_toFinset _ nodup96, List.map_id']
  have h2 : ∏ q ∈ Bset, (q - 1) = (smallPrimes.map (· - 1)).prod := by
    rw [Bset, List.prod_toFinset _ nodup96]
  rw [h1, h2]; exact density_ineq_list

/-- Any finite set S of integers >= 7 satisfying the integer cut has
    ∏_{q in S} (1 - 1/q) > 16808 / (3 * 16807) in the rationals. -/
lemma prod_gt_threshold (S : Finset ℕ) (h7 : ∀ q ∈ S, 7 ≤ q)
    (hn : 16808 * ∏ q ∈ S, q < 3 * 16807 * ∏ q ∈ S, (q - 1)) :
    (16808 : ℚ) / (3 * 16807) < ∏ q ∈ S, (1 - (q : ℚ)⁻¹) := by
  have h : ∏ q ∈ S, (1 - (q : ℚ)⁻¹) = ((∏ q ∈ S, (q - 1) : ℕ) : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h7 := h7 q hq
    have : (q : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hpos : (0 : ℚ) < ((∏ q ∈ S, q : ℕ) : ℚ) :=
    Nat.cast_pos.2 (Finset.prod_pos fun q hq => by have := h7 q hq; omega)
  rw [h, div_lt_div_iff₀ (by norm_num) hpos]
  have hn' : 16808 * ∏ q ∈ S, q < (∏ q ∈ S, (q - 1)) * (3 * 16807) := by linarith
  exact_mod_cast hn'

lemma Bset_prod_gt : (16808 : ℚ) / (3 * 16807) < ∏ q ∈ Bset, (1 - (q : ℚ)⁻¹) :=
  prod_gt_threshold Bset (fun q hq => (bounds96 q hq).1) density_ineq

/-- Minimality: among all finsets T of primes >= 7 with at most 96 elements, the
    product ∏ (1 - 1/q) is smallest at Bset (the 96 smallest such primes). The
    pivot is 541: elements of Bset \ T are <= 523 < 541 while elements of T \ Bset
    are >= 541, and |T \ Bset| <= |Bset \ T| because |T| <= 96 = |Bset|. -/
lemma min_at_96_smallest (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 7 ≤ q) (hc : T.card ≤ 96) :
    ∏ q ∈ Bset, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  have g0 : ∀ q : ℕ, 7 ≤ q → (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := fun q hq => by
    have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hB : ∏ q ∈ Bset \ T, (1 - (q : ℚ)⁻¹) ≤ (1 - (541 : ℚ)⁻¹) ^ (Bset \ T).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => g0 q (bounds96 q (mem_sdiff.1 hq).1).1) fun q hq => ?_
    have h := bounds96 q (mem_sdiff.1 hq).1
    have : (541 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ 541))
    linarith
  have hTB : (1 - (541 : ℚ)⁻¹) ^ (T \ Bset).card ≤ ∏ q ∈ T \ Bset, (1 - (q : ℚ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
    obtain ⟨hqT, hqB⟩ := mem_sdiff.1 hq
    have h541 : 541 ≤ q := by
      by_contra hlt
      exact covers96 q (by omega) (hT q hqT).2 hqB (hT q hqT).1
    have : (q : ℚ)⁻¹ ≤ (541 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast h541)
    linarith
  have hcard : (T \ Bset).card ≤ (Bset \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T Bset
    have h2 := Finset.card_sdiff_add_card_inter Bset T
    rw [Finset.inter_comm] at h2
    have := card96
    omega
  have hpow : (1 - (541 : ℚ)⁻¹) ^ (Bset \ T).card ≤ (1 - (541 : ℚ)⁻¹) ^ (T \ Bset).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hI : (0 : ℚ) ≤ ∏ q ∈ Bset ∩ T, (1 - (q : ℚ)⁻¹) :=
    Finset.prod_nonneg fun q hq => g0 q (bounds96 q (mem_inter.1 hq).1).1
  rw [← Finset.prod_inter_mul_prod_sdiff Bset T, ← Finset.prod_inter_mul_prod_sdiff T Bset,
    Finset.inter_comm T Bset]
  exact mul_le_mul_of_nonneg_left (hB.trans (hpow.trans hTB)) hI

/-- The H1 statement, proved by the density cut. -/
theorem main : ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
    (p - 2).primeFactors.card ≤ 96 → p - 1 ≠ Nat.totient (p - 2) * 3 := by
  intro p hp hs h3 h5c h96 h5 hc heq
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hs h3 h5c h5 hc heq
  have hn0 : n ≠ 0 := hs.ne_zero
  have hT : ∀ q ∈ n.primeFactors, q.Prime ∧ 7 ≤ q := fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    refine ⟨hqp, ?_⟩
    by_contra hlt
    have hq7 : q < 7 := by omega
    have h2 := hqp.two_le
    interval_cases q
    · omega
    · exact h3 hqd
    · exact absurd hqp (by norm_num)
    · exact h5 hqd
    · exact absurd hqp (by norm_num)
  have hbig : 16807 ≤ n := by
    have h1 : 7 ^ n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun q hq => (hT q hq).2
    rw [Nat.prod_primeFactors_of_squarefree hs] at h1
    have h2 : 7 ^ 5 ≤ 7 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h5c
    omega
  have hphi := Nat.totient_eq_mul_prod_factors n
  have hk := (Bset_prod_gt.trans_le (min_at_96_smallest _ hT hc))
  have hnq : (16807 : ℚ) ≤ n := by exact_mod_cast hbig
  have hlt : ((n : ℚ) + 1) < 3 * (n.totient : ℚ) := by
    rw [hphi]
    have h1 : (n : ℚ) * (16808 / (3 * 16807)) < n * ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) :=
      mul_lt_mul_of_pos_left hk (by linarith)
    linarith
  have : n + 1 < 3 * n.totient := by exact_mod_cast hlt
  omega

end OMA.A254576W96

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.A254576W96.main
-- omega(p-2) <= 96 density kill (reduction #229050); exact rational arithmetic; lint ok.
