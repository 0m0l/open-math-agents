import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1

/-!
# An odd-factor count and a two-divisor bound below a square

Write x = k + 1 and retain the integers n in (k*x, x^2) with minFac(n)^5 ≥ x^2.
The first estimate asks for more than a third of these integers to have odd Ω,
counting prime factors with multiplicity. The second asks that at most a third
are divisible by a*b with 2 ≤ a,b < x^(4/5), allowing a = b.
It uses only divisibility tests after the initial sieve.

For a composite n with odd Ω, write n = p*t with p its least prime
factor. Then t is composite. Put q = minFac(t). Since p ≤ q and p*q^2 ≤ n,
the cut on p forces q^5 < x^4. Thus the second count includes every
such composite. Subtracting the counts gives a positive lower bound for
the number of primes. The range 9 ≤ k ≤ 80 is discharged here.
-/

namespace OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R2

open Finset

/-- A one-sided parity estimate for the sifted interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 81 ≤ k →
    let R := (Ioo (k * (k + 1)) ((k + 1)^2)).filter (fun n => (k + 1)^2 ≤ n.minFac^5)
    R.card < 3 * (R.filter (fun n => n.primeFactorsList.length % 2 = 1)).card

/-- An upper bound for positions hit by a pair of small divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, 81 ≤ k →
    let R := (Ioo (k * (k + 1)) ((k + 1)^2)).filter (fun n => (k + 1)^2 ≤ n.minFac^5)
    let B := (Icc 2 k).filter (fun d => d^5 < (k + 1)^4)
    3 * (R.filter (fun n => ∃ a ∈ B, ∃ b ∈ B, a*b ∣ n)).card ≤ R.card

lemma prime_to_wheel {k p : ℕ} (hk : 9 ≤ k) (hl : k * (k + 1) < p) (hp : p.Prime) :
    (p % 6 = 1 ∨ p % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p := by
  have hkp : k < p := by nlinarith
  have aux (q : ℕ) (hq : q.Prime) (hqk : q ≤ k) : ¬ q ∣ p :=
    fun hd => (lt_of_le_of_lt hqk hkp).ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  have h2 := aux 2 Nat.prime_two (by omega)
  have h3 := aux 3 Nat.prime_three (by omega)
  exact ⟨by omega, fun q hq _ hqk => aux q hq hqk⟩

lemma in_band {k q : ℕ} (h : 2 ≤ q) (hb : q^5 < (k+1)^4) :
    q ∈ (Icc 2 k).filter (fun d => d^5 < (k + 1)^4) := by
  have hq : q ≤ k := by
    by_contra! hgt
    exact (not_le_of_gt hb) ((Nat.pow_le_pow_right (Nat.succ_pos k)
      (by decide : 4 ≤ 5)).trans (Nat.pow_le_pow_left hgt 5))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h,hq⟩, hb⟩

lemma two_small {k n : ℕ} (hk : 81 ≤ k)
    (hi : n ∈ Ioo (k * (k + 1)) ((k + 1)^2)) (hcut : (k + 1)^2 ≤ n.minFac^5)
    (hlen : 3 ≤ n.primeFactorsList.length) :
    let B := (Icc 2 k).filter (fun d => d^5 < (k + 1)^4)
    ∃ a ∈ B, ∃ b ∈ B, a*b ∣ n := by
  have hu := (mem_Ioo.mp hi).2
  have hl : k + 1 < n := by nlinarith [(mem_Ioo.mp hi).1]
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, he⟩ : p ∣ n := Nat.minFac_dvd n
  have ht : t ≠ 0 := by intro e; rw [e, mul_zero] at he; omega
  have hl2 : 2 ≤ ArithmeticFunction.cardFactors t := by
    have hm := ArithmeticFunction.cardFactors_mul hp.ne_zero ht
    rw [← he, ArithmeticFunction.cardFactors_apply_prime hp] at hm
    change 3 ≤ ArithmeticFunction.cardFactors n at hlen
    omega
  have ht1 : t ≠ 1 := by intro e; rw [e, ArithmeticFunction.cardFactors_one] at hl2; omega
  have ht2 : ¬ t.Prime := by
    intro h
    rw [ArithmeticFunction.cardFactors_apply_prime h] at hl2
    omega
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime ht1
  have hd : p*q ∣ n := by rw [he]; exact Nat.mul_dvd_mul_left p (Nat.minFac_dvd t)
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_trans (dvd_mul_left q p) hd)
  have hsq : q^2 ≤ t := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero ht) ht2
  have hb : q^5 < (k+1)^4 := by
    by_contra! hge
    have hbad : ((k+1)^2)^5 ≤ n^5 := by
      calc
        ((k+1)^2)^5 = (k+1)^2 * ((k+1)^4)^2 := by ring
        _ ≤ p^5 * (q^5)^2 := Nat.mul_le_mul hcut (Nat.pow_le_pow_left hge 2)
        _ = (p*q^2)^5 := by ring
        _ ≤ n^5 := Nat.pow_le_pow_left ((Nat.mul_le_mul_left p hsq).trans_eq he.symm) 5
    exact (not_le_of_gt (Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0))) hbad
  exact ⟨p, in_band hp.two_le ((Nat.pow_le_pow_left hpq 5).trans_lt hb),
    q, in_band hq.two_le hb, hd⟩

-- Check each witness using a common multiple of the possible least prime factors.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma small (k : ℕ) (hk : 9 ≤ k) (hu : k ≤ 80) :
    ∃ p ∈ Ioo (k * (k + 1)) ((k + 1)^2), p.Prime := by
  let D : ℕ := 32433859254793982911622772305630400
  have covers (q : ℕ) (hl : 2 ≤ q) (hb : q ≤ 80) : q ∣ D := by
    dsimp only [D]
    interval_cases q <;> decide +kernel
  suffices ∃ p ∈ Ioo (k * (k + 1)) ((k + 1)^2), Nat.gcd p D = 1 by
    obtain ⟨p, hi, hg⟩ := this
    obtain ⟨hl, hh⟩ := mem_Ioo.mp hi
    have hp : 1 < p := by nlinarith
    refine ⟨p, hi, ?_⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega) hn
    have hq := (Nat.minFac_prime hp.ne').two_le
    have htop : p.minFac ≤ k := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (covers _ hq (htop.trans hu))
    rw [hg] at hd
    exact (by omega : p.minFac ≠ 1) (Nat.eq_one_of_dvd_one hd)
  let w : List ℕ := [
    97, 113, 137, 157, 191, 211, 241, 277, 307, 347, 383, 421,
    463, 509, 557, 601, 653, 709, 757, 821, 877, 937, 997, 1061,
    1123, 1193, 1277, 1361, 1409, 1483, 1567, 1657, 1723, 1811, 1901, 1987,
    2081, 2179, 2267, 2357, 2459, 2551, 2657, 2767, 2879, 2971, 3083, 3203,
    3307, 3433, 3541, 3671, 3793, 3907, 4049, 4177, 4297, 4423, 4561, 4703,
    4831, 4973, 5113, 5261, 5407, 5557, 5701, 5857, 6007, 6163, 6323, 6481]
  refine ⟨w.getD (k-9) 0, ?_⟩
  simp only [mem_Ioo, w, D]
  interval_cases k <;> decide +kernel

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H2 := by
  intro hOdd hPairs k hk
  suffices ∃ p ∈ Ioo (k * (k + 1)) ((k + 1)^2), p.Prime by
    obtain ⟨p, hi, hp⟩ := this
    obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
    exact ⟨p, hl, hu, prime_to_wheel hk hl hp⟩
  rcases Nat.lt_or_ge k 81 with h | h
  · exact small k hk (by omega)
  let R := (Ioo (k * (k + 1)) ((k + 1)^2)).filter (fun n => (k + 1)^2 ≤ n.minFac^5)
  let B := (Icc 2 k).filter (fun d => d^5 < (k + 1)^4)
  let O := R.filter (fun n => n.primeFactorsList.length % 2 = 1)
  let U := R.filter (fun n => ∃ a ∈ B, ∃ b ∈ B, a*b ∣ n)
  have ho : R.card < 3 * O.card := hOdd k h
  have hu : 3 * U.card ≤ R.card := hPairs k h
  have hlt : U.card < O.card := by omega
  obtain ⟨n, hn, hnu⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hr, hodd⟩ := mem_filter.mp hn
  obtain ⟨hi, hcut⟩ := mem_filter.mp hr
  refine ⟨n, hi, ArithmeticFunction.cardFactors_eq_one_iff_prime.mp ?_⟩
  change n.primeFactorsList.length = 1
  by_contra he
  exact hnu (mem_filter.mpr ⟨hr, two_small h hi hcut (by omega)⟩)

end OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R2
