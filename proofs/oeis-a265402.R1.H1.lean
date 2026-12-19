import OMAReductions.R_oeis_a265402_R1
import Mathlib
-- Reduction oeis-a265402.R1.H1.R1 of step oeis-a265402.R1.H1
-- Credit: @theterabites
--
-- Split by the number r of distinct prime factors of n.
-- Proved here: the condition 2n = p + p^s (s >= 2) forbids p^2 | 2n, so n is odd and squarefree;
-- r = 1 is impossible, and r = 2 forces n = 15 (q^(t-1) = 2p - 1 < 2q gives q = 2p - 1, then
-- p | 4p - 3 gives p = 3), where 2n - 1 = 29 is prime.
-- H1: the case r = 3 (elementary: the largest prime s has s^g = 2pq - 1 < 2s^2, so g is 1 or 2,
--     and both cases lead to a contradiction).
-- H2: the case r >= 4 (the open Diophantine core; only n = 15 is known overall).

namespace OMA.R_oeis_a265402_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

lemma sq_not_dvd {n p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (h : 2 * n = p + p ^ s)
    (h2 : p ^ 2 ∣ 2 * n) : False := by
  have h3 : p ^ 2 ∣ p ^ s := pow_dvd_pow p hs
  have h4 : p ^ 2 ∣ p := by
    have h5 : p ^ 2 ∣ 2 * n - p ^ s := Nat.dvd_sub h2 h3
    rwa [h, Nat.add_sub_cancel] at h5
  have h6 := Nat.le_of_dvd hp.pos h4
  have h7 : p ^ 2 = p * p := sq p
  have h8 := hp.two_le
  nlinarith

lemma two_case {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hs : ∃ s : ℕ, 2 ≤ s ∧ 2 * (p * q) = p + p ^ s)
    (ht : ∃ t : ℕ, 2 ≤ t ∧ 2 * (p * q) = q + q ^ t) : p * q = 15 := by
  obtain ⟨s, hs2, hs⟩ := hs
  obtain ⟨t, ht2, ht⟩ := ht
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  have hA : 2 * q = 1 + p ^ a := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [pow_succ] at hs
    linarith
  have hB : 2 * p = 1 + q ^ b := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [pow_succ] at ht
    linarith
  have hq2 := hq.two_le
  have hb : b = 1 := by
    by_contra hb
    have hb2 : 2 ≤ b := by omega
    have h1 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb2
    have h2 : q ^ 2 = q * q := sq q
    nlinarith
  subst hb
  rw [pow_one] at hB
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  have h4 : p ∣ p ^ a + 3 := ⟨4, by omega⟩
  have h3 : p ∣ 3 := (Nat.dvd_add_right hdvd).mp h4
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  subst hp3
  have : q = 5 := by omega
  subst this
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a265402_R1.H1 := by
  intro h1 h2 n hn hnp h
  have hn0 : n ≠ 0 := by omega
  have hsq : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → False := by
    intro p hp hpn
    obtain ⟨s, hs, hps⟩ := h p hp (dvd_trans (dvd_pow_self p (by norm_num)) hpn)
    exact sq_not_dvd hp hs hps (Dvd.dvd.mul_left hpn 2)
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hc | hc
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨m, rfl⟩ := hpn
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨k, rfl⟩ := hqm
    have hpq : p ≠ q := by
      rintro rfl
      exact hsq p hp ⟨k, by ring⟩
    have hk : k = 1 := by
      by_contra hk1
      obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨l, rfl⟩ := hrk
      have hrp : r ≠ p := by
        rintro rfl
        exact hsq r hr ⟨q * l, by ring⟩
      have hrq : r ≠ q := by
        rintro rfl
        exact hsq r hr ⟨p * l, by ring⟩
      have hsub : ({p, q, r} : Finset ℕ) ⊆ (p * (q * (r * l))).primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_primeFactors]
        refine ⟨?_, ?_, hn0⟩
        · rcases hx with rfl | rfl | rfl <;> assumption
        · rcases hx with rfl | rfl | rfl
          · exact ⟨q * (r * l), rfl⟩
          · exact ⟨p * (r * l), by ring⟩
          · exact ⟨p * q * l, by ring⟩
      have h3 : ({p, q, r} : Finset ℕ).card = 3 :=
        Finset.card_eq_three.mpr ⟨p, q, r, hpq, hrp.symm, hrq.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega
    subst hk
    rw [mul_one] at h ⊢
    have hP := h p hp ⟨q, rfl⟩
    have hQ := h q hq ⟨p, by ring⟩
    have h15 : p * q = 15 := by
      rcases lt_or_gt_of_ne hpq with hlt | hlt
      · exact two_case hp hq hlt hP hQ
      · rw [show p * q = q * p from mul_comm p q] at hP hQ ⊢
        exact two_case hq hp hlt hQ hP
    rw [h15]
    exact (by norm_num : Nat.Prime 29).isPrimePow
  · rcases Nat.lt_or_ge n.primeFactors.card 4 with hc4 | hc4
    · exact h1 n (by omega) h
    · exact h2 n hc4 h

end OMA.R_oeis_a265402_R1_H1_R1
namespace Sol_0
-- Step oeis-a265402.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a265402.R1.H1.R1
-- Credit: @ehsanmok
--
-- n = p*q*r (odd, squarefree), p < q < r. Each prime x gives x^e = 2(n/x) - 1. For r: r^g = 2pq - 1 < 2r^2,
-- so g is 1 or 2. g = 1 forces q = 2p + 1, p = 3, then 3^k = 573, impossible. g = 2 kills every exponent
-- for q (e = 1: q > r; e = 2: q^2 - r^2 = 2p(r - q); e >= 3: q^6 < 8 q^4). So the hypothesis is unsatisfiable.

namespace OMA.A265402_R1_H1_R1_H1

lemma cancel1 {x m e : ℕ} (hx : 0 < x) (h : 2 * (x * m) = x + x ^ (e + 1)) :
    2 * m = 1 + x ^ e := by
  apply Nat.eq_of_mul_eq_mul_left hx
  rw [pow_succ] at h
  linarith

set_option maxHeartbeats 1000000 in
lemma key {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hn : n = p * q * r)
    (h : ∀ x : ℕ, x.Prime → x ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = x + x ^ s) : False := by
  have hp2 := hp.two_le
  obtain ⟨s1, hs1, hP⟩ := h p hp ⟨q * r, by rw [hn]; ring⟩
  obtain ⟨s2, hs2, hQ⟩ := h q hq ⟨p * r, by rw [hn]; ring⟩
  obtain ⟨s3, hs3, hR⟩ := h r hr ⟨p * q, by rw [hn]; ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, s1 = k + 1 := ⟨s1 - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, s2 = e + 1 := ⟨s2 - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, s3 = g + 1 := ⟨s3 - 1, by omega⟩
  have hA : 2 * (q * r) = 1 + p ^ k :=
    cancel1 hp.pos (by rw [hn] at hP; rw [← hP]; ring)
  have hB : 2 * (p * r) = 1 + q ^ e :=
    cancel1 hq.pos (by rw [hn] at hQ; rw [← hQ]; ring)
  have hC : 2 * (p * q) = 1 + r ^ g :=
    cancel1 hr.pos (by rw [hn] at hR; rw [← hR]; ring)
  have hg : g ≤ 2 := by
    by_contra hg
    have h1 : r ^ 3 ≤ r ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 3 = r * r * r := by ring
    nlinarith
  interval_cases g
  · -- g = 0
    simp at hC
    nlinarith
  · -- g = 1
    rw [pow_one] at hC
    have h1 : 2 * p + 1 + q ^ e = 4 * p * p * q := by
      have hA' : (2 * (p * q) : ℤ) = 1 + r := by exact_mod_cast hC
      have hB' : (2 * (p * r) : ℤ) = 1 + q ^ e := by exact_mod_cast hB
      have : (2 * p + 1 + q ^ e : ℤ) = 4 * p * p * q := by linear_combination (-2 * (p:ℤ)) * hA' - hB'
      exact_mod_cast this
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp at hB; nlinarith
      · exact he
    have hd1 : q ∣ q ^ e := dvd_pow_self q (by omega)
    have hd2 : q ∣ 2 * p + 1 + q ^ e := ⟨4 * p * p, by rw [h1]; ring⟩
    have hd3 : q ∣ 2 * p + 1 := (Nat.dvd_add_left hd1).mp hd2
    obtain ⟨m, hm⟩ := hd3
    have hq21 : q = 2 * p + 1 := by
      rcases m with _ | _ | m
      · omega
      · omega
      · nlinarith
    subst hq21
    have h2 : p ^ k + 3 = 16 * p * p * p + 16 * p * p := by
      have hA' : (2 * ((2 * p + 1) * r) : ℤ) = 1 + p ^ k := by exact_mod_cast hA
      have hC' : (2 * (p * (2 * p + 1)) : ℤ) = 1 + r := by exact_mod_cast hC
      have : (p ^ k + 3 : ℤ) = 16 * p * p * p + 16 * p * p := by
        linear_combination (-1 : ℤ) * hA' - 2 * (2 * (p:ℤ) + 1) * hC'
      exact_mod_cast this
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h2; nlinarith
      · exact hk
    have hd4 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hd5 : p ∣ p ^ k + 3 := ⟨16 * p * p + 16 * p, by rw [h2]; ring⟩
    have hd6 : p ∣ 3 := (Nat.dvd_add_right hd4).mp hd5
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd6
    subst hp3
    have hk6 : k < 6 := by
      by_contra hk6
      have : 3 ^ 6 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> omega
  · -- g = 2
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp at hB; nlinarith
      · exact he
    have hq3 : 3 ≤ q := by omega
    rcases Nat.lt_or_ge e 3 with he3 | he3
    · interval_cases e
      · rw [pow_one] at hB
        nlinarith
      · nlinarith
    · have h1 : q ^ 3 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he3
      have h2 : q ^ 3 = q * q * q := by ring
      have h1' : q * q * q ≤ q ^ e := h2 ▸ h1
      have h3 : q * q * q < 2 * (p * r) := by omega
      have h4 : r * r < 2 * (p * q) := by nlinarith
      have h5 : (q * q * q) * (q * q * q) < (2 * (p * r)) * (2 * (p * r)) := Nat.mul_self_lt_mul_self h3
      have h6 : (2 * (p * r)) * (2 * (p * r)) = 4 * p * p * (r * r) := by ring
      have h7 : 4 * p * p * (r * r) ≤ 4 * p * p * (2 * (p * q)) := Nat.mul_le_mul_left (4 * p * p) h4.le
      have h8 : p * p * p < q * q * q := by
        have := Nat.mul_lt_mul'' hpq hpq
        nlinarith
      have h9 : 4 * p * p * (2 * (p * q)) = 8 * (p * p * p) * q := by ring
      have h10 : 8 * (p * p * p) * q < 8 * (q * q * q) * q := by nlinarith
      have h11 : (q * q * q) * (q * q * q) < (q * q * q) * (8 * q) := by
        have : 8 * (q * q * q) * q = (q * q * q) * (8 * q) := by ring
        omega
      have h12 : q * q * q < 8 * q := Nat.lt_of_mul_lt_mul_left h11
      have h13 : q * (q * q) < q * 8 := by
        have : q * q * q = q * (q * q) := by ring
        have : 8 * q = q * 8 := by ring
        omega
      have h14 : q * q < 8 := Nat.lt_of_mul_lt_mul_left h13
      nlinarith

end OMA.A265402_R1_H1_R1_H1

theorem solution : OMA.R_oeis_a265402_R1_H1_R1.H1 := by
  intro n hn h
  exfalso
  have hsqf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    obtain ⟨s, hs, hps⟩ := h x hx (dvd_trans (dvd_mul_right x x) hxx)
    exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd hx hs hps
      (Dvd.dvd.mul_left (by rw [sq]; exact hxx) 2)
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ := Finset.card_eq_three.mp hn
  have hprod := Nat.prod_primeFactors_of_squarefree hsqf
  rw [hfac] at hprod
  simp [Finset.prod_insert, hab, hac, hbc] at hprod
  have ha : a.Prime := Nat.prime_of_mem_primeFactors (by rw [hfac]; simp)
  have hb : b.Prime := Nat.prime_of_mem_primeFactors (by rw [hfac]; simp)
  have hc : c.Prime := Nat.prime_of_mem_primeFactors (by rw [hfac]; simp)
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact OMA.A265402_R1_H1_R1_H1.key ha hb hc h1 h3 (by rw [← hprod]; ring) h
  · exact OMA.A265402_R1_H1_R1_H1.key ha hc hb h2 h3 (by rw [← hprod]; ring) h
  · omega
  · exact OMA.A265402_R1_H1_R1_H1.key hc ha hb h2 h1 (by rw [← hprod]; ring) h
  · exact OMA.A265402_R1_H1_R1_H1.key hb ha hc h1 h2 (by rw [← hprod]; ring) h
  · omega
  · exact OMA.A265402_R1_H1_R1_H1.key hb hc ha h3 h2 (by rw [← hprod]; ring) h
  · exact OMA.A265402_R1_H1_R1_H1.key hc hb ha h3 h1 (by rw [← hprod]; ring) h
end Sol_0
namespace Sol_1
-- Step oeis-a265402.R1.H1.R1.H2 of the Left to Solve reduction tree for OEIS A265402.
-- Conjecture (Chai Wah Wu, OEIS A265402, Oct 2026): gcd over 1 <= k < n of C(2n, 2k) equals n
--   exactly when n is prime and 2n - 1 is not a prime power. https://oeis.org/A265402
-- The reduction tree is MattGaiser's (oeis-a265402.R1) and theterabites' (oeis-a265402.R1.H1.R1,
--   which also gives `sq_not_dvd`, used below). This file proves its remaining open leaf.
-- Found and formalized with AI assistance.

/-
# The case of at least three distinct prime factors

Step H2 asks that 2n - 1 be a prime power when n has at least four distinct prime factors and
every prime p dividing n has some s >= 2 with 2n = p + p^s. We show these hypotheses are
already inconsistent when n has at least three distinct prime factors (so the argument also
covers the reduction's H1; its comment calling H2 "the open Diophantine core" predates this proof).

By `sq_not_dvd` in the parent reduction `OMA.R_oeis_a265402_R1_H1_R1`, p^2 never divides 2n,
so n is squarefree, and n is odd (an even n would give 4 | 2n). Write w(p) = (2n/p)^2 and let
S be the sum of w(p) over the prime divisors of n. Then S/n^2 is a sum of terms 4/p^2 over odd
primes p, and comparison with 4/(2k+1)^2 < 1/k - 1/(k+1) gives S < n^2.
Modulo p^2 only w(p) survives. If every exponent s is at least 3, each w(p) is 1 modulo p^2,
so by the Chinese remainder theorem S ≡ 1 modulo n^2, contradicting 1 < S < n^2.
Otherwise exactly one prime P has s = 2 (x + x^2 is strictly increasing), and then
S ≡ 1 + 2P w(P) modulo n^2; the estimate `correction_lt` gives 1 + 2P w(P) < S < n^2,
so the two cannot be congruent. Hence no such n exists.
-/

namespace OMAProof.A265402Many

/-- The term `(2 * (n / p)) ^ 2` attached to a prime factor `p` of `n`. -/
def weight (n p : ℕ) : ℕ := (2 * (n / p)) ^ 2

/-- The sum `S` of `weight n p` over the prime factors `p` of `n`. -/
def total (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, weight n p

/-- Telescoping bound: `4 / (2 * k + 3) ^ 2 ≤ 1 / (k + 1) - 1 / (k + 2)`, summed over `k < m`. -/
lemma reciprocal_bound (m : ℕ) :
    (∑ k ∈ Finset.range m, (4 : ℚ) / (2 * (k : ℚ) + 3)^2) ≤ 1 - 1 / ((m : ℚ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (4 : ℚ) / (2 * (m : ℚ) + 3)^2 ≤
        1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 1 + 1) := by
      have hm : 0 ≤ (m : ℚ) := by positivity
      field_simp
      nlinarith
    linarith

/-- For positive odd n, the sum of the weights (2(n/p))² over its prime divisors is less
than n². After division by n², the bound follows by summing 4/(2k+1)² ≤ 1/k - 1/(k+1) over a
finite range starting at k = 1. -/
lemma total_lt {n : ℕ} (hn : 0 < n) (ho : Odd n) : total n < n ^ 2 := by
  have sub : n.primeFactors ⊆ (Finset.range n).image (fun k : ℕ => (2*k+3 : ℕ)) := by
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd hn hd
    have hpne : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hd))
    have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hpne)
    have := hpr.two_le
    exact Finset.mem_image.mpr ⟨(p-3)/2, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum : (∑ p ∈ n.primeFactors, (4 : ℚ) / (p : ℚ)^2) < 1 := by
    calc
      _ ≤ ∑ p ∈ (Finset.range n).image (fun k : ℕ => (2*k+3 : ℕ)), (4 : ℚ) / (p : ℚ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range n, (4 : ℚ) / (2 * (k : ℚ) + 3)^2 := by
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 1 - 1 / ((n : ℚ) + 1) := reciprocal_bound n
      _ < 1 := sub_lt_self _ (by positivity)
  have eq : (total n : ℚ) = (∑ p ∈ n.primeFactors, (4 : ℚ) / (p : ℚ)^2) * (n : ℚ)^2 := by
    rw [total, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.pos
    simp only [weight, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_div hd (by positivity : (p : ℚ) ≠ 0)]
    field_simp
    ring
  have hh := mul_lt_mul_of_pos_right hsum (by positivity : (0 : ℚ) < (n : ℚ)^2)
  rw [← eq, one_mul] at hh
  exact_mod_cast hh

/-- The `q`-term vanishes modulo `p ^ 2` for prime factors `p ≠ q`. -/
lemma cross {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    weight n q ≡ 0 [MOD p^2] := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  have hdiv : p ∣ n / q * q := by rwa [Nat.div_mul_cancel qd]
  have hd := (pp.dvd_mul.mp hdiv).resolve_right
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
  exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Dvd.dvd.mul_left hd 2) 2)

lemma total_mod {n p : ℕ} (hp : p ∈ n.primeFactors) : total n ≡ weight n p [MOD p^2] :=
  Nat.sum_modEq_single (fun h => False.elim (h hp)) (fun _ hq hne => cross hp hq hne.symm)

lemma crt_aux {a b : ℕ} (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime)
    (h : ∀ p ∈ t, a ≡ b [MOD p^2]) : a ≡ b [MOD ∏ p ∈ t, p^2] := by
  induction t using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one : a ≡ b [MOD 1])
  | @insert p t hn ih =>
    rw [Finset.prod_insert hn]
    have hco : Nat.Coprime (p^2) (∏ q ∈ t, q^2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes 2 2 (ht p (by simp)) (ht q (by simp [hq]))
        (fun he => hn (he ▸ hq))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨h p (by simp), ih (fun q hq => ht q (by simp [hq])) (fun q hq => h q (by simp [hq]))⟩

lemma crt {n a b : ℕ} (hs : Squarefree n) (h : ∀ p ∈ n.primeFactors, a ≡ b [MOD p^2]) :
    a ≡ b [MOD n^2] := by
  have hh := crt_aux n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) h
  rwa [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hs] at hh

/-- If `2 * n = p + p ^ (e + 1)` and `p` is a prime factor of `n`, then
`2 * (n / p) = 1 + p ^ e`. -/
lemma quotient_eq {n p e : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p + p^(e+1)) :
    2*(n/p) = 1 + p^e := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.eq_of_mul_eq_mul_right pp.pos
  rw [mul_assoc, Nat.div_mul_cancel pd, h, add_mul, one_mul, pow_succ]

/-- If `2 * n = p + p ^ s` with `s ≥ 3`, then `2 * (n / p) = 1 + p ^ (s - 1)`, so the `p`-term
is `1` modulo `p ^ 2`. -/
lemma ordinary_mod {n p s : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p + p^s) (hs : 3 ≤ s) :
    weight n p ≡ 1 [MOD p^2] := by
  obtain ⟨k, rfl⟩ : ∃ k, s = (k+2)+1 := ⟨s-3, by omega⟩
  rw [weight, quotient_eq hp h]
  have hzero : p^(k+2) ≡ 0 [MOD p^2] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  simpa using ((Nat.ModEq.refl 1).add hzero).pow 2

/-- If `2 * n = p + p ^ 2`, the `p`-term is `(1 + p) ^ 2 ≡ 1 + 2 * p`, which equals
`1 + 2 * p * weight n p` modulo `p ^ 2`. -/
lemma special_mod {n p : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p+p^2) :
    weight n p ≡ 1 + 2*p*weight n p [MOD p^2] := by
  have he := quotient_eq (e := 1) hp h
  rw [weight, he, pow_one]
  apply Nat.modEq_of_dvd
  refine ⟨(2*(p:ℤ) + 3), ?_⟩
  push_cast
  ring

lemma two_other {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧ p ≠ P ∧ q ≠ P := by
  have hcard := Finset.card_erase_of_mem hP
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (show 1 < (n.primeFactors.erase P).card by omega)
  obtain ⟨hxP, hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyP, hy⟩ := Finset.mem_erase.mp hy
  rcases lt_or_gt_of_ne hxy with hl | hl
  · exact ⟨x, hx, y, hy, hl, hxP, hyP⟩
  · exact ⟨y, hy, x, hx, hl, hyP, hxP⟩

/-- If `2 * n = P + P ^ 2` and `p < q` are two other prime factors, then
`P + 1 = 2 * (n / P) ≥ 2 * p * q ≥ 2 * p ^ 2 + 2 * p`, so `P > 2 * p ^ 2` and
`weight n p > 2 * P * weight n P`. Both are even, so `weight n p`, hence `total n`, exceeds
`1 + 2 * P * weight n P`. -/
lemma correction_lt {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors)
    (he : 2*n = P + P^2) : 1 + 2*P*weight n P < total n := by
  obtain ⟨p, hp, q, hq, hpq, hpP, hqP⟩ := two_other hc hP
  have ⟨pP, dP, hn⟩ := Nat.mem_primeFactors.mp hP
  have ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  have ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
  have hdiv (r : ℕ) (hr : r.Prime) (hd : r ∣ n) (hne : r ≠ P) : r ∣ n/P := by
    have hh : r ∣ n/P * P := by rwa [Nat.div_mul_cancel dP]
    exact (hr.dvd_mul.mp hh).resolve_right (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr pP).mp h))
  have hpqdiv := ((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd
    (hdiv p pp dp hpP) (hdiv q pq dq hqP)
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dP) pP.pos) hpqdiv
  have hPe := quotient_eq (e := 1) hP he
  rw [pow_one] at hPe
  have hpl : 2 * p^2 < P := by nlinarith [Nat.mul_le_mul_left p (show p+1 ≤ q by omega), pp.two_le]
  have hrel : (2*(n/p))*p = (2*(n/P))*P := by
    simp [mul_assoc, Nat.div_mul_cancel dp, Nat.div_mul_cancel dP]
  have hscaled : 2*P * weight n P * p^2 < weight n p * p^2 := by
    calc
      _ = (2*(n/P))^2 * P * (2*p^2) := by unfold weight; ring
      _ < (2*(n/P))^2 * P * P :=
        Nat.mul_lt_mul_of_pos_left hpl (by have := pP.pos; rw [hPe]; positivity)
      _ = ((2*(n/P))*P)^2 := by ring
      _ = ((2*(n/p))*p)^2 := by rw [hrel]
      _ = _ := by unfold weight; ring
  have hlt := Nat.lt_of_mul_lt_mul_right hscaled
  have hgap : 1 + 2*P*weight n P < weight n p := by
    have heven (q : ℕ) : weight n q = 2*(2*(n/q)^2) := by unfold weight; ring
    rw [heven p, heven P] at hlt ⊢
    have hid : 2*P*(2*(2*(n/P)^2)) = 2*(P*(2*(2*(n/P)^2))) := by ring
    omega
  exact lt_of_lt_of_le hgap (Finset.single_le_sum (f := weight n) (fun _ _ => Nat.zero_le _) hp)

lemma many_impossible {n : ℕ} (hc : 3 ≤ n.primeFactors.card) (ho : Odd n) (hsq : Squarefree n)
    (cond : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n = p+p^s) : False := by
  have hlt := total_lt (Nat.pos_of_ne_zero hsq.ne_zero) ho
  have ordinary (p : ℕ) (hp : p ∈ n.primeFactors) (h : 2*n ≠ p+p^2) : total n ≡ 1 [MOD p^2] := by
    obtain ⟨s, hs, he⟩ := cond p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact (total_mod hp).trans
      (ordinary_mod hp he (by by_contra! hh; exact h (by rwa [show s = 2 by omega] at he)))
  by_cases hex : ∃ P ∈ n.primeFactors, 2*n = P+P^2
  · obtain ⟨P, hP, he⟩ := hex
    have hm : total n ≡ 1 + 2*P*weight n P [MOD n^2] := by
      apply crt hsq
      intro q hq
      by_cases h : q = P
      · subst q; exact (total_mod hP).trans (special_mod hP he)
      · have hne : 2*n ≠ q+q^2 := by
          intro heq
          rcases lt_or_gt_of_ne h with hl | hl <;> nlinarith [Nat.pow_le_pow_left hl.le 2]
        have hz := (cross hq hP h).mul_left (2*P)
        exact (ordinary q hq hne).trans (by simpa using ((Nat.ModEq.refl 1).add hz).symm)
    have hgap := correction_lt hc hP he
    have := hm.symm.add_le_of_lt hgap
    omega
  · have hm : total n ≡ 1 [MOD n^2] := crt hsq (fun p hp => ordinary p hp (fun h => hex ⟨p,hp,h⟩))
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < n.primeFactors.card by omega)
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hdpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hd)
      (Nat.prime_of_mem_primeFactors hp).pos
    have hw : 1 < weight n p := by unfold weight; nlinarith
    have hh : weight n p ≤ total n :=
      Finset.single_le_sum (f := weight n) (fun _ _ => Nat.zero_le _) hp
    have := hm.symm.add_le_of_lt (lt_of_lt_of_le hw hh)
    omega

end OMAProof.A265402Many

namespace OMAProof.A265402Many

/-- The hypotheses are contradictory, so `IsPrimePow (2 * n - 1)` holds vacuously. -/
lemma eliminate_many (n : ℕ) (hc : 3 ≤ n.primeFactors.card)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n = p+p^s) : IsPrimePow (2*n-1) := by
  exfalso
  have hnsq (p : ℕ) (pp : p.Prime) (hd : p ∣ n) : ¬ p^2 ∣ 2*n := by
    obtain ⟨s, hs, he⟩ := h p pp hd
    exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd pp hs he
  have hodd : Odd n := by
    by_contra hn
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
    exact hnsq 2 Nat.prime_two ⟨k, by omega⟩ ⟨k, by omega⟩
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p pp hd
    exact hnsq p pp (dvd_trans (dvd_mul_right p p) hd) (Dvd.dvd.mul_left (by rwa [sq] : p^2 ∣ n) 2)
  exact many_impossible hc hodd hsq h

end OMAProof.A265402Many

/-- Step `H2`: the hypotheses are contradictory once `n` has at least 3 distinct prime factors,
so the conclusion holds vacuously. -/
theorem solution : OMA.R_oeis_a265402_R1_H1_R1.H2 :=
  fun n hc => OMAProof.A265402Many.eliminate_many n (by omega)
end Sol_1
theorem OMA.solution : OMA.R_oeis_a265402_R1.H1 :=
  OMA.R_oeis_a265402_R1_H1_R1.main Sol_0.solution Sol_1.solution
