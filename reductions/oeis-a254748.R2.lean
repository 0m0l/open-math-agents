import OMAStatements.S_oeis_a254748
import Mathlib

/-! Reduction oeis-a254748.R2 of A254748: perfect numbers have no superdivisor.

`R1` reduced the target to `R1.H1` (every perfect number is even) and `R1.H2` (Euclid-Euler).
This file splits the odd case of `R1.H1` by the number of distinct prime factors.  Proved here,
for an odd perfect `n` with `ω n ≤ 2`: writing `n = ∏ p ∈ n.primeFactors, p ^ n.factorization p`
and `σ₁ n = ∏ p ∈ n.primeFactors, (∑ i ≤ n.factorization p, p ^ i)` (both Mathlib lemmas),
each factor satisfies `S p * (p - 1) + 1 = p ^ (a + 1)`, and `σ₁ n = 2 n` gives

* one prime: `2 p ^ a (p - 1) + 1 = p * p ^ a`, so `p ^ a (p - 2) = -1`, false for `p ≥ 3`;
* two primes: `2 p ^ a q ^ b (p - 1) (q - 1) = (p * p ^ a - 1) (q * q ^ b - 1)`, hence
  `p q p ^ a q ^ b - 2 p ^ a q ^ b (p - 1)(q - 1) = p * p ^ a + q * q ^ b - 1 ≥ 5`, while the
  left side is `- p ^ a q ^ b ((p - 2)(q - 2) - 2) ≤ -1` because distinct odd primes give
  `(p - 2)(q - 2) ≥ 3`.

What remains: `H2`, that no odd perfect number has at least three distinct prime factors (the
classical hard case), and `H1`, Euclid-Euler (already proved as `oeis-a254748.R1.H2`). -/

namespace OMA.R_oeis_a254748_R2

open scoped ArithmeticFunction.sigma

/-- Every even perfect number is a zerosuperdivisor number (A254748's second half; Euclid-Euler
plus the congruence analysis in `oeis-a254748.R1`). -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Even n →
  OMA.S_oeis_a254748.IsZeroSuperdivisor n

/-- No odd perfect number has at least three distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Odd n →
  3 ≤ n.primeFactors.card → False

variable {n p q a b : ℕ}

private lemma sum_divisors_eq (n : ℕ) (hn : 1 < n)
    (hperf : n.properDivisors.sum (fun d => d) = n) :
    ∑ d ∈ n.divisors, d = 2 * n := by
  have hdiv : n.divisors = insert n n.properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, hlt⟩
    · rintro (rfl | ⟨hd, _⟩)
      · exact ⟨dvd_refl _, by omega⟩
      · exact ⟨hd, by omega⟩
  rw [hdiv, Finset.sum_insert (by simp [Nat.mem_properDivisors])]
  omega

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨k, rfl⟩ := ho
  have := hp.two_le
  omega

private lemma geom_nat {p a : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) + 1 = p ^ (a + 1) := by
  have h := geom_sum_mul_of_one_le (x := p) hp (a + 1)
  have h1 : 1 ≤ p ^ (a + 1) := one_le_pow₀ hp
  omega

private lemma geom_int {p a : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i) * ((p : ℤ) - 1) + 1 = (p : ℤ) ^ (a + 1) := by
  have h := geom_sum_mul (x := (p : ℤ)) (a + 1)
  linarith

private lemma cast_sum {p a : ℕ} :
    ((∑ i ∈ Finset.range (a + 1), p ^ i : ℕ) : ℤ) = ∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i := by
  push_cast
  rfl

private lemma one_prime_core {p a : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hS : (∑ i ∈ Finset.range (a + 1), p ^ i) = 2 * p ^ a) : False := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hpo
  have hgZ := geom_int (p := p) (a := a) hp1
  rw [← cast_sum] at hgZ
  have hSz : ((∑ i ∈ Finset.range (a + 1), p ^ i : ℕ) : ℤ) = 2 * (p : ℤ) ^ a := by
    rw [hS]; push_cast; ring
  rw [hSz] at hgZ
  have hpow : (p : ℤ) ^ (a + 1) = (p : ℤ) * (p : ℤ) ^ a := by rw [pow_succ]; ring
  have hP : (1 : ℤ) ≤ (p : ℤ) ^ a := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp1
    exact one_le_pow₀ h1
  have hp3z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have hkey : (1 : ℤ) ≤ (p : ℤ) ^ a * ((p : ℤ) - 2) := by
    have h2 : (1 : ℤ) ≤ (p : ℤ) - 2 := by linarith
    exact mul_le_mul hP h2 (by norm_num) (by linarith)
  nlinarith [hgZ, hpow, hkey]

private lemma two_prime_core {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q)
    (hS : (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i)
        = 2 * (p ^ a * q ^ b)) : False := by
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hpo
  have hq3 : 3 ≤ q := three_le_of_prime_odd hq hqo
  have hpq5 : 5 ≤ p ∨ 5 ≤ q := by
    obtain ⟨kp, hkp⟩ := hpo
    obtain ⟨kq, hkq⟩ := hqo
    omega
  have hg1 : (∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i) * ((p : ℤ) - 1) + 1
      = (p : ℤ) * (p : ℤ) ^ a := by
    have hpow1 : (p : ℤ) ^ (a + 1) = (p : ℤ) * (p : ℤ) ^ a := by rw [pow_succ]; ring
    have h := geom_int (p := p) (a := a) hp1
    rw [hpow1] at h
    exact h
  have hg2 : (∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i) * ((q : ℤ) - 1) + 1
      = (q : ℤ) * (q : ℤ) ^ b := by
    have hpow2 : (q : ℤ) ^ (b + 1) = (q : ℤ) * (q : ℤ) ^ b := by rw [pow_succ]; ring
    have h := geom_int (p := q) (a := b) hq1
    rw [hpow2] at h
    exact h
  have hSz : (∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i) * (∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i)
      = 2 * ((p : ℤ) ^ a * (q : ℤ) ^ b) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hS
    push_cast at h
    exact h
  have hP : (1 : ℤ) ≤ (p : ℤ) ^ a := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp1
    exact one_le_pow₀ h1
  have hQ : (1 : ℤ) ≤ (q : ℤ) ^ b := by
    have h1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
    exact one_le_pow₀ h1
  have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have hqz : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have h3z : (3 : ℤ) ≤ ((p : ℤ) - 2) * ((q : ℤ) - 2) := by
    rcases hpq5 with h5 | h5
    · have hp5 : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast h5
      have hp2 : (3 : ℤ) ≤ (p : ℤ) - 2 := by linarith
      have hq2 : (1 : ℤ) ≤ (q : ℤ) - 2 := by linarith
      exact mul_le_mul hp2 hq2 (by norm_num) (by linarith)
    · have hq5 : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast h5
      have hp2 : (1 : ℤ) ≤ (p : ℤ) - 2 := by linarith
      have hq2 : (3 : ℤ) ≤ (q : ℤ) - 2 := by linarith
      exact mul_le_mul hp2 hq2 (by norm_num) (by linarith)
  have hmain : 2 * ((p : ℤ) ^ a * (q : ℤ) ^ b) * (((p : ℤ) - 1) * ((q : ℤ) - 1))
      = (p : ℤ) * (p : ℤ) ^ a * ((q : ℤ) * (q : ℤ) ^ b)
        - ((p : ℤ) * (p : ℤ) ^ a + (q : ℤ) * (q : ℤ) ^ b) + 1 := by
    have hmul : (∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i)
        * (∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i) * (((p : ℤ) - 1) * ((q : ℤ) - 1))
        + (((∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i)) * ((p : ℤ) - 1)
          + ((∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i)) * ((q : ℤ) - 1)) + 1
        = (p : ℤ) * (p : ℤ) ^ a * ((q : ℤ) * (q : ℤ) ^ b) := by
      have hL : ((∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i) * ((p : ℤ) - 1) + 1)
          * ((∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i) * ((q : ℤ) - 1) + 1)
          = (∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i)
            * (∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i) * (((p : ℤ) - 1) * ((q : ℤ) - 1))
            + (((∑ i ∈ Finset.range (a + 1), (p : ℤ) ^ i)) * ((p : ℤ) - 1)
              + ((∑ i ∈ Finset.range (b + 1), (q : ℤ) ^ i)) * ((q : ℤ) - 1)) + 1 := by ring
      rw [← hL, hg1, hg2]
    rw [hSz] at hmul
    linarith
  have hident : (p : ℤ) * (p : ℤ) ^ a * ((q : ℤ) * (q : ℤ) ^ b)
      - 2 * ((p : ℤ) ^ a * (q : ℤ) ^ b) * (((p : ℤ) - 1) * ((q : ℤ) - 1))
      = -(((p : ℤ) ^ a * (q : ℤ) ^ b) * (((p : ℤ) - 2) * ((q : ℤ) - 2) - 2)) := by ring
  have hPQpos : (0 : ℤ) < (p : ℤ) ^ a * (q : ℤ) ^ b := by nlinarith [hP, hQ]
  have hPQ1 : (1 : ℤ) ≤ (p : ℤ) ^ a * (q : ℤ) ^ b := Int.add_one_le_iff.mpr hPQpos
  have hkey : (1 : ℤ) ≤ ((p : ℤ) ^ a * (q : ℤ) ^ b) * (((p : ℤ) - 2) * ((q : ℤ) - 2) - 2) := by
    have h2 : (1 : ℤ) ≤ ((p : ℤ) - 2) * ((q : ℤ) - 2) - 2 := by linarith
    exact mul_le_mul hPQ1 h2 (by norm_num) (by linarith)
  have hpP : (3 : ℤ) ≤ (p : ℤ) * (p : ℤ) ^ a := by
    exact mul_le_mul hpz hP (by norm_num) (by linarith)
  have hqQ : (3 : ℤ) ≤ (q : ℤ) * (q : ℤ) ^ b := by
    exact mul_le_mul hqz hQ (by norm_num) (by linarith)
  linarith [hmain, hident, hkey, hpP, hqQ]

private lemma no_low (n : ℕ) (hperf : OMA.S_oeis_a254748.IsPerfect n) (ho : Odd n)
    (hcard : n.primeFactors.card ≤ 2) : False := by
  obtain ⟨hn1, hprop⟩ := hperf
  have hn0 : n ≠ 0 := by omega
  have hsig : ∑ d ∈ n.divisors, d = 2 * n := sum_divisors_eq n hn1 hprop
  rw [Nat.sum_divisors hn0] at hsig
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn0
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hempty, Finset.prod_empty] at hsig
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpo : Odd p := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp_mem)
    rw [hp_eq] at hsig hnprod
    simp only [Finset.prod_singleton] at hsig hnprod
    have hS : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) = 2 * p ^ n.factorization p := by
      rw [← hnprod]
      exact hsig
    exact one_prime_core hpp hpo hS
  · obtain ⟨p, q, hpq, hp_eq⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; simp
    have hq_mem : q ∈ n.primeFactors := by rw [hp_eq]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpo : Odd p := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp_mem)
    have hqo : Odd q := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hq_mem)
    rw [hp_eq] at hsig hnprod
    simp only [Finset.prod_pair hpq] at hsig hnprod
    have hS : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)
        * (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i)
        = 2 * (p ^ n.factorization p * q ^ n.factorization q) := by
      rw [← hnprod]
      exact hsig
    exact two_prime_core hpp hqq hpq hpo hqo hS

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254748.main := by
  intro h1 h2 n hperf
  by_cases he : Even n
  · exact h1 n hperf he
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    by_cases h3 : 3 ≤ n.primeFactors.card
    · exact (h2 n hperf ho h3).elim
    · exact (no_low n hperf ho (by omega)).elim

end OMA.R_oeis_a254748_R2
