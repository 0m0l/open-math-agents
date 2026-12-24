import OMAStatements.S_restricted_perfect_numbers_exponent_threshold
import Mathlib

-- Reduction restricted-perfect-numbers-exponent-threshold.R1 (Gaber, arXiv 2611.32068, Conjecture 3.5:
-- for ell >= 2 the sum of the ell-full divisors of n is never 2n).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation: S(n) is the set of primes p with v_p(n) >= ell. Every prime factor of an ell-full
-- divisor of n lies in S(n) (theorem full_prime_mem).
-- What is proved here, with no gaps: no counterexample has |S(n)| <= 2.
-- * |S| = 0: the only ell-full divisor is 1 (theorem case_zero).
-- * |S| = 1, S = {p}: every ell-full divisor other than 1 is a multiple of p, so the sum is 1 mod p,
--   while p divides 2n (theorem case_one).
-- * |S| = 2, S = {p, q}: the sum is (1 + p^ell + ... + p^a)(1 + q^ell + ... + q^b) with a = v_p(n),
--   b = v_q(n) (theorem case_two_formula).
--   - p, q odd: (p - 1)(1 + ... + p^a) < p^(a+1), so the product is below (3/2)(5/4) p^a q^b <= 2n
--     (theorem case_two_odd).
--   - p = 2: the 2-factor is odd and below 2^(a+1), and q does not divide the q-factor, which forces
--     n = 2^a q^b, 1 + 2^ell + ... + 2^a = q^b and 1 + q^ell + ... + q^b = 2^(a+1); subtracting gives
--     q^ell + ... + q^(b-1) = 2^ell - 2, impossible for ell >= 2 (theorem case_two_even).
-- What is left, |S(n)| >= 3:
-- H1: n odd.
-- H2: n even.

namespace OMA.R_restricted_perfect_numbers_exponent_threshold_R1

open OMA.S_restricted_perfect_numbers_exponent_threshold

/-- Odd n with at least three primes of exponent at least ell. -/
def H1 : Prop :=
  ∀ ell n : ℕ, 2 ≤ ell → 0 < n → 3 ≤ (n.primeFactors.filter (fun p => ell ≤ n.factorization p)).card →
    Odd n → restrictedSum ell n ≠ 2 * n

/-- Even n with at least three primes of exponent at least ell. -/
def H2 : Prop :=
  ∀ ell n : ℕ, 2 ≤ ell → 0 < n → 3 ≤ (n.primeFactors.filter (fun p => ell ≤ n.factorization p)).card →
    Even n → restrictedSum ell n ≠ 2 * n

theorem rs_eq (ell n : ℕ) (inst : DecidablePred (IsFull ell)) :
    restrictedSum ell n = ∑ d ∈ @Finset.filter _ (IsFull ell) inst n.divisors, d := by
  unfold restrictedSum
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Every prime factor of a full divisor of n has exponent at least ell in n. -/
theorem full_prime_mem (ell n d r : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hfull : IsFull ell d)
    (hr : r.Prime) (hrd : r ∣ d) :
    r ∈ n.primeFactors.filter (fun p => ell ≤ n.factorization p) := by
  have h1 : r ^ ell ∣ n := dvd_trans (hfull r hr hrd) hd
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrd hd, hn⟩, ?_⟩
  exact (hr.pow_dvd_iff_le_factorization hn).mp h1

/-- The sum is 1 modulo every prime of S when S has one element p. -/
theorem case_one (ell n p : ℕ) (hn : n ≠ 0)
    (hS : n.primeFactors.filter (fun q => ell ≤ n.factorization q) = {p}) :
    restrictedSum ell n ≠ 2 * n := by
  classical
  intro h
  have hpS : p ∈ n.primeFactors.filter (fun q => ell ≤ n.factorization q) := by rw [hS]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).1
  have hpn : p ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1
  rw [rs_eq ell n (Classical.decPred _)] at h
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) h
  simp only [Nat.cast_sum, Nat.cast_mul] at hcast
  have hz : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
  rw [hz, mul_zero] at hcast
  have hsum : ∑ d ∈ @Finset.filter _ (IsFull ell) (Classical.decPred _) n.divisors, ((d : ℕ) : ZMod p) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d hd hd1
      have hd' := Finset.mem_filter.mp hd
      have hdn := Nat.dvd_of_mem_divisors hd'.1
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hd1
      have hrS := full_prime_mem ell n d r hn hdn hd'.2 hr hrd
      rw [hS, Finset.mem_singleton] at hrS
      subst hrS
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    · intro h1
      exfalso
      apply h1
      refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn, ?_⟩
      intro r hr hr1
      exact absurd (Nat.le_of_dvd one_pos hr1) (by have := hr.two_le; omega)
  rw [hsum] at hcast
  have : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero hcast

theorem case_zero (ell n : ℕ) (hn : n ≠ 0)
    (hS : n.primeFactors.filter (fun q => ell ≤ n.factorization q) = ∅) :
    restrictedSum ell n ≠ 2 * n := by
  classical
  intro h
  rw [rs_eq ell n (Classical.decPred _)] at h
  have hsum : ∑ d ∈ @Finset.filter _ (IsFull ell) (Classical.decPred _) n.divisors, d = 1 := by
    rw [Finset.sum_eq_single 1]
    · intro d hd hd1
      exfalso
      have hd' := Finset.mem_filter.mp hd
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hd1
      have hrS := full_prime_mem ell n d r hn (Nat.dvd_of_mem_divisors hd'.1) hd'.2 hr hrd
      rw [hS] at hrS
      simp at hrS
    · intro h1
      exfalso
      apply h1
      refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn, ?_⟩
      intro r hr hr1
      exact absurd (Nat.le_of_dvd one_pos hr1) (by have := hr.two_le; omega)
  rw [hsum] at h
  omega

/-- The local factor 1 + p^ell + ... + p^a. -/
theorem localsum_def (p ell a : ℕ) (hell : 1 ≤ ell) :
    ∑ i ∈ insert 0 (Finset.Icc ell a), p ^ i = 1 + ∑ i ∈ Finset.Icc ell a, p ^ i := by
  rw [Finset.sum_insert (by simp; omega), pow_zero]

/-- With two primes p, q of exponent at least ell, the sum is the product of the two local factors. -/
theorem case_two_formula (ell n p q : ℕ) (hell : 1 ≤ ell) (hn : n ≠ 0) (hpq : p ≠ q)
    (hS : n.primeFactors.filter (fun r => ell ≤ n.factorization r) = {p, q}) :
    restrictedSum ell n = (1 + ∑ i ∈ Finset.Icc ell (n.factorization p), p ^ i) *
      (1 + ∑ j ∈ Finset.Icc ell (n.factorization q), q ^ j) := by
  classical
  have hpS : p ∈ n.primeFactors.filter (fun r => ell ≤ n.factorization r) := by rw [hS]; simp
  have hqS : q ∈ n.primeFactors.filter (fun r => ell ≤ n.factorization r) := by rw [hS]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).1
  have hq : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
  set a := n.factorization p with ha
  set b := n.factorization q with hb
  set I := insert 0 (Finset.Icc ell a) with hI
  set J := insert 0 (Finset.Icc ell b) with hJ
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdvdN : p ^ a * q ^ b ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow a b hcop) (Nat.ordProj_dvd n p)
      (Nat.ordProj_dvd n q)
  have hset : n.divisors.filter (IsFull ell) =
      (I ×ˢ J).image (fun x : ℕ × ℕ => p ^ x.1 * q ^ x.2) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨hdn, -⟩, hfull⟩
      have hd0 : d ≠ 0 := fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ hdn))
      have hsupp : ∀ r, r.Prime → r ∣ d → r = p ∨ r = q := by
        intro r hr hrd
        have := full_prime_mem ell n d r hn hdn hfull hr hrd
        rw [hS] at this
        simpa using this
      refine ⟨(d.factorization p, d.factorization q), ⟨?_, ?_⟩, ?_⟩
      · rw [hI, Finset.mem_insert, Finset.mem_Icc]
        rcases Nat.eq_zero_or_pos (d.factorization p) with h0 | hpos
        · exact Or.inl h0
        · right
          refine ⟨?_, (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn p⟩
          have hpd : p ∣ d := Nat.dvd_of_factorization_pos (by omega)
          exact (hp.pow_dvd_iff_le_factorization hd0).mp (hfull p hp hpd)
      · rw [hJ, Finset.mem_insert, Finset.mem_Icc]
        rcases Nat.eq_zero_or_pos (d.factorization q) with h0 | hpos
        · exact Or.inl h0
        · right
          refine ⟨?_, (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn q⟩
          have hqd : q ∣ d := Nat.dvd_of_factorization_pos (by omega)
          exact (hq.pow_dvd_iff_le_factorization hd0).mp (hfull q hq hqd)
      · simp only
        apply Nat.eq_of_factorization_eq (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hd0
        intro r
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
          Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
        by_cases hrp : r = p
        · subst hrp
          simp [hpq]
        · by_cases hrq : r = q
          · subst hrq
            simp [Ne.symm hrp]
          · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm hrp),
              if_neg (Ne.symm hrq), add_zero]
            symm
            by_contra hne
            have hpos : 0 < d.factorization r := Nat.pos_of_ne_zero hne
            have hrprime : r.Prime := Nat.prime_of_mem_primeFactors
              (Finsupp.mem_support_iff.mpr hne)
            rcases hsupp r hrprime (Nat.dvd_of_factorization_pos hne) with h | h
            · exact hrp h
            · exact hrq h
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
      rw [hI, Finset.mem_insert, Finset.mem_Icc] at hi
      rw [hJ, Finset.mem_insert, Finset.mem_Icc] at hj
      refine ⟨⟨?_, hn⟩, ?_⟩
      · have hia : i ≤ a := by rcases hi with h | h <;> omega
        have hjb : j ≤ b := by rcases hj with h | h <;> omega
        exact dvd_trans (Nat.mul_dvd_mul (pow_dvd_pow p hia) (pow_dvd_pow q hjb)) hdvdN
      · intro r hr hrd
        rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
        · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)
          subst hrp
          have hi1 : i ≠ 0 := by
            rintro rfl
            simp at h
            exact hr.one_lt.ne' h
          have : ell ≤ i := by rcases hi with h | h <;> omega
          exact dvd_mul_of_dvd_left (pow_dvd_pow r this) _
        · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
          subst hrq
          have hj1 : j ≠ 0 := by
            rintro rfl
            simp at h
            exact hr.one_lt.ne' h
          have : ell ≤ j := by rcases hj with h | h <;> omega
          exact dvd_mul_of_dvd_right (pow_dvd_pow r this) _
  have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * q ^ x.2) (I ×ˢ J : Finset (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    have h1 := congrArg (fun m => m.factorization p) h
    have h2 := congrArg (fun m => m.factorization q) h
    simp only at h1 h2
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
      hp.factorization_pow, hq.factorization_pow] at h1 h2
    simp [hpq, Ne.symm hpq] at h1 h2
    rw [h1, h2]
  rw [rs_eq ell n (Classical.decPred _), hset, Finset.sum_image hinj, Finset.sum_product,
    ← localsum_def p ell a hell, ← localsum_def q ell b hell, Finset.sum_mul_sum]

theorem local_not_dvd (q ell b : ℕ) (hq : q.Prime) (hell : 1 ≤ ell) :
    ¬ q ∣ 1 + ∑ j ∈ Finset.Icc ell b, q ^ j := by
  intro h
  have h2 : q ∣ ∑ j ∈ Finset.Icc ell b, q ^ j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_pow_self q (by have := (Finset.mem_Icc.mp hj).1; omega)
  have := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at h)
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

theorem local_bound (p ell a : ℕ) (hp : 2 ≤ p) (hell : 1 ≤ ell) :
    (p - 1) * (1 + ∑ i ∈ Finset.Icc ell a, p ^ i) < p * p ^ a := by
  have hsub : insert 0 (Finset.Icc ell a) ⊆ Finset.range (a + 1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hle : 1 + ∑ i ∈ Finset.Icc ell a, p ^ i ≤ ∑ i ∈ Finset.range (a + 1), p ^ i := by
    rw [← localsum_def p ell a hell]
    exact Finset.sum_le_sum_of_subset hsub
  have hgeom : (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) + 1 = p ^ (a + 1) := by
    have := geom_sum_mul_add (p - 1) (a + 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h1 : (p - 1) * (1 + ∑ i ∈ Finset.Icc ell a, p ^ i) ≤
      (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hle
  rw [← pow_succ']
  omega

theorem geom_two (ell a : ℕ) (h : ell ≤ a) :
    ∑ i ∈ Finset.Icc ell a, 2 ^ i + 2 ^ ell = 2 ^ (a + 1) := by
  induction a, h using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, pow_succ]
    ring
  | succ a hla ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ 2 (a + 1)]
    omega

theorem ratio3 (p A P : ℕ) (hp : 3 ≤ p) (h : (p - 1) * A < p * P) : 2 * A < 3 * P := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  simp only [show r + 3 - 1 = r + 2 by omega] at h
  nlinarith

theorem ratio5 (p A P : ℕ) (hp : 5 ≤ p) (h : (p - 1) * A < p * P) : 4 * A < 5 * P := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
  simp only [show r + 5 - 1 = r + 4 by omega] at h
  nlinarith

/-- Two odd primes of exponent at least ell: the sum is below 15n/8. -/
theorem case_two_odd (ell n p q : ℕ) (hell : 1 ≤ ell) (hn : n ≠ 0) (hpq : p ≠ q)
    (hS : n.primeFactors.filter (fun r => ell ≤ n.factorization r) = {p, q})
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) : restrictedSum ell n ≠ 2 * n := by
  intro h
  have hpS : p ∈ n.primeFactors.filter (fun r => ell ≤ n.factorization r) := by rw [hS]; simp
  have hqS : q ∈ n.primeFactors.filter (fun r => ell ≤ n.factorization r) := by rw [hS]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).1
  have hq : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
  rw [case_two_formula ell n p q hell hn hpq hS] at h
  set A := 1 + ∑ i ∈ Finset.Icc ell (n.factorization p), p ^ i with hA
  set B := 1 + ∑ j ∈ Finset.Icc ell (n.factorization q), q ^ j with hB
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdvdN : p ^ n.factorization p * q ^ n.factorization q ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ hcop) (Nat.ordProj_dvd n p)
      (Nat.ordProj_dvd n q)
  have hNle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvdN
  set P := p ^ n.factorization p
  set Q := q ^ n.factorization q
  have hbA := local_bound p ell (n.factorization p) hp.two_le hell
  have hbB := local_bound q ell (n.factorization q) hq.two_le hell
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp5 : p = 3 ∨ 5 ≤ p := by
    rcases (show p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hp) (by decide)
    · exact Or.inr h
  have hq5 : q = 3 ∨ 5 ≤ q := by
    rcases (show q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hq) (by decide)
    · exact Or.inr h
  have key : 8 * (A * B) < 15 * (P * Q) := by
    rcases hp5 with h3 | h5
    · rcases hq5 with h3' | h5'
      · exact absurd (h3.trans h3'.symm) hpq
      · have := ratio3 p A P hp3 hbA
        have := ratio5 q B Q h5' hbB
        nlinarith
    · have := ratio5 p A P h5 hbA
      have := ratio3 q B Q hq3 hbB
      nlinarith
  omega

/-- The prime 2 and one odd prime of exponent at least ell: impossible. -/
theorem case_two_even (ell n q : ℕ) (hell : 2 ≤ ell) (hn : n ≠ 0) (hq2 : q ≠ 2)
    (hS : n.primeFactors.filter (fun r => ell ≤ n.factorization r) = {2, q}) :
    restrictedSum ell n ≠ 2 * n := by
  intro h
  have hpS : 2 ∈ n.primeFactors.filter (fun r => ell ≤ n.factorization r) := by rw [hS]; simp
  have hqS : q ∈ n.primeFactors.filter (fun r => ell ≤ n.factorization r) := by rw [hS]; simp
  have hq : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
  have ha := (Finset.mem_filter.mp hpS).2
  have hb := (Finset.mem_filter.mp hqS).2
  rw [case_two_formula ell n 2 q (by omega) hn (Ne.symm hq2) hS] at h
  set a := n.factorization 2 with hadef
  set b := n.factorization q with hbdef
  set A := 1 + ∑ i ∈ Finset.Icc ell a, 2 ^ i with hA
  set B := 1 + ∑ j ∈ Finset.Icc ell b, q ^ j with hB
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  obtain ⟨m, hm⟩ : 2 ^ a * q ^ b ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ hcop) (Nat.ordProj_dvd n 2)
      (Nat.ordProj_dvd n q)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    exact hn hm
  have hgeo := geom_two ell a ha
  have h2ell : 4 ≤ 2 ^ ell := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell
  have hAlt : A < 2 ^ (a + 1) := by omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hBlt : 2 * B < 3 * q ^ b := ratio3 q B (q ^ b) hq3 (local_bound q ell b hq.two_le (by omega))
  have heq : A * B = 2 ^ (a + 1) * q ^ b * m := by
    rw [h, hm, pow_succ]
    ring
  have hm1 : m = 1 := by
    have hpos : 0 < 2 ^ (a + 1) * q ^ b := by positivity
    have : 2 * (A * B) < 3 * (2 ^ (a + 1) * q ^ b) := by nlinarith
    rw [heq] at this
    have : 2 * m < 3 := by
      by_contra hc
      push Not at hc
      nlinarith
    omega
  rw [hm1, mul_one] at heq
  have hAodd : Nat.Coprime (2 ^ (a + 1)) A := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    have h2 : 2 ∣ ∑ i ∈ Finset.Icc ell a, 2 ^ i := by
      apply Finset.dvd_sum
      intro i hi
      exact dvd_pow_self 2 (by have := (Finset.mem_Icc.mp hi).1; omega)
    obtain ⟨c, hc⟩ := h2
    rw [hA, hc]
    exact ⟨c, by ring⟩
  have hBq : Nat.Coprime (q ^ b) B :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr (local_not_dvd q ell b hq (by omega)))
  have hdB : 2 ^ (a + 1) ∣ B := hAodd.dvd_of_dvd_mul_left ⟨q ^ b, by rw [← heq]⟩
  have hdA : q ^ b ∣ A := hBq.dvd_of_dvd_mul_right ⟨2 ^ (a + 1), by rw [heq]; ring⟩
  have hBpos : 0 < B := by omega
  have hApos : 0 < A := by omega
  have hB1 := Nat.le_of_dvd hBpos hdB
  have hA1 := Nat.le_of_dvd hApos hdA
  have hAeq : A = q ^ b := by
    by_contra hne
    have : q ^ b < A := lt_of_le_of_ne hA1 (Ne.symm hne)
    have : q ^ b * 2 ^ (a + 1) < A * B := by
      calc q ^ b * 2 ^ (a + 1) < A * 2 ^ (a + 1) :=
            Nat.mul_lt_mul_of_pos_right this (by positivity)
        _ ≤ A * B := Nat.mul_le_mul_left A hB1
    rw [heq] at this
    linarith
  have hBeq : B = 2 ^ (a + 1) := by
    rw [hAeq] at heq
    have hqpos : 0 < q ^ b := by positivity
    have : q ^ b * B = q ^ b * 2 ^ (a + 1) := by rw [heq]; ring
    exact Nat.eq_of_mul_eq_mul_left hqpos this
  -- compare the two local factors
  have hsplit : ∑ j ∈ Finset.Icc ell b, q ^ j = ∑ j ∈ Finset.Ico ell b, q ^ j + q ^ b := by
    rw [← Finset.Ico_insert_right hb, Finset.sum_insert (by simp), add_comm]
  have key : ∑ j ∈ Finset.Ico ell b, q ^ j + 2 = 2 ^ ell := by
    have e1 : B = 1 + (∑ j ∈ Finset.Ico ell b, q ^ j + q ^ b) := by rw [hB, hsplit]
    omega
  rcases Nat.eq_or_lt_of_le hb with hbe | hbl
  · rw [← hbe, Finset.Ico_self, Finset.sum_empty] at key
    omega
  · have hmem : ell ∈ Finset.Ico ell b := Finset.mem_Ico.mpr ⟨le_refl _, hbl⟩
    have h1 := Finset.single_le_sum (f := fun j => q ^ j) (fun j _ => Nat.zero_le _) hmem
    have h2 : 2 ^ ell < q ^ ell := Nat.pow_lt_pow_left (by omega) (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_restricted_perfect_numbers_exponent_threshold.main := by
  intro h1 h2 ell n hell hn
  have hn0 : n ≠ 0 := by omega
  set S := n.primeFactors.filter (fun p => ell ≤ n.factorization p) with hSdef
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card by omega) with h0 | h1' | h2' | h3
  · exact case_zero ell n hn0 (Finset.card_eq_zero.mp h0)
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1'
    exact case_one ell n p hn0 hp
  · obtain ⟨p, q, hpq, hpqS⟩ := Finset.card_eq_two.mp h2'
    by_cases hp2 : p = 2
    · subst hp2
      exact case_two_even ell n q hell hn0 (Ne.symm hpq) hpqS
    · by_cases hq2 : q = 2
      · subst hq2
        rw [Finset.pair_comm] at hpqS
        exact case_two_even ell n p hell hn0 hp2 hpqS
      · exact case_two_odd ell n p q (by omega) hn0 hpq hpqS hp2 hq2
  · rcases Nat.even_or_odd n with he | ho
    · exact h2 ell n hell hn h3 he
    · exact h1 ell n hell hn h3 ho

end OMA.R_restricted_perfect_numbers_exponent_threshold_R1
