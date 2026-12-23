import OMAReductions.R_oeis_a350072_R2
import Mathlib

-- Reduction oeis-a350072.R2.H2.R1 of step oeis-a350072.R2.H2
-- Eliminates Fermat predecessors, singleton e = 1, singleton p ≥ 2^(2e - 1), and all |S| = 2, e = 1.

namespace OMA.R_oeis_a350072_R2_H2_R1

open Finset OMA.S_oeis_a350072

private theorem nextPrime_spec (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

private theorem nextPrime_gt (p : ℕ) : p < nextPrime p :=
  (nextPrime_spec p).1

private theorem nextPrime_prime (p : ℕ) : (nextPrime p).Prime :=
  (nextPrime_spec p).2

private theorem nextPrime_le_of_prime {p q : ℕ} (hq : q.Prime) (hpq : p < q) :
    nextPrime p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpq, hq⟩

private theorem nextPrime_le_two_mul {p : ℕ} (hp : p ≠ 0) : nextPrime p ≤ 2 * p := by
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp
  exact le_trans (nextPrime_le_of_prime hq hpq) hq2

private theorem geom_sum_pos {p k : ℕ} (hk : 0 < k) :
    0 < ∑ j ∈ range k, p ^ j := by
  have h0 : 0 ∈ range k := mem_range.mpr hk
  have hle : 1 ≤ ∑ j ∈ range k, p ^ j := by
    simpa using single_le_sum (f := fun j : ℕ => p ^ j) (fun _ _ => Nat.zero_le _) h0
  exact lt_of_lt_of_le Nat.zero_lt_one hle

private theorem geom_sum_gt_last {p e : ℕ} (_hp : 2 ≤ p) (he : 1 ≤ e) :
    p ^ (2 * e) < ∑ j ∈ range (2 * e + 1), p ^ j := by
  rw [sum_range_succ]
  have hpos : 0 < ∑ j ∈ range (2 * e), p ^ j := geom_sum_pos (by omega)
  omega

private theorem geom_sum_lt_succ_pow {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    ∑ j ∈ range (2 * e + 1), p ^ j < (p + 1) ^ (2 * e) := by
  induction e with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 0 ≤ k by omega) with hk0 | hk0
    · subst hk0
      simp only [zero_add, sum_range_succ, sum_range_zero, pow_zero, pow_one,
        mul_one, pow_two]
      nlinarith
    · have ih' := ih (by omega)
      have hsplit : ∑ j ∈ range (2 * (k + 1) + 1), p ^ j =
          (∑ j ∈ range (2 * k + 1), p ^ j) * p ^ 2 + p + 1 := by
        have hstep1 : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
        rw [hstep1, sum_range_add]
        have hshift : (∑ x ∈ range (2 * k + 1), p ^ (2 + x)) =
            (∑ x ∈ range (2 * k + 1), p ^ x) * p ^ 2 := by
          rw [sum_mul]
          refine sum_congr rfl fun x _ => ?_
          rw [pow_add, mul_comm]
        rw [hshift, sum_range_succ, sum_range_succ, sum_range_zero]
        simp only [zero_add, pow_zero, pow_one]
        ring
      have hpow : (p + 1) ^ (2 * (k + 1)) = (p + 1) ^ (2 * k) * (p + 1) ^ 2 := by
        rw [Nat.mul_succ, pow_add]
      have hpow1 : 1 ≤ (p + 1) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      rw [hsplit, hpow]
      nlinarith

/-- Theorem 5.1: No odd divisor `r > 1` of `2 * e + 1` can divide `2 ^ k` (eliminates Fermat predecessors). -/
theorem no_fermat_predecessor {u e r k : ℕ} (hr : 1 < r) (hrd : r ∣ 2 * e + 1)
    (hferm : nextPrime u - 1 = 2 ^ k) : ¬ r ∣ nextPrime u - 1 := by
  intro hd
  rw [hferm] at hd
  have hOdd2 : Odd (2 * e + 1) := ⟨e, rfl⟩
  have hOdd : Odd r := hOdd2.of_dvd_nat hrd
  have hmin : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hd2 : r.minFac ∣ 2 ^ k := dvd_trans (Nat.minFac_dvd r) hd
  have hmeq : r.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hmin Nat.prime_two).mp
    (hmin.dvd_of_dvd_pow hd2)
  have h2r : 2 ∣ r := hmeq ▸ Nat.minFac_dvd r
  obtain ⟨m, hm⟩ := hOdd
  omega

/-- Theorem 5.2a: Every singleton configuration with `e = 1` produces a valuation overflow. -/
theorem singleton_e_one_overflow {p : ℕ} (hp : p.Prime)
    (_hdiv : nextPrime p ∣ ∑ j ∈ range 3, p ^ j) :
    ∃ q : ℕ, q.Prime ∧
      (nextPrime p ^ 2).factorization q <
        (∑ j ∈ range 3, p ^ j).factorization q := by
  by_contra hno
  push Not at hno
  set q := nextPrime p
  set G := ∑ j ∈ range 3, p ^ j
  have hG_pos : 0 < G := geom_sum_pos (by decide)
  have hq_prime : q.Prime := nextPrime_prime p
  have hq_lt : p < q := nextPrime_gt p
  have hG_dvd : G ∣ q ^ 2 := (Nat.factorization_le_iff_dvd hG_pos.ne'
    (pow_ne_zero 2 hq_prime.ne_zero)).mp (Finsupp.le_def.mpr fun q' => by
      by_cases hqp : q'.Prime
      · exact hno q' hqp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hqp])
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hG_dvd
  have hG_lt : G < q ^ 2 := by
    have h1 : G < (p + 1) ^ 2 := by simpa using geom_sum_lt_succ_pow hp.two_le (e := 1) le_rfl
    have h2 : (p + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact lt_of_lt_of_le h1 h2
  have hk_lt : k < 2 := by
    by_contra hge
    have hle : q ^ 2 ≤ G := hk_eq ▸ Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact not_lt_of_ge hle hG_lt
  have hG_eq : G = ∑ j ∈ range 3, p ^ j := rfl
  have hG_val : G = p ^ 2 + p + 1 := by
    rw [hG_eq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    ring
  have hG_le_q : G ≤ q := by
    rw [hk_eq]
    interval_cases k
    · simpa using hq_prime.one_le
    · simp
  have hq_le : q ≤ 2 * p := nextPrime_le_two_mul hp.ne_zero
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- Theorem 5.2b: Every singleton configuration with `2 ≤ e` and `2 ^ (2 * e - 1) ≤ p` overflows. -/
theorem singleton_large_p_overflow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hlarge : 2 ^ (2 * e - 1) ≤ p) :
    ∃ q : ℕ, q.Prime ∧
      (nextPrime p ^ (2 * e)).factorization q <
        (∑ j ∈ range (2 * e + 1), p ^ j).factorization q := by
  by_contra hno
  push Not at hno
  set q := nextPrime p
  set G := ∑ j ∈ range (2 * e + 1), p ^ j
  have hG_pos : 0 < G := geom_sum_pos (by omega)
  have hq_prime : q.Prime := nextPrime_prime p
  have hq_lt : p < q := nextPrime_gt p
  have hG_dvd : G ∣ q ^ (2 * e) := (Nat.factorization_le_iff_dvd hG_pos.ne'
    (pow_ne_zero _ hq_prime.ne_zero)).mp (Finsupp.le_def.mpr fun q' => by
      by_cases hqp : q'.Prime
      · exact hno q' hqp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hqp])
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hG_dvd
  have hG_lt : G < q ^ (2 * e) := by
    have h1 : G < (p + 1) ^ (2 * e) := geom_sum_lt_succ_pow hp.two_le (by omega)
    have h2 : (p + 1) ^ (2 * e) ≤ q ^ (2 * e) := Nat.pow_le_pow_left (by omega) _
    exact lt_of_lt_of_le h1 h2
  have hk_lt : k < 2 * e := by
    by_contra hge
    have hle : q ^ (2 * e) ≤ G := hk_eq ▸ Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact not_lt_of_ge hle hG_lt
  have hk_le_sub : k ≤ 2 * e - 1 := by omega
  have hq_le : q ≤ 2 * p := nextPrime_le_two_mul hp.ne_zero
  have h1 : G ≤ q ^ (2 * e - 1) := by
    rw [hk_eq]
    exact Nat.pow_le_pow_right hq_prime.pos hk_le_sub
  have h2 : q ^ (2 * e - 1) ≤ (2 * p) ^ (2 * e - 1) := Nat.pow_le_pow_left hq_le _
  have h3 : (2 * p) ^ (2 * e - 1) = 2 ^ (2 * e - 1) * p ^ (2 * e - 1) := mul_pow 2 p _
  have h4 : 2 ^ (2 * e - 1) * p ^ (2 * e - 1) ≤ p * p ^ (2 * e - 1) :=
    Nat.mul_le_mul_right _ hlarge
  have h5 : p * p ^ (2 * e - 1) = p ^ (2 * e) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h6 : p ^ (2 * e) < G := geom_sum_gt_last hp.two_le (by omega)
  omega

/-- Auxiliary helper for Theorem 5.3: primes dividing a divisor of `q1^2 * q2^2` can only be `q1` or `q2`. -/
private theorem dvd_two_prime_sq {m q1 q2 : ℕ} (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hm : m ∣ q1 ^ 2 * q2 ^ 2) :
    ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ m = q1 ^ a * q2 ^ b := by
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hm
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hq1).mp hd1
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq2).mp hd2
  exact ⟨a, b, ha, hb, rfl⟩

private lemma pair_e_one_small_p1 {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hlt : p1 < p2)
    (hp1_small : p1 < 11) (hq2_eq : nextPrime p2 = p1 ^ 2 + p1 + 1)
    (hG2_rel : p2 ^ 2 + p2 + 1 = nextPrime p1 * (p1 ^ 2 + p1 + 1)) : False := by
  have hp1_two : 2 ≤ p1 := hp1.two_le
  have hq1_p : (nextPrime p1).Prime := nextPrime_prime p1
  have hq1_gt : p1 < nextPrime p1 := nextPrime_gt p1
  have hq2_p : (nextPrime p2).Prime := nextPrime_prime p2
  interval_cases p1
  · have hq1v : nextPrime 2 = 3 := by
      have hle : nextPrime 2 ≤ 3 := nextPrime_le_of_prime (by decide) (by omega)
      omega
    rw [hq1v] at hG2_rel
    norm_num at hG2_rel
    have hp2_le : p2 ≤ 4 := by nlinarith only [hG2_rel]
    have hp2_ge : 4 ≤ p2 := by nlinarith only [hG2_rel]
    have hp2_eq : p2 = 4 := by omega
    exact absurd (hp2_eq ▸ hp2) (by decide)
  · have hq1v : nextPrime 3 = 5 := by
      have hle : nextPrime 3 ≤ 5 := nextPrime_le_of_prime (by decide) (by omega)
      have hne4 : nextPrime 3 ≠ 4 := fun h => by have := hq1_p; rw [h] at this; norm_num at this
      omega
    rw [hq1v] at hG2_rel
    norm_num at hG2_rel
    rcases le_or_gt p2 7 with hp2_le | hp2_gt
    · nlinarith only [hG2_rel, hp2_le]
    · nlinarith only [hG2_rel, hp2_gt]
  · exact absurd hp1 (by decide)
  · have hq1v : nextPrime 5 = 7 := by
      have hle : nextPrime 5 ≤ 7 := nextPrime_le_of_prime (by decide) (by omega)
      have hne6 : nextPrime 5 ≠ 6 := fun h => by have := hq1_p; rw [h] at this; norm_num at this
      omega
    rw [hq1v] at hG2_rel
    norm_num at hG2_rel
    rcases le_or_gt p2 14 with hp2_le | hp2_gt
    · nlinarith only [hG2_rel, hp2_le]
    · nlinarith only [hG2_rel, hp2_gt]
  · exact absurd hp1 (by decide)
  · have h57 : (57 : ℕ).Prime := by
      have h57eq : nextPrime p2 = 57 := by simpa using hq2_eq
      exact h57eq ▸ hq2_p
    norm_num at h57
  · exact absurd hp1 (by decide)
  · exact absurd hp1 (by decide)
  · exact absurd hp1 (by decide)

/-- Theorem 5.3: Every size-2 configuration with `e p = 1` produces a valuation overflow. -/
theorem pair_e_one_overflow {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hlt : p1 < p2) :
    ∃ q : ℕ, q.Prime ∧
      ((nextPrime p1 ^ 2).factorization q + (nextPrime p2 ^ 2).factorization q) <
        ((∑ j ∈ range 3, p1 ^ j).factorization q + (∑ j ∈ range 3, p2 ^ j).factorization q) := by
  by_contra hno
  push Not at hno
  obtain ⟨q1, hq1_def⟩ : ∃ x, nextPrime p1 = x := ⟨_, rfl⟩
  obtain ⟨q2, hq2_def⟩ : ∃ x, nextPrime p2 = x := ⟨_, rfl⟩
  obtain ⟨G1, hG1_def⟩ : ∃ x, ∑ j ∈ range 3, p1 ^ j = x := ⟨_, rfl⟩
  obtain ⟨G2, hG2_def⟩ : ∃ x, ∑ j ∈ range 3, p2 ^ j = x := ⟨_, rfl⟩
  have hq1_p : q1.Prime := hq1_def ▸ nextPrime_prime p1
  have hq2_p : q2.Prime := hq2_def ▸ nextPrime_prime p2
  have hq1_gt : p1 < q1 := hq1_def ▸ nextPrime_gt p1
  have hq1_le_p2 : q1 ≤ p2 := hq1_def ▸ nextPrime_le_of_prime hp2 hlt
  have hq2_gt : p2 < q2 := hq2_def ▸ nextPrime_gt p2
  have hne : q1 ≠ q2 := by omega
  have hG1_val : G1 = p1 ^ 2 + p1 + 1 := by
    rw [← hG1_def, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    ring
  have hG2_val : G2 = p2 ^ 2 + p2 + 1 := by
    rw [← hG2_def, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    ring
  have hG1_pos : 0 < G1 := by rw [hG1_val]; positivity
  have hG2_pos : 0 < G2 := by rw [hG2_val]; positivity
  have hprod_dvd : G1 * G2 ∣ q1 ^ 2 * q2 ^ 2 := by
    have hneL : G1 * G2 ≠ 0 := mul_ne_zero hG1_pos.ne' hG2_pos.ne'
    have hneR : q1 ^ 2 * q2 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq1_p.ne_zero)
      (pow_ne_zero 2 hq2_p.ne_zero)
    refine (Nat.factorization_le_iff_dvd hneL hneR).mp (Finsupp.le_def.mpr fun q => ?_)
    rw [Nat.factorization_mul hG1_pos.ne' hG2_pos.ne',
      Nat.factorization_mul (pow_ne_zero 2 hq1_p.ne_zero) (pow_ne_zero 2 hq2_p.ne_zero)]
    by_cases hqp : q.Prime
    · simpa [hq1_def, hq2_def, hG1_def, hG2_def] using hno q hqp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
  obtain ⟨a1, b1, ha1, hb1, hG1_eq⟩ := dvd_two_prime_sq hq1_p hq2_p
    (dvd_trans (dvd_mul_right G1 G2) hprod_dvd)
  obtain ⟨a2, b2, ha2, hb2, hG2_eq⟩ := dvd_two_prime_sq hq1_p hq2_p
    (dvd_trans (dvd_mul_left G2 G1) hprod_dvd)
  have hq1_lt_G1 : q1 < G1 := by
    have hmul2 := nextPrime_le_two_mul hp1.ne_zero
    have h2le := hp1.two_le
    rw [hG1_val]
    nlinarith only [hq1_def, hmul2, h2le, hq1_gt]
  have hG1_lt_q1sq : G1 < q1 ^ 2 := by
    have h2le := hp1.two_le
    have hle : p1 + 1 ≤ q1 := by omega
    rw [hG1_val]
    nlinarith only [h2le, hle]
  have hG2_lt_q2sq : G2 < q2 ^ 2 := by
    have h2le := hp2.two_le
    have hle : p2 + 1 ≤ q2 := by omega
    rw [hG2_val]
    nlinarith only [h2le, hle]
  have hb1_lt : b1 < 2 := by
    by_contra hb
    have h2b : q2 ^ 2 ≤ q2 ^ b1 := Nat.pow_le_pow_right hq2_p.pos (by omega)
    have h1le : 1 ≤ q1 ^ a1 := Nat.one_le_pow _ _ hq1_p.pos
    have hq2sq_le : q2 ^ 2 ≤ G1 := by
      rw [hG1_eq]
      exact le_trans h2b (Nat.le_mul_of_pos_left _ (by positivity))
    have hp1_lt_q2 : p1 + 2 ≤ q2 := by omega
    have hsq_le : (p1 + 2) ^ 2 ≤ q2 ^ 2 := Nat.pow_le_pow_left hp1_lt_q2 2
    rw [hG1_val] at hq2sq_le
    nlinarith only [hq2sq_le, hsq_le, hp1.two_le]
  have hb1_eq : b1 = 1 := by
    interval_cases b1
    · have hpow : q1 ^ a1 < q1 ^ 2 := by simpa [hG1_eq] using hG1_lt_q1sq
      have ha1_lt : a1 < 2 := by
        by_contra hge
        have hle := Nat.pow_le_pow_right hq1_p.pos (Nat.not_lt.mp hge)
        exact not_lt_of_ge hle hpow
      interval_cases a1
      · rw [hG1_eq, pow_zero, pow_zero, mul_one] at hG1_val; have := hp1.two_le; nlinarith
      · rw [hG1_eq, pow_one, pow_zero, mul_one] at hq1_lt_G1; omega
    · rfl
  have ha1_eq : a1 = 0 := by
    interval_cases a1
    · rfl
    · have hmul : q1 * q2 ≤ G1 := by
        rw [hG1_eq, hb1_eq, pow_one, pow_one]
      have h1 : p1 + 1 ≤ q1 := by omega
      have h2 : p1 + 2 ≤ q2 := by omega
      rw [hG1_val] at hmul
      nlinarith only [hmul, h1, h2]
    · have hmul : q1 ^ 2 ≤ G1 := by
        rw [hG1_eq, hb1_eq, pow_one]
        exact Nat.le_mul_of_pos_right _ hq2_p.pos
      omega
  have hq2_eq_G1 : q2 = G1 := by
    rw [hG1_eq, ha1_eq, hb1_eq, pow_zero, pow_one, one_mul]
  have hb2_eq : b2 = 1 := by
    have hb2_lt : b2 < 2 := by
      by_contra hge
      have h2b : q2 ^ 2 ≤ q2 ^ b2 := Nat.pow_le_pow_right hq2_p.pos (by omega)
      have hle_G2 : q2 ^ 2 ≤ G2 := by
        rw [hG2_eq]
        exact le_trans h2b (Nat.le_mul_of_pos_left _ (Nat.pow_pos hq1_p.pos))
      exact absurd hle_G2 (not_le_of_gt hG2_lt_q2sq)
    interval_cases b2
    · have hle : G2 ≤ q1 ^ 2 := by
        rw [hG2_eq, pow_zero, mul_one]
        exact Nat.pow_le_pow_right hq1_p.pos ha2
      have hsq : q1 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left hq1_le_p2 2
      rw [hG2_val] at hle
      have hp2_ge := hp2.two_le
      nlinarith only [hle, hsq, hp2_ge]
    · rfl
  have ha2_eq : a2 = 1 := by
    interval_cases a2
    · have hG2_eq_q2 : G2 = q2 := by rw [hG2_eq, hb2_eq, pow_zero, one_mul, pow_one]
      have hq2_ub : q2 ≤ 2 * p2 := hq2_def ▸ nextPrime_le_two_mul hp2.ne_zero
      rw [hG2_val] at hG2_eq_q2
      have hp2_ge := hp2.two_le
      nlinarith only [hG2_eq_q2, hq2_ub, hp2_ge]
    · rfl
    · have hq1_ge : p1 + 1 ≤ q1 := by omega
      have hq2_lt_q1sq : q2 < q1 ^ 2 := by
        rw [hq2_eq_G1, hG1_val]
        nlinarith only [hq1_ge, hp1.two_le]
      have hq2_sq_lt : q2 ^ 2 < G2 := by
        rw [hG2_eq, hb2_eq, pow_one]
        nlinarith only [hq2_lt_q1sq, hq2_p.pos]
      omega
  have hG2_rel : p2 ^ 2 + p2 + 1 = q1 * (p1 ^ 2 + p1 + 1) := by
    rw [← hG2_val, hG2_eq, ha2_eq, hb2_eq, pow_one, pow_one, hq2_eq_G1, hG1_val]
  have hq2_bound : p1 ^ 2 + p1 + 1 ≤ 2 * p2 := by
    rw [← hG1_val, ← hq2_eq_G1, ← hq2_def]
    exact nextPrime_le_two_mul hp2.ne_zero
  have hq1_bound : q1 ≤ 2 * p1 := hq1_def ▸ nextPrime_le_two_mul hp1.ne_zero
  have hp1_small : p1 < 11 := by
    by_contra hbig
    have hp1_ge : 11 ≤ p1 := by omega
    have h1 : (p1 ^ 2 + p1 + 1) ^ 2 ≤ 4 * p2 ^ 2 := by
      have hp : (p1 ^ 2 + p1 + 1) ^ 2 ≤ (2 * p2) ^ 2 := Nat.pow_le_pow_left hq2_bound 2
      linarith only [hp]
    have h2 : 4 * p2 ^ 2 ≤ 4 * (p2 ^ 2 + p2 + 1) := by omega
    have h3 : 4 * (p2 ^ 2 + p2 + 1) ≤ 8 * p1 * (p1 ^ 2 + p1 + 1) := by
      rw [hG2_rel]
      have hmul : 4 * q1 * (p1 ^ 2 + p1 + 1) ≤ 4 * (2 * p1) * (p1 ^ 2 + p1 + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hq1_bound)
      linarith only [hmul]
    have h4 : (p1 ^ 2 + p1 + 1) ^ 2 ≤ 8 * p1 * (p1 ^ 2 + p1 + 1) := by omega
    have h5 : p1 ^ 2 + p1 + 1 ≤ 8 * p1 := by
      have h4' : (p1 ^ 2 + p1 + 1) * (p1 ^ 2 + p1 + 1) ≤ 8 * p1 * (p1 ^ 2 + p1 + 1) := by
        simpa [sq] using h4
      exact Nat.le_of_mul_le_mul_right h4' (Nat.succ_pos _)
    have h6 : 11 * p1 ≤ p1 * p1 := Nat.mul_le_mul_right p1 hp1_ge
    nlinarith only [hp1_ge, h5, h6]
  have hq2_eq : nextPrime p2 = p1 ^ 2 + p1 + 1 := by
    rw [hq2_def, hq2_eq_G1, hG1_val]
  have hG2_rel' : p2 ^ 2 + p2 + 1 = nextPrime p1 * (p1 ^ 2 + p1 + 1) := by
    rw [hq1_def]; exact hG2_rel
  exact pair_e_one_small_p1 hp1 hp2 hlt hp1_small hq2_eq hG2_rel'

/-- Small-base singleton residual with `2 ≤ e` and `p < 2 ^ (2 * e - 1)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 2 ≤ e → p < 2 ^ (2 * e - 1) →
    (∀ r : ℕ, 1 < r → r ∣ 2 * e + 1 →
      nextPrime p ∣ (∑ j ∈ range (2 * e + 1), p ^ j) ∧
        orderOf (p : ZMod (nextPrime p)) = r ∧ r ∣ nextPrime p - 1) →
    ∃ q : ℕ, q.Prime ∧
      (nextPrime p ^ (2 * e)).factorization q <
        (∑ j ∈ range (2 * e + 1), p ^ j).factorization q

/-- Remaining multi-prime configurations (`|S| ≥ 3`, or `|S| = 2` with some `e p ≥ 2`). -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 2 ≤ S.card → ¬ (S.card = 2 ∧ ∀ p ∈ S, e p = 1) →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) →
    let G := fun p => ∑ j ∈ range (2 * e p + 1), p ^ j
    (∀ p ∈ S, ∀ r : ℕ, 1 < r → r ∣ 2 * e p + 1 →
      ∃ u ∈ S, nextPrime u ∣ G p ∧ orderOf (p : ZMod (nextPrime u)) = r ∧
        r ∣ nextPrime u - 1) →
    ∃ q : ℕ, q.Prime ∧
      (∑ u ∈ S, (nextPrime u ^ (2 * e u)).factorization q) <
        ∑ p ∈ S, (G p).factorization q

theorem main : H1 → H2 → OMA.R_oeis_a350072_R2.H2 := by
  intro hSmallSingleton hMulti S e hS_ne hS G hOrders
  rcases Nat.lt_or_ge 1 S.card with hcard2 | hcard1
  · by_cases hpair : S.card = 2 ∧ ∀ p ∈ S, e p = 1
    · obtain ⟨h2, he1⟩ := hpair
      obtain ⟨p1, p2, hpne, rfl⟩ := Finset.card_eq_two.mp h2
      rcases lt_or_gt_of_ne hpne with hlt | hgt
      · have hp1 := (hS p1 (by simp)).1
        have hp2 := (hS p2 (by simp)).1
        have he11 := he1 p1 (by simp)
        have he12 := he1 p2 (by simp)
        obtain ⟨q, hq, hltq⟩ := pair_e_one_overflow hp1 hp2 hlt
        refine ⟨q, hq, ?_⟩
        dsimp only [G]
        simpa [Finset.sum_pair hpne, he11, he12] using hltq
      · have hp1 := (hS p1 (by simp)).1
        have hp2 := (hS p2 (by simp)).1
        have he11 := he1 p1 (by simp)
        have he12 := he1 p2 (by simp)
        obtain ⟨q, hq, hltq⟩ := pair_e_one_overflow hp2 hp1 hgt
        refine ⟨q, hq, ?_⟩
        have hpne' : p2 ≠ p1 := hpne.symm
        dsimp only [G]
        simpa [Finset.sum_pair hpne, he11, he12, add_comm] using hltq
    · exact hMulti S e hcard2 hpair hS hOrders
  · have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
    have hcard_eq : S.card = 1 := by omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard_eq
    have ⟨hp, hep⟩ := hS p (Finset.mem_singleton_self p)
    have hOrdP : ∀ r : ℕ, 1 < r → r ∣ 2 * e p + 1 →
        nextPrime p ∣ (∑ j ∈ range (2 * e p + 1), p ^ j) ∧
          orderOf (p : ZMod (nextPrime p)) = r ∧ r ∣ nextPrime p - 1 := by
      intro r hr hrd
      obtain ⟨u, hu, hu_rest⟩ := hOrders p (Finset.mem_singleton_self p) r hr hrd
      rw [Finset.mem_singleton] at hu
      subst u
      exact hu_rest
    by_cases he1 : e p = 1
    · have hdiv3 := (hOrdP 3 (by decide) (by rw [he1])).1
      obtain ⟨q, hq, hltq⟩ := singleton_e_one_overflow hp (by simpa [he1] using hdiv3)
      refine ⟨q, hq, ?_⟩
      dsimp only [G]
      simpa [he1] using hltq
    · have he2 : 2 ≤ e p := by omega
      rcases le_or_gt (2 ^ (2 * e p - 1)) p with hlarge | hsmall
      · obtain ⟨q, hq, hltq⟩ := singleton_large_p_overflow hp he2 hlarge
        refine ⟨q, hq, ?_⟩
        dsimp only [G]
        simpa using hltq
      · obtain ⟨q, hq, hltq⟩ := hSmallSingleton p (e p) hp he2 hsmall hOrdP
        refine ⟨q, hq, ?_⟩
        dsimp only [G]
        simpa using hltq

end OMA.R_oeis_a350072_R2_H2_R1
