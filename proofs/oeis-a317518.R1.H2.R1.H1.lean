import OMAReductions.R_oeis_a317518_R1_H2_R1
import Mathlib

/-!
A square highly composite number n above the bound is impossible. Let p be its
largest prime factor, so p^2 divides n. If 8 divides n, replacing 2p by a
Bertrand prime between p and 2p gives a smaller number with as many divisors.
Otherwise every exponent is at most 2; if p is at least 11, replacing p^2 by 64
does the same, and if p is at most 10 then n divides (10!)^2.
-/

private theorem hcnCardPow {p r : ℕ} (hp : p.Prime) (hc : p.Coprime r) (a : ℕ) :
    (p^a*r).divisors.card = (a+1)*r.divisors.card := by
  rw [(hc.pow_left a).card_divisors_mul, Nat.divisors_prime_pow hp]
  simp

/-- Multiplying by a prime p with p^j dividing m raises the divisor count by at most (j+2)/(j+1). -/
private theorem hcnUp {p m j : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p^j ∣ m) :
    (p*m).divisors.card * (j+1) ≤ m.divisors.card * (j+2) := by
  have := (hp.pow_dvd_iff_le_factorization hm).1 h
  rw [← Nat.ordProj_mul_ordCompl_eq_self m p, ← mul_assoc, ← pow_succ']
  simp only [hcnCardPow hp (Nat.coprime_ordCompl hp hm)]
  nlinarith

/-- Multiplying by 2^k when 8 does not divide m raises the divisor count by at least (k+3)/3. -/
private theorem hcnDown {m k : ℕ} (hm : m ≠ 0) (h : ¬ 8 ∣ m) :
    m.divisors.card * (k+3) ≤ (2^k*m).divisors.card * 3 := by
  have : m.factorization 2 ≤ 2 := not_lt.1 fun h' =>
    h ((Nat.prime_two.pow_dvd_iff_le_factorization hm).2 h')
  rw [← Nat.ordProj_mul_ordCompl_eq_self m 2, ← mul_assoc, ← pow_add]
  simp only [hcnCardPow Nat.prime_two (Nat.coprime_ordCompl Nat.prime_two hm)]
  nlinarith [Nat.mul_le_mul_left k this]

theorem OMA.solution : OMA.R_oeis_a317518_R1_H2_R1.H1 := by
  intro n hn hrec s he
  have hn0 := hrec.1.ne'
  obtain ⟨p, hpm, hmax⟩ := n.primeFactors.exists_max_image id (Nat.nonempty_primeFactors.2 (by omega))
  obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hpm
  have hp2 : p^2 ∣ n := he ▸ pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow (he ▸ hpd)) 2
  by_cases h8 : 8 ∣ n
  · obtain ⟨q, hq, hpq, hqp⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hq2 : q < 2*p :=
      hqp.lt_of_ne (by rintro rfl; exact Nat.not_prime_mul (by decide) hp.one_lt.ne' hq)
    obtain ⟨y, hy⟩ : 2*p^2 ∣ n := by
      rcases hp.eq_two_or_odd' with rfl | ho
      · exact h8
      · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 ho.pow) (by omega) hp2
    obtain rfl : n = 2*(p*(p*y)) := by rw [hy]; ring
    have hpy : p*y ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hn0)
    have := hcnUp Nat.prime_two (right_ne_zero_of_mul hn0) (j := 2) (show 4 ∣ _ by omega)
    have := hcnUp hp hpy (j := 1) (by simp)
    have h3 := hcnCardPow hq (hq.coprime_iff_not_dvd.2 fun h => not_le.2 hpq
      (hmax q (hq.mem_primeFactors ((h.mul_left _).mul_left _) hn0))) 1
    rw [pow_one] at h3
    have := hrec.2 (q*(p*y)) (Nat.pos_of_ne_zero (mul_ne_zero hq.ne_zero hpy))
      (by nlinarith [Nat.pos_of_ne_zero hpy])
    omega
  by_cases h11 : 11 ≤ p
  · obtain ⟨r, rfl⟩ := hp2
    have hr := right_ne_zero_of_mul hn0
    have := hcnUp hp (mul_ne_zero hp.ne_zero hr) (j := 1) (by simp)
    have := hcnUp hp hr (j := 0) (by simp)
    have := hcnDown (k := 6) hr fun h => h8 (h.mul_left _)
    have h4 := hrec.2 (2^6*r) (by positivity)
      (Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pos_of_ne_zero hr))
    rw [sq, mul_assoc] at h4
    omega
  have : n ∣ Nat.factorial 10 ^ 2 :=
    (Nat.factorization_prime_le_iff_dvd hn0 (by positivity)).1 fun q hq => by
      by_cases h : q ∣ n
      · refine le_trans (not_lt.1 fun h' => ?_) ((hq.pow_dvd_iff_le_factorization (by positivity)).1
          (pow_dvd_pow_of_dvd (Nat.dvd_factorial hq.pos
            ((hmax q (hq.mem_primeFactors h hn0)).trans (by omega : p ≤ 10))) 2))
        -- an exponent above 2 at q: replacing q by 2 keeps at least as many divisors
        have h3 : q^3 ∣ n := (hq.pow_dvd_iff_le_factorization hn0).2 h'
        obtain ⟨m, rfl⟩ := h
        have hm := right_ne_zero_of_mul hn0
        have := hcnUp hq hm (j := 2) (Nat.dvd_of_mul_dvd_mul_left hq.pos (by rwa [← pow_succ']))
        have := hcnDown (k := 1) hm fun h => h8 (h.mul_left _)
        have := hrec.2 (2^1*m) (by positivity) (Nat.mul_lt_mul_of_pos_right
          (hq.two_le.lt_of_ne (by rintro rfl; exact h8 h3)) (Nat.pos_of_ne_zero hm))
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd h]
  exact not_lt.2 (Nat.le_of_dvd (by positivity) this) (lt_trans (by decide) hn)
