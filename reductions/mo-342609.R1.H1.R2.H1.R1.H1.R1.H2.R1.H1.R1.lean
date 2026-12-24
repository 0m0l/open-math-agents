import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1 of step mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy
-- The step asks that no odd window square u with at least four prime factors, divisible by 3
-- but not by 5 or 7, with two prime factors 1 mod 3 of exponent 2 mod 3, satisfies
-- sigma(u) = u + phi(u).
-- Proved here (mod 4 obstruction): u is an odd square, so u = 1 mod 4. u has two odd prime
-- factors, so 4 divides phi(u), and u + phi(u) = 1 mod 4. For p = 3 mod 4 and e even,
-- sigma(p^e) = 1 mod 4. For p = 1 mod 4, sigma(p^e) = e + 1 mod 4, which is 3 mod 4 exactly
-- when e = 2 mod 4. So sigma(u) = (-1)^k mod 4, where k counts the prime factors p = 1 mod 4
-- with exponent 2 mod 4. If k is odd the equation fails.
-- Left: k = 0 (H1) and k even with k at least 2 (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

/-- No prime factor 1 mod 4 has exponent 2 mod 4. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  sigma 1 u ≠ u + u.totient

/-- A positive even number of prime factors 1 mod 4 have exponent 2 mod 4. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  2 ≤ (u.primeFactors.filter (fun p => p % 4 = 1 ∧ u.factorization p % 4 = 2)).card →
  Even (u.primeFactors.filter (fun p => p % 4 = 1 ∧ u.factorization p % 4 = 2)).card →
  sigma 1 u ≠ u + u.totient

lemma alt_sum (m : ℕ) : (∑ j ∈ range (2 * m + 1), (-1 : ZMod 4) ^ j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : (-1 : ZMod 4) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; simp
    have h2 : (-1 : ZMod 4) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; simp
    rw [h1, h2]
    ring

lemma factor_cast {p e : ℕ} (hp : p % 2 = 1) (he : e % 2 = 0) :
    ((∑ j ∈ range (e + 1), p ^ j : ℕ) : ZMod 4) =
      if p % 4 = 1 ∧ e % 4 = 2 then -1 else 1 := by
  push_cast
  have hpc : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h13 with h | h
  · rw [hpc, h]
    simp only [Nat.cast_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hec : (e : ZMod 4) = ((e % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod e 4).symm
    have h02 : e % 4 = 0 ∨ e % 4 = 2 := by omega
    push_cast
    rcases h02 with h' | h'
    · rw [hec, h']
      simp
    · rw [hec, h']
      simp
      decide
  · rw [hpc, h]
    obtain ⟨m, rfl⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    have h3 : ((3 : ℕ) : ZMod 4) = -1 := by decide
    rw [h3, alt_sum]
    simp

lemma four_dvd_totient {u : ℕ} (hu : u ≠ 0) (hodd : Odd u) (hc : 2 ≤ u.primeFactors.card) :
    4 ∣ u.totient := by
  have hne : u.primeFactors.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨p, hp⟩ := hne
  have hpr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, w, hw, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu p hpr.ne_one
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hw (hk ▸ hpd)
  have hw1 : w ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    rw [hk, Nat.primeFactors_prime_pow hk0 hpr] at hc
    simp at hc
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hk
    exact hu hk
  have hwodd : Odd w := Odd.of_dvd_nat hodd ⟨p ^ k, by rw [hk]; ring⟩
  have hpodd : Odd p := Odd.of_dvd_nat hodd hpd
  have hw2 : 2 < w := by
    rcases hwodd with ⟨t, ht⟩
    omega
  have hp3 : 3 ≤ p := by
    have := hpr.two_le
    rcases hpodd with ⟨t, ht⟩
    omega
  have hpk : 2 < p ^ k := by
    have : p ≤ p ^ k := Nat.le_self_pow hk0 p
    omega
  have cop : Nat.Coprime (p ^ k) w :=
    ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hw).pow_left k
  rw [hk, Nat.totient_mul cop]
  obtain ⟨a, ha⟩ := Nat.totient_even hpk
  obtain ⟨b, hb⟩ := Nat.totient_even hw2
  rw [ha, hb]
  exact ⟨a * b, by ring⟩

lemma mod4_case {u : ℕ} (hu : u ≠ 0) (hodd : Odd u) (hsq : IsSquare u)
    (hc : 2 ≤ u.primeFactors.card)
    (hk : Odd (u.primeFactors.filter (fun p => p % 4 = 1 ∧ u.factorization p % 4 = 2)).card) :
    sigma 1 u ≠ u + u.totient := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hcast : ((sigma 1 u : ℕ) : ZMod 4) = -1 := by
    rw [hs]
    push_cast
    rw [Finset.prod_congr rfl (g := fun p =>
      if p % 4 = 1 ∧ u.factorization p % 4 = 2 then (-1 : ZMod 4) else 1)]
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      exact Odd.neg_one_pow hk
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨m, hm⟩ := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1.fac_even (p := p) hu hsq
    rw [sigma_one_apply_prime_pow hpr]
    have := factor_cast (p := p) (e := u.factorization p) (Nat.odd_iff.mp hpodd) (by omega)
    exact this
  have hu4 : u % 4 = 1 := by
    obtain ⟨r, rfl⟩ := hsq
    have hr : r % 2 = 1 := by
      rcases Nat.even_or_odd r with h | h
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd) (h.mul_right r)
      · exact Nat.odd_iff.mp h
    have h13 : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases h13 with h | h <;> simp [Nat.mul_mod, h]
  obtain ⟨t, ht⟩ := four_dvd_totient hu hodd hc
  intro h
  have e := congrArg (fun z : ℕ => (z : ZMod 4)) h
  rw [hcast] at e
  have hu' : (u : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod u 4, hu4]; simp
  have ht' : (u.totient : ZMod 4) = 0 := by
    rw [ht]; push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  push_cast at e
  rw [hu', ht'] at e
  revert e
  decide

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  rcases Nat.even_or_odd
      (u.primeFactors.filter (fun p => p % 4 = 1 ∧ u.factorization p % 4 = 2)).card with
    hev | hodk
  · by_cases hz : (u.primeFactors.filter (fun p => p % 4 = 1 ∧ u.factorization p % 4 = 2)).card = 0
    · apply h1 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA
      intro p hp hp1 hp2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz hp ⟨hp1, hp2⟩
    · have h2le : 2 ≤
          (u.primeFactors.filter (fun p => p % 4 = 1 ∧ u.factorization p % 4 = 2)).card := by
        rcases hev with ⟨t, ht⟩
        omega
      exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA h2le hev
  · exact mod4_case hu0 hodd hsq (by omega) hodk

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
