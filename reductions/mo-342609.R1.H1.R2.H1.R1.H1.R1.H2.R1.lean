import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1 of step mo-342609.R1.H1.R2.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy
-- The step asks that no odd window square u with at least four prime factors, divisible by 3
-- but not by 5 or 7, with a prime factor 1 mod 3, satisfies sigma(u) = u + phi(u).
-- Proved here (mod 9 obstruction): write u = 3^(c+2) w with 3 not dividing w. A prime
-- factor p = 1 mod 3 divides w, so 3 divides phi(w) and 9 divides u + phi(u). So 9 must
-- divide sigma(u). sigma(3^k) and sigma(p^e) for p = 2 mod 3 (e even) are 1 mod 3. For
-- p = 1 mod 3, sigma(p^e) = e + 1 mod 3, and if 3 divides e + 1 then sigma(p^e) = e + 1
-- mod 9 (the sum of p^j mod 9 has period 9 in the length). So 9 divides sigma(u) only if
-- two primes p = 1 mod 3 have exponent 2 mod 3, or one has exponent 8 mod 9.
-- Left: those two cases (H1, H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

/-- Two distinct prime factors 1 mod 3 with exponent 2 mod 3. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  sigma 1 u ≠ u + u.totient

/-- A prime factor 1 mod 3 with exponent 8 mod 9. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, p % 3 = 1 ∧ u.factorization p % 9 = 8) →
  sigma 1 u ≠ u + u.totient

lemma sum_mod9 (p n : ℕ) :
    (∑ j ∈ range n, p ^ j) % 9 = (∑ j ∈ range n, (p % 9) ^ j) % 9 := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := range n) (f := fun j => (p % 9) ^ j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.pow_mod]

lemma period (r : ℕ) (hr : (∑ x ∈ range 9, r ^ x) % 9 = 0) (m : ℕ) :
    ∀ k : ℕ, (∑ j ∈ range (m + 9 * k), r ^ j) % 9 = (∑ j ∈ range m, r ^ j) % 9
  | 0 => by simp
  | k + 1 => by
    rw [show m + 9 * (k + 1) = (m + 9 * k) + 9 by ring, Finset.sum_range_add]
    have e : ∑ x ∈ range 9, r ^ (m + 9 * k + x) = r ^ (m + 9 * k) * ∑ x ∈ range 9, r ^ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_add]
    rw [e, Nat.add_mod, Nat.mul_mod, hr, period r hr m k]
    simp

lemma table1 : ∀ r < 9, ∀ n < 9, r % 3 = 1 → n % 3 ≠ 0 → (∑ j ∈ range n, r ^ j) % 3 ≠ 0 := by
  decide +kernel

lemma table2 : ∀ r < 9, ∀ n < 9, r % 3 = 1 → n ≠ 0 → (∑ j ∈ range n, r ^ j) % 9 ≠ 0 := by
  decide +kernel

lemma hr9 : ∀ r < 9, r % 3 = 1 → (∑ x ∈ range 9, r ^ x) % 9 = 0 := by
  decide +kernel

lemma one_mod3 {p : ℕ} (hp : p % 3 = 1) (n : ℕ) :
    (n % 3 ≠ 0 → (∑ j ∈ range n, p ^ j) % 3 ≠ 0) ∧
    (n % 9 ≠ 0 → (∑ j ∈ range n, p ^ j) % 9 ≠ 0) := by
  have hr : (p % 9) % 3 = 1 := by omega
  have hlt : p % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have key : (∑ j ∈ range n, p ^ j) % 9 = (∑ j ∈ range (n % 9), (p % 9) ^ j) % 9 := by
    rw [sum_mod9]
    have hn : n = n % 9 + 9 * (n / 9) := (Nat.mod_add_div n 9).symm
    conv_lhs => rw [hn]
    exact period (p % 9) (hr9 _ hlt hr) _ _
  have t1 := table1 (p % 9) hlt (n % 9) (Nat.mod_lt _ (by norm_num)) hr
  have t2 := table2 (p % 9) hlt (n % 9) (Nat.mod_lt _ (by norm_num)) hr
  constructor
  · intro h3 h
    have h' : (∑ j ∈ range n, p ^ j) % 9 % 3 = 0 := by omega
    rw [key] at h'
    exact t1 (by omega) (by omega)
  · intro h9 h
    rw [key] at h
    exact t2 h9 h

lemma prod_not9 (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ s, ¬ 3 ∣ f p ∨ ¬ 9 ∣ f p)
    (huniq : ∀ p ∈ s, ∀ q ∈ s, 3 ∣ f p → 3 ∣ f q → p = q) : ¬ 9 ∣ ∏ p ∈ s, f p := by
  by_cases hall : ∀ p ∈ s, ¬ 3 ∣ f p
  · have hc : Nat.Coprime 3 (∏ p ∈ s, f p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hall p hp)
    intro h9
    have h3 : 3 ∣ ∏ p ∈ s, f p := dvd_trans ⟨3, rfl⟩ h9
    have := Nat.Coprime.eq_one_of_dvd hc h3
    omega
  · simp only [not_forall, not_not] at hall
    obtain ⟨p0, hp0, h30⟩ := hall
    rw [← Finset.mul_prod_erase s f hp0]
    have hc : Nat.Coprime 3 (∏ p ∈ s.erase p0, f p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      intro h3q
      exact (Finset.ne_of_mem_erase hq) (huniq q (Finset.mem_of_mem_erase hq) p0 hp0 h3q h30)
    have hc9 : Nat.Coprime 9 (∏ p ∈ s.erase p0, f p) := by
      have := Nat.Coprime.pow_left 2 hc
      simpa using this
    intro h9
    have := hc9.dvd_of_dvd_mul_right h9
    rcases h p0 hp0 with h' | h'
    · exact h' h30
    · exact h' this

lemma nine_dvd {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u)
    (hex : ∃ p ∈ u.primeFactors, p % 3 = 1) : 9 ∣ u + u.totient := by
  obtain ⟨c, w, hw, rfl⟩ := OMA.R_mo_342609_R1_H1_R2.sq_split Nat.prime_three hu
    (OMA.R_mo_342609_R1_H1_R2.sq_dvd Nat.prime_three hsq h3)
  have cop : Nat.Coprime (3 ^ (c + 1 + 1)) w :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hw).pow_left _
  obtain ⟨p, hp, hp1⟩ := hex
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at hp1
  have hpw : p ∣ w := by
    rcases (Nat.Prime.dvd_mul hpr).mp hpd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp
        (hpr.dvd_of_dvd_pow h)) hp3
    · exact h
  have htw : p.totient ∣ w.totient := Nat.totient_dvd_of_dvd hpw
  rw [Nat.totient_prime hpr] at htw
  have h3t : 3 ∣ w.totient := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) htw
  obtain ⟨t, ht⟩ := h3t
  rw [Nat.totient_mul cop, Nat.totient_prime_pow_succ Nat.prime_three, ht]
  exact ⟨3 ^ c * (w + 2 * t), by ring⟩

lemma fac_even {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) : ∃ m, u.factorization p = 2 * m := by
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
  refine ⟨r.factorization p, ?_⟩
  rw [hr, Nat.factorization_mul hr0 hr0]
  simp only [Finsupp.add_apply]
  ring

lemma core {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u)
    (hex : ∃ p ∈ u.primeFactors, p % 3 = 1)
    (hA : ¬ ∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
      u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2)
    (hB : ¬ ∃ p ∈ u.primeFactors, p % 3 = 1 ∧ u.factorization p % 9 = 8) :
    sigma 1 u ≠ u + u.totient := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  -- each factor: either not divisible by 3, or (p = 1 mod 3, exponent 2 mod 3) and not by 9
  have hfac : ∀ p ∈ u.primeFactors, (¬ 3 ∣ sigma 1 (p ^ u.factorization p)) ∨
      (p % 3 = 1 ∧ u.factorization p % 3 = 2 ∧ ¬ 9 ∣ sigma 1 (p ^ u.factorization p)) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr]
    by_cases hp3 : p = 3
    · subst hp3
      left
      have hk : u.factorization 3 ≠ 0 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three hu h3 |>.ne'
      obtain ⟨k, hk'⟩ : ∃ k, u.factorization 3 = k + 1 := ⟨u.factorization 3 - 1, by omega⟩
      rw [hk']
      have := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1.geom3_mod (k + 1)
      omega
    have h0 : p % 3 ≠ 0 := by
      intro h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    obtain ⟨m, hm⟩ := fac_even (p := p) hu hsq
    by_cases hp2 : p % 3 = 2
    · left
      rw [hm]
      have := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1.geom_mod hp2 m
      omega
    have hp1 : p % 3 = 1 := by omega
    have t := one_mod3 hp1 (u.factorization p + 1)
    by_cases he : u.factorization p % 3 = 2
    · right
      refine ⟨hp1, he, ?_⟩
      have h9 : (u.factorization p + 1) % 9 ≠ 0 := by
        intro h
        exact hB ⟨p, hp, hp1, by omega⟩
      intro hd
      exact t.2 h9 (Nat.mod_eq_zero_of_dvd hd)
    · left
      intro hd
      exact t.1 (by omega) (Nat.mod_eq_zero_of_dvd hd)
  have hnot : ¬ 9 ∣ sigma 1 u := by
    rw [hs]
    apply prod_not9
    · intro p hp
      rcases hfac p hp with h | ⟨_, _, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · intro p hp q hq h3p h3q
      by_contra hne
      rcases hfac p hp with h | ⟨hp1, hpe, _⟩
      · exact h h3p
      rcases hfac q hq with h | ⟨hq1, hqe, _⟩
      · exact h h3q
      exact hA ⟨p, hp, q, hq, hne, hp1, hq1, hpe, hqe⟩
  intro h
  rw [h] at hnot
  exact hnot (nine_dvd hu hsq h3 hex)

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  by_cases hA : ∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
      u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2
  · exact h1 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA
  by_cases hB : ∃ p ∈ u.primeFactors, p % 3 = 1 ∧ u.factorization p % 9 = 8
  · exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hB
  exact core hu0 hsq h3 hex hA hB

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1
