import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step is the j = 0 leaf of the mod 8 split.
-- Proved here (mod 27 obstruction): write u = 3^(c+2) w with 3 not dividing w. If 27 does not
-- divide u, then c = 0, and the two primes p, q = 1 mod 3 of the leaf give 9 | phi(w), so
-- u + phi(u) = 9 w + 6 phi(w) = 9 w mod 27 is not divisible by 27. For p = 1 mod 3,
-- sigma(p^e) = e + 1 mod 3, and sigma(p^e) = 0 mod 9 when e = 8 mod 9 (the sum of p^j mod 9
-- has period 9 in the length). So 27 divides sigma(u) if three distinct primes p = 1 mod 3
-- have exponent 2 mod 3, or if one prime p = 1 mod 3 has exponent 8 mod 9 (the other prime
-- of the pair gives the third factor 3). In both cases the equation fails when 27 does not
-- divide u.
-- Left: 27 does not divide u, at most two primes p = 1 mod 3 have exponent 2 mod 3, and no
-- prime p = 1 mod 3 has exponent 8 mod 9 (H1); 27 divides u (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- 27 does not divide u, at most two primes 1 mod 3 with exponent 2 mod 3, none with
exponent 8 mod 9. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  ¬ 27 ∣ u →
  (u.primeFactors.filter (fun p => p % 3 = 1 ∧ u.factorization p % 3 = 2)).card ≤ 2 →
  (∀ p ∈ u.primeFactors, p % 3 = 1 → u.factorization p % 9 ≠ 8) →
  sigma 1 u ≠ u + u.totient

/-- 27 divides u. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  27 ∣ u →
  sigma 1 u ≠ u + u.totient

lemma sum_mod3 {p : ℕ} (hp : p % 3 = 1) : ∀ n : ℕ, (∑ j ∈ range n, p ^ j) % 3 = n % 3
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, Nat.add_mod, sum_mod3 hp n, Nat.pow_mod, hp, one_pow]
    omega

lemma fdvd3 {p e : ℕ} (hp : p % 3 = 1) (he : e % 3 = 2) : 3 ∣ ∑ j ∈ range (e + 1), p ^ j := by
  apply Nat.dvd_of_mod_eq_zero
  rw [sum_mod3 hp]
  omega

lemma fdvd9 {p e : ℕ} (hp : p % 3 = 1) (he : e % 9 = 8) : 9 ∣ ∑ j ∈ range (e + 1), p ^ j := by
  apply Nat.dvd_of_mod_eq_zero
  obtain ⟨k, hk⟩ : ∃ k, e + 1 = 0 + 9 * k := ⟨(e + 1) / 9, by omega⟩
  have hr := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1.hr9 (p % 9)
    (Nat.mod_lt _ (by norm_num)) (by omega)
  rw [hk, OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1.sum_mod9,
    OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1.period (p % 9) hr 0 k]
  simp

lemma f3 {u p : ℕ} (hp : p ∈ u.primeFactors) (h1 : p % 3 = 1) (he : u.factorization p % 3 = 2) :
    3 ∣ sigma 1 (p ^ u.factorization p) := by
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact fdvd3 h1 he

lemma f9 {u p : ℕ} (hp : p ∈ u.primeFactors) (h1 : p % 3 = 1) (he : u.factorization p % 9 = 8) :
    9 ∣ sigma 1 (p ^ u.factorization p) := by
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact fdvd9 h1 he

lemma pair_dvd {s : Finset ℕ} (f : ℕ → ℕ) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    f a * f b ∣ ∏ p ∈ s, f p := by
  have hsub : ({a, b} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rwa [Finset.prod_insert (by simp [hab]), Finset.prod_singleton] at h

lemma triple_dvd {s : Finset ℕ} (f : ℕ → ℕ) {a b c : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : f a * (f b * f c) ∣ ∏ p ∈ s, f p := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rwa [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton] at h

lemma dvd_w {p k w : ℕ} (hpr : p.Prime) (hp1 : p % 3 = 1) (hpd : p ∣ 3 ^ k * w) : p ∣ w := by
  have hp3 : p ≠ 3 := by
    rintro rfl
    norm_num at hp1
  rcases (Nat.Prime.dvd_mul hpr).mp hpd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h)) hp3
  · exact h

lemma not27 {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u) (h27 : ¬ 27 ∣ u)
    (hA : ∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
      u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) : ¬ 27 ∣ u + u.totient := by
  obtain ⟨c, w, hw, rfl⟩ := OMA.R_mo_342609_R1_H1_R2.sq_split Nat.prime_three hu
    (OMA.R_mo_342609_R1_H1_R2.sq_dvd Nat.prime_three hsq h3)
  have hc : c = 0 := by
    by_contra hc
    apply h27
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    exact Dvd.intro (3 ^ d * w) (by ring)
  subst hc
  obtain ⟨p, hp, q, hq, hne, hp1, hq1, -, -⟩ := hA
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hqr := Nat.prime_of_mem_primeFactors hq
  have hpw : p ∣ w := dvd_w hpr hp1 (Nat.dvd_of_mem_primeFactors hp)
  have hqw : q ∣ w := dvd_w hqr hq1 (Nat.dvd_of_mem_primeFactors hq)
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hpr hqr).mpr hne
  have hpqw : p * q ∣ w := Nat.Coprime.mul_dvd_of_dvd_of_dvd cpq hpw hqw
  have ht := Nat.totient_dvd_of_dvd hpqw
  rw [Nat.totient_mul cpq, Nat.totient_prime hpr, Nat.totient_prime hqr] at ht
  have h3p : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3q : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h9 : 3 * 3 ∣ (p - 1) * (q - 1) := Nat.mul_dvd_mul h3p h3q
  obtain ⟨t, htt⟩ := dvd_trans h9 ht
  have cop : Nat.Coprime (3 ^ (0 + 1 + 1)) w :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hw).pow_left _
  rw [Nat.totient_mul cop, Nat.totient_prime_pow_succ Nat.prime_three, htt]
  have e : 3 ^ (0 + 1 + 1) * w + 3 ^ (0 + 1) * (3 - 1) * (3 * 3 * t) = 9 * w + 54 * t := by
    norm_num
    ring
  rw [e]
  omega

lemma sig_prod {u : ℕ} (hu : u ≠ 0) :
    sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
  rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
  rfl

lemma sig27_card {u : ℕ} (hu : u ≠ 0)
    (hcard : 2 < (u.primeFactors.filter (fun p => p % 3 = 1 ∧ u.factorization p % 3 = 2)).card) :
    27 ∣ sigma 1 u := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
  rw [Finset.mem_filter] at ha hb hc
  rw [sig_prod hu]
  have h := triple_dvd (fun p => sigma 1 (p ^ u.factorization p)) ha.1 hb.1 hc.1 hab hac hbc
  have h27 : 3 * (3 * 3) ∣ sigma 1 (a ^ u.factorization a) *
      (sigma 1 (b ^ u.factorization b) * sigma 1 (c ^ u.factorization c)) :=
    Nat.mul_dvd_mul (f3 ha.1 ha.2.1 ha.2.2)
      (Nat.mul_dvd_mul (f3 hb.1 hb.2.1 hb.2.2) (f3 hc.1 hc.2.1 hc.2.2))
  exact dvd_trans h27 h

lemma sig27_nine {u : ℕ} (hu : u ≠ 0)
    (hA : ∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
      u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2)
    (hB : ∃ p ∈ u.primeFactors, p % 3 = 1 ∧ u.factorization p % 9 = 8) :
    27 ∣ sigma 1 u := by
  obtain ⟨p, hp, hp1, hp8⟩ := hB
  obtain ⟨p0, hp0, q0, hq0, hne, hp01, hq01, hp0e, hq0e⟩ := hA
  have key : ∃ q ∈ u.primeFactors, q ≠ p ∧ q % 3 = 1 ∧ u.factorization q % 3 = 2 := by
    by_cases h : p0 = p
    · exact ⟨q0, hq0, fun e => hne (h.trans e.symm), hq01, hq0e⟩
    · exact ⟨p0, hp0, h, hp01, hp0e⟩
  obtain ⟨q, hq, hqp, hq1, hqe⟩ := key
  rw [sig_prod hu]
  have h := pair_dvd (fun p => sigma 1 (p ^ u.factorization p)) hp hq (Ne.symm hqp)
  have h27 : 9 * 3 ∣ sigma 1 (p ^ u.factorization p) * sigma 1 (q ^ u.factorization q) :=
    Nat.mul_dvd_mul (f9 hp hp1 hp8) (f3 hq hq1 hqe)
  exact dvd_trans h27 h

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  by_cases h27 : 27 ∣ u
  · exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27
  have hn := not27 hu0 hsq h3 h27 hA
  by_cases hB : ∃ p ∈ u.primeFactors, p % 3 = 1 ∧ u.factorization p % 9 = 8
  · intro h
    rw [← h] at hn
    exact hn (sig27_nine hu0 hA hB)
  by_cases hcard :
      2 < (u.primeFactors.filter (fun p => p % 3 = 1 ∧ u.factorization p % 3 = 2)).card
  · intro h
    rw [← h] at hn
    exact hn (sig27_card hu0 hcard)
  refine h1 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27 (by omega) ?_
  intro p hp hp1 he
  exact hB ⟨p, hp, hp1, he⟩

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
