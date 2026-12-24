import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1 of step mo-342609.R1.H1.R2.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step asks that no odd square u with at least three prime factors, divisible by 3 but
-- not by 5 or 7, satisfies sigma(u) = u + phi(u).
-- Proved here (mod 3 obstruction): 9 divides u, so 3 divides u and phi(u). If every prime
-- factor p other than 3 has p % 3 = 2, then sigma(3^a) is 1 mod 3 and sigma(p^e) is 1 mod 3
-- (e is even), so sigma(u) is 1 mod 3 and cannot equal u + phi(u).
-- Proved here (window): with a = prod p, b = prod (p - 1), T = prod (p^2 + p + 1) over the
-- prime factors, sigma(n) phi(n) < n^2 gives b (a + b) < a^2, and exponents at least 2 give
-- T <= a (a + b).
-- Left: such squares in the window with a prime factor 1 mod 3, with exactly three prime
-- factors (H1) or at least four (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- Window squares with a prime factor 1 mod 3 and exactly three prime factors. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → u.primeFactors.card = 3 → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

/-- Window squares with a prime factor 1 mod 3 and at least four prime factors. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

lemma pp_bound {p : ℕ} (hp : p.Prime) (c : ℕ) :
    sigma 1 (p ^ (c + 1)) * (p ^ (c + 1)).totient < p ^ (c + 1) * p ^ (c + 1) := by
  rw [Nat.totient_prime_pow_succ hp, sigma_one_apply_prime_pow hp]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  have g := OMA.R_mo_342609_R1_H1_R2.geom q (c + 1 + 1)
  generalize ∑ k ∈ range (c + 1 + 1), (q + 1) ^ k = S at g ⊢
  have hP : 0 < (q + 1) ^ c := by positivity
  have e : S * ((q + 1) ^ c * q) = (q + 1) ^ c * (S * q) := by ring
  have e2 : (q + 1) ^ (c + 1) * (q + 1) ^ (c + 1) = (q + 1) ^ c * (q + 1) ^ (c + 1 + 1) := by ring
  rw [e, e2, ← g]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hP

lemma sig_tot_le : ∀ n : ℕ, sigma 1 n * n.totient ≤ n * n ∧
    (1 < n → sigma 1 n * n.totient < n * n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    have := pp_bound hp c
    exact ⟨this.le, fun _ => this⟩
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    have s := iha.2 ha
    have t := ihb.2 hb
    have key : sigma 1 (a * b) * (a * b).totient < a * b * (a * b) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
      have e1 : sigma 1 a * sigma 1 b * (a.totient * b.totient) =
          (sigma 1 a * a.totient) * (sigma 1 b * b.totient) := by ring
      have e2 : a * b * (a * b) = (a * a) * (b * b) := by ring
      rw [e1, e2]
      exact Nat.mul_lt_mul'' s t
    exact ⟨key.le, fun _ => key⟩

lemma final {u P Q : ℕ} (_hu : 0 < u) (_hP : 0 < P) (hid : u.totient * P = u * Q)
    (hs : sigma 1 u * u.totient < u * u) (hPQ : P * P ≤ (P + Q) * Q) :
    sigma 1 u ≠ u + u.totient := by
  intro h
  rw [h] at hs
  have m := Nat.mul_lt_mul_of_pos_right hs (show 0 < P * P by positivity)
  have e1 : (u + u.totient) * u.totient * (P * P) =
      (u * P + u.totient * P) * (u.totient * P) := by ring
  rw [e1, hid] at m
  have e2 : (u * P + u * Q) * (u * Q) = (u * u) * ((P + Q) * Q) := by ring
  rw [e2] at m
  have := Nat.lt_of_mul_lt_mul_left m
  omega

lemma pp_lower {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    p ^ k * (p * p + p + 1) ≤ sigma 1 (p ^ k) * (p * p) := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 + 1 := ⟨k - 2, by omega⟩
  have h := OMA.R_mo_342609_R1_H1_R2.sig_ge2 hp c
  calc p ^ (c + 1 + 1) * (p * p + p + 1) = (p ^ c * (p * p + p + 1)) * (p * p) := by ring
    _ ≤ sigma 1 (p ^ (c + 1 + 1)) * (p * p) := Nat.mul_le_mul_right _ h

lemma sigma_lower {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) :
    u * ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤ sigma 1 u * ∏ p ∈ u.primeFactors, (p * p) := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hu' := Nat.prod_primeFactors_pow_factorization hu
  calc u * ∏ p ∈ u.primeFactors, (p * p + p + 1)
      = (∏ p ∈ u.primeFactors, p ^ u.factorization p) *
          ∏ p ∈ u.primeFactors, (p * p + p + 1) := by
        rw [← hu']
    _ = ∏ p ∈ u.primeFactors, (p ^ u.factorization p * (p * p + p + 1)) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p) * (p * p)) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have h2 : p * p ∣ u :=
          OMA.R_mo_342609_R1_H1_R2.sq_dvd hpr hsq (Nat.dvd_of_mem_primeFactors hp)
        have hk : 2 ≤ u.factorization p := by
          rw [← pow_two] at h2
          exact (hpr.pow_dvd_iff_le_factorization hu).mp h2
        exact pp_lower hpr hk
    _ = sigma 1 u * ∏ p ∈ u.primeFactors, (p * p) := by
        rw [Finset.prod_mul_distrib, hs]

lemma lower_final {u a b T : ℕ} (hu : 0 < u) (ha : 0 < a) (hid : u.totient * a = u * b)
    (hs : u * T ≤ sigma 1 u * (a * a)) (hT : a * (a + b) < T) :
    sigma 1 u ≠ u + u.totient := by
  intro h
  rw [h] at hs
  have m := Nat.mul_le_mul_right a hs
  have e1 : (u + u.totient) * (a * a) * a = (u * a + u.totient * a) * (a * a) := by ring
  rw [e1, hid] at m
  have e2 : (u * a + u * b) * (a * a) = (u * a) * (a * (a + b)) := by ring
  have e3 : u * T * a = (u * a) * T := by ring
  rw [e2, e3] at m
  have := Nat.le_of_mul_le_mul_left m (Nat.mul_pos hu ha)
  omega

lemma pow_even_mod {p : ℕ} (hp : p % 3 = 2) (m : ℕ) : p ^ (2 * m) % 3 = 1 := by
  have h : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp]
  rw [pow_mul, Nat.pow_mod, h, one_pow]
  norm_num

lemma pow_odd_mod {p : ℕ} (hp : p % 3 = 2) (m : ℕ) : p ^ (2 * m + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_even_mod hp, hp]

lemma geom_mod {p : ℕ} (hp : p % 3 = 2) : ∀ m : ℕ, (∑ j ∈ range (2 * m + 1), p ^ j) % 3 = 1
  | 0 => by simp
  | m + 1 => by
    have h1 := geom_mod hp m
    have h2 := pow_odd_mod hp m
    have h4 : p ^ (2 * m + 2) % 3 = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring]
      exact pow_even_mod hp _
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    omega

lemma geom3_mod (k : ℕ) : (∑ j ∈ range (k + 1), 3 ^ j) % 3 = 1 := by
  rw [Finset.sum_range_succ']
  have hd : 3 ∣ ∑ j ∈ range k, 3 ^ (j + 1) :=
    Finset.dvd_sum (fun j _ => dvd_pow_self 3 (Nat.succ_ne_zero j))
  simp only [pow_zero]
  omega

lemma mod3_case {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u)
    (hall : ∀ p ∈ u.primeFactors, p ≠ 3 → p % 3 = 2) :
    sigma 1 u ≠ u + u.totient := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hsm : sigma 1 u % 3 = 1 := by
    rw [hs, Finset.prod_nat_mod]
    rw [Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr]
    by_cases hp3 : p = 3
    · subst hp3
      exact geom3_mod _
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
      have he : u.factorization p = 2 * r.factorization p := by
        rw [hr, Nat.factorization_mul hr0 hr0]
        simp only [Finsupp.add_apply]
        ring
      rw [he]
      exact geom_mod (hall p hp hp3) _
  have h9 : 3 * 3 ∣ u := OMA.R_mo_342609_R1_H1_R2.sq_dvd Nat.prime_three hsq h3
  have ht9 : (3 * 3).totient ∣ u.totient := Nat.totient_dvd_of_dvd h9
  have h6 : (3 * 3).totient = 3 ^ 1 * (3 - 1) := by
    rw [show 3 * 3 = 3 ^ (1 + 1) by norm_num]
    exact Nat.totient_prime_pow_succ Nat.prime_three 1
  have ht3 : 3 ∣ u.totient := by
    rw [h6] at ht9
    exact dvd_trans ⟨3 - 1, by ring⟩ ht9
  intro h
  rw [h] at hsm
  omega

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 u hodd hsq hc3 h3 h5 h7
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hu1 : 1 < u := by
    rcases Nat.lt_or_ge 1 u with h | h
    · exact h
    · exfalso
      have : u = 1 := by omega
      subst this
      simp at hc3
  by_cases hex : ∃ p ∈ u.primeFactors, p % 3 = 1
  · have hid := Nat.totient_mul_prod_primeFactors u
    have ha : 0 < ∏ p ∈ u.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    by_cases hup : (∏ p ∈ u.primeFactors, (p - 1)) *
        (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
        (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p)
    · by_cases hlow : ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
          (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1))
      · by_cases hc4 : 4 ≤ u.primeFactors.card
        · exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow
        · exact h1 u hodd hsq (by omega) h3 h5 h7 hex hup hlow
      · have hs := sigma_lower hu0 hsq
        rw [Finset.prod_mul_distrib] at hs
        exact lower_final (by omega) ha hid hs (not_le.mp hlow)
    · exact final (by omega) ha hid ((sig_tot_le u).2 hu1) (by
        have h := not_lt.mp hup
        rw [Nat.mul_comm (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1))]
        exact h)
  · apply mod3_case hu0 hsq h3
    intro p hp hp3
    push_neg at hex
    have hne := hex p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h0 : p % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd).symm
    omega

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1
