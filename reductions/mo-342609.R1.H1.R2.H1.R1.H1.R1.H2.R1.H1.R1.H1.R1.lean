import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step is the k = 0 leaf of the mod 4 split: no prime p = 1 mod 4 has exponent 2 mod 4.
-- Proved here (mod 8 obstruction): u is an odd square, so u = 1 mod 8. u has three odd prime
-- factors, so 8 divides phi(u), and u + phi(u) = 1 mod 8. For odd x in ZMod 8, x^2 = 1, so
-- sigma(p^(2m)) = 1 + m(1 + p) mod 8. Under the leaf hypothesis this is 5 exactly when
-- (p = 3 mod 8 and e = 2 mod 4) or (p = 1 mod 4 and e = 4 mod 8), and 1 otherwise.
-- So sigma(u) = 5^j mod 8, where j counts those prime factors. If j is odd the equation fails.
-- Left: j = 0 (H1) and j even with j at least 2 (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- No prime factor is of mod 8 type 5. -/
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
  sigma 1 u ≠ u + u.totient

/-- A positive even number of prime factors are of mod 8 type 5. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  2 ≤ (u.primeFactors.filter (fun p => (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))).card →
  Even (u.primeFactors.filter (fun p => (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))).card →
  sigma 1 u ≠ u + u.totient

lemma pair_sum (x : ZMod 8) (hx : x ^ 2 = 1) (m : ℕ) :
    (∑ j ∈ range (2 * m + 1), x ^ j) = 1 + (m : ZMod 8) * (1 + x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : x ^ (2 * m + 1) = x := by
      rw [pow_succ, pow_mul, hx, one_pow, one_mul]
    have h2 : x ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, hx, one_pow]
    rw [h1, h2]
    push_cast
    ring

lemma sq_tab : ∀ a : ℕ, a < 8 → a % 2 = 1 → ((a : ZMod 8)) ^ 2 = 1 := by
  decide

lemma tab : ∀ a : ℕ, a < 8 → ∀ b : ℕ, b < 8 → a % 2 = 1 → ¬ (a % 4 = 1 ∧ (2 * b) % 4 = 2) →
    (1 + (b : ZMod 8) * (1 + (a : ZMod 8))) =
      if (a % 8 = 3 ∧ (2 * b) % 4 = 2) ∨ (a % 4 = 1 ∧ (2 * b) % 8 = 4) then 5 else 1 := by
  decide

lemma factor_cast8 {p e : ℕ} (hp : p % 2 = 1) (he : e % 2 = 0) (hn : ¬ (p % 4 = 1 ∧ e % 4 = 2)) :
    ((∑ j ∈ range (e + 1), p ^ j : ℕ) : ZMod 8) =
      if (p % 8 = 3 ∧ e % 4 = 2) ∨ (p % 4 = 1 ∧ e % 8 = 4) then 5 else 1 := by
  push_cast
  obtain ⟨m, rfl⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
  have hx : ((p : ZMod 8)) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod p 8]
    exact sq_tab (p % 8) (Nat.mod_lt _ (by norm_num)) (by omega)
  rw [pair_sum _ hx m, ← ZMod.natCast_mod p 8, ← ZMod.natCast_mod m 8]
  rw [tab (p % 8) (Nat.mod_lt _ (by norm_num)) (m % 8) (Nat.mod_lt _ (by norm_num))
    (by omega) (by omega)]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma eight_dvd_totient {u : ℕ} (hu : u ≠ 0) (hodd : Odd u) (hc : 3 ≤ u.primeFactors.card) :
    8 ∣ u.totient := by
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
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hk
    exact hu hk
  have hwodd : Odd w := Odd.of_dvd_nat hodd ⟨p ^ k, by rw [hk]; ring⟩
  have hpodd : Odd p := Odd.of_dvd_nat hodd hpd
  have hp3 : 3 ≤ p := by
    have := hpr.two_le
    rcases hpodd with ⟨t, ht⟩
    omega
  have hpk : 2 < p ^ k := by
    have : p ≤ p ^ k := Nat.le_self_pow hk0 p
    omega
  have hunion : u.primeFactors = (p ^ k).primeFactors ∪ w.primeFactors := by
    rw [hk]
    exact Nat.primeFactors_mul (pow_ne_zero _ hpr.ne_zero) hw0
  rw [Nat.primeFactors_prime_pow hk0 hpr] at hunion
  have hle := Finset.card_union_le {p} w.primeFactors
  rw [← hunion, Finset.card_singleton] at hle
  have hcw : 2 ≤ w.primeFactors.card := by omega
  have h4 := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1.four_dvd_totient hw0 hwodd hcw
  have cop : Nat.Coprime (p ^ k) w :=
    ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hw).pow_left k
  rw [hk, Nat.totient_mul cop]
  have h2 : 2 ∣ (p ^ k).totient := even_iff_two_dvd.mp (Nat.totient_even hpk)
  have := Nat.mul_dvd_mul h2 h4
  simpa using this

lemma mod8_case {u : ℕ} (hu : u ≠ 0) (hodd : Odd u) (hsq : IsSquare u)
    (hc : 3 ≤ u.primeFactors.card)
    (hk : ∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2)
    (hj : Odd (u.primeFactors.filter (fun p => (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
      (p % 4 = 1 ∧ u.factorization p % 8 = 4))).card) :
    sigma 1 u ≠ u + u.totient := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hcast : ((sigma 1 u : ℕ) : ZMod 8) = 5 := by
    rw [hs]
    push_cast
    rw [Finset.prod_congr rfl (g := fun p =>
      if (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨ (p % 4 = 1 ∧ u.factorization p % 8 = 4)
      then (5 : ZMod 8) else 1)]
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      obtain ⟨t, ht⟩ := hj
      rw [ht, pow_succ, pow_mul, show (5 : ZMod 8) ^ 2 = 1 by decide, one_pow, one_mul]
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨m, hm⟩ := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1.fac_even (p := p) hu hsq
    rw [sigma_one_apply_prime_pow hpr]
    have hn : ¬ (p % 4 = 1 ∧ u.factorization p % 4 = 2) := fun h => hk p hp h.1 h.2
    exact factor_cast8 (p := p) (e := u.factorization p) (Nat.odd_iff.mp hpodd) (by omega) hn
  have hu8 : u % 8 = 1 := by
    obtain ⟨r, rfl⟩ := hsq
    have hr : r % 2 = 1 := by
      rcases Nat.even_or_odd r with h | h
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd) (h.mul_right r)
      · exact Nat.odd_iff.mp h
    have h8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.mul_mod, h]
  obtain ⟨t, ht⟩ := eight_dvd_totient hu hodd hc
  intro h
  have e := congrArg (fun z : ℕ => (z : ZMod 8)) h
  rw [hcast] at e
  have hu' : (u : ZMod 8) = 1 := by
    rw [← ZMod.natCast_mod u 8, hu8]; simp
  have ht' : (u.totient : ZMod 8) = 0 := by
    rw [ht]; push_cast
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul]
  push_cast at e
  rw [hu', ht'] at e
  revert e
  decide

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  rcases Nat.even_or_odd
      (u.primeFactors.filter (fun p => (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
        (p % 4 = 1 ∧ u.factorization p % 8 = 4))).card with hev | hodj
  · by_cases hz : (u.primeFactors.filter (fun p => (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
        (p % 4 = 1 ∧ u.factorization p % 8 = 4))).card = 0
    · apply h1 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk
      intro p hp hB
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz hp hB
    · have h2le : 2 ≤ (u.primeFactors.filter (fun p => (p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
          (p % 4 = 1 ∧ u.factorization p % 8 = 4))).card := by
        rcases hev with ⟨t, ht⟩
        omega
      exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk h2le hev
  · exact mod8_case hu0 hodd hsq (by omega) hk hodj

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
