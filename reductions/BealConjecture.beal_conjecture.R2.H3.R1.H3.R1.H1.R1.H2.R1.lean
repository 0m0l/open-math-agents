import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1.H2
-- Credit: @njridings
-- Proves unconditionally for odd coprime a, b > 1 with a % 8 + b % 8 = 8,
-- primes 2 < p < q outside {(3, 5), (3, 7)}, and a^p + b^q = 2^k (3 < k):
--   1. Universal lower bound 12 <= k (4096 | a^p + b^q) and sharp cubic bound 18 <= k
--      (262144 | a^3 + b^q) whenever p = 3 (since q >= 11 forces 3^3 + 3^11 = 177174 > 2^17).
--   2. Exact mod-3 parity invariant: (k % 2 = 0 and (a + b) % 3 = 1) or (k % 2 = 1 and (a + b) % 3 = 2).
--   3. Exact mod-16 obstruction: (a^p + b^q) % 16 = 0 and a^p % 16 + b^q % 16 = 16.
-- Splits cleanly into H1 (cubic branch p = 3, 11 <= q, 18 <= k) and H2 (high-prime branch 5 <= p < q, 12 <= k).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

private theorem pow_odd_mod_three (x : ℕ) {n : ℕ} (hn : Odd n) : x ^ n % 3 = x % 3 := by
  obtain ⟨m, rfl⟩ := hn
  have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [Nat.pow_mod, h, zero_pow (by omega : 2 * m + 1 ≠ 0)]
    decide
  · rw [Nat.pow_mod, h, one_pow]
    decide
  · have hsq : x ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, h]
    calc x ^ (2 * m + 1) % 3 = ((x ^ 2) ^ m * x) % 3 := by rw [pow_succ, pow_mul]
      _ = (((x ^ 2) ^ m % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ 3
      _ = (((x ^ 2 % 3) ^ m % 3) * (x % 3)) % 3 := by rw [Nat.pow_mod]
      _ = ((1 ^ m % 3) * (x % 3)) % 3 := by rw [hsq]
      _ = (1 * (x % 3)) % 3 := by rw [one_pow, show 1 % 3 = 1 by decide]
      _ = x % 3 := by rw [one_mul, Nat.mod_mod]

private theorem two_pow_mod_three (k : ℕ) :
    (k % 2 = 0 ∧ 2 ^ k % 3 = 1) ∨ (k % 2 = 1 ∧ 2 ^ k % 3 = 2) := by
  by_cases hk : k % 2 = 0
  · left
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    refine ⟨hk, ?_⟩
    calc 2 ^ (2 * m) % 3 = (2 ^ 2) ^ m % 3 := by rw [pow_mul]
      _ = (2 ^ 2 % 3) ^ m % 3 := Nat.pow_mod _ _ 3
      _ = 1 ^ m % 3 := by rw [show 2 ^ 2 % 3 = 1 by decide]
      _ = 1 := by rw [one_pow]; decide
  · right
    have hk1 : k % 2 = 1 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    refine ⟨hk1, ?_⟩
    calc 2 ^ (2 * m + 1) % 3 = ((2 ^ 2) ^ m * 2) % 3 := by rw [pow_succ, pow_mul]
      _ = (((2 ^ 2) ^ m % 3) * (2 % 3)) % 3 := Nat.mul_mod _ _ 3
      _ = (((2 ^ 2 % 3) ^ m % 3) * (2 % 3)) % 3 := by rw [Nat.pow_mod]
      _ = ((1 ^ m % 3) * (2 % 3)) % 3 := by rw [show 2 ^ 2 % 3 = 1 by decide]
      _ = 2 := by rw [one_pow]; decide

private theorem odd_pow_odd_mod2 {x n : ℕ} (hx : x % 2 = 1) : x ^ n % 2 = 1 := by
  rw [Nat.pow_mod, hx, one_pow]
  rfl

def H1 : Prop :=
  ∀ a b q k : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    q.Prime → 11 ≤ q → 18 ≤ k →
    ((k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2)) →
    (a ^ 3 + b ^ q) % 16 = 0 → a ^ 3 % 16 + b ^ q % 16 = 16 →
    262144 ∣ a ^ 3 + b ^ q → a ^ 3 + b ^ q ≠ 2 ^ k

def H2 : Prop :=
  ∀ a b p q k : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    p.Prime → q.Prime → 5 ≤ p → p < q → 7 ≤ q → 12 ≤ k →
    ((k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2)) →
    (a ^ p + b ^ q) % 16 = 0 → a ^ p % 16 + b ^ q % 16 = 16 →
    4096 ∣ a ^ p + b ^ q → a ^ p + b ^ q ≠ 2 ^ k

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b p q k ha hb hoa hob hg hab hp hpq hpp hqp hk h35 h37 heq
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hqp.odd_of_ne_two (by omega)
  have hmod3 : (k % 2 = 0 ∧ (a + b) % 3 = 1) ∨ (k % 2 = 1 ∧ (a + b) % 3 = 2) := by
    have h1eq : (a ^ p + b ^ q) % 3 = 2 ^ k % 3 := congrArg (· % 3) heq
    rw [Nat.add_mod, pow_odd_mod_three a hp_odd, pow_odd_mod_three b hq_odd, ← Nat.add_mod] at h1eq
    rcases two_pow_mod_three k with ⟨hk0, h2k1⟩ | ⟨hk1, h2k2⟩
    · left; exact ⟨hk0, by omega⟩
    · right; exact ⟨hk1, by omega⟩
  have h16_0 : (a ^ p + b ^ q) % 16 = 0 := by
    have h16k : 16 ∣ 2 ^ k := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide]
      exact pow_dvd_pow 2 (by omega)
    rw [heq]
    exact Nat.mod_eq_zero_of_dvd h16k
  have h16_sum : a ^ p % 16 + b ^ q % 16 = 16 := by
    have hap_odd : a ^ p % 2 = 1 := odd_pow_odd_mod2 hoa
    have hbq_odd : b ^ q % 2 = 1 := odd_pow_odd_mod2 hob
    have hadd := h16_0
    rw [Nat.add_mod] at hadd
    omega
  by_cases hp3 : p = 3
  · subst hp3
    have hqne5 : q ≠ 5 := by
      rcases h35 with h | h
      · omega
      · exact h
    have hqne7 : q ≠ 7 := by
      rcases h37 with h | h
      · omega
      · exact h
    have hq11 : 11 ≤ q := by
      have h4 : q ≠ 4 := fun h => by subst h; norm_num at hqp
      have h6 : q ≠ 6 := fun h => by subst h; norm_num at hqp
      have h8 : q ≠ 8 := fun h => by subst h; norm_num at hqp
      have h9 : q ≠ 9 := fun h => by subst h; norm_num at hqp
      have h10 : q ≠ 10 := fun h => by subst h; norm_num at hqp
      omega
    have hk18 : 18 ≤ k := by
      by_contra hlt
      have ha_pow : 27 ≤ a ^ 3 := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ a ^ 3 := Nat.pow_le_pow_left ha3 3
      have hb_pow : 177147 ≤ b ^ q := by
        calc 177147 = 3 ^ 11 := by decide
          _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) hq11
          _ ≤ b ^ q := Nat.pow_le_pow_left hb3 q
      have hk_pow : 2 ^ k ≤ 131072 := by
        calc 2 ^ k ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          _ = 131072 := by decide
      omega
    have h262 : 262144 ∣ a ^ 3 + b ^ q := by
      rw [heq, show (262144 : ℕ) = 2 ^ 18 by decide]
      exact pow_dvd_pow 2 hk18
    exact h1 a b q k ha3 hb3 hoa hob hg hab hqp hq11 hk18 hmod3 h16_0 h16_sum h262 heq
  · have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpp
      omega
    have hq7 : 7 ≤ q := by
      have h6 : q ≠ 6 := fun h => by subst h; norm_num at hqp
      omega
    have hk12 : 12 ≤ k := by
      by_contra hlt
      have ha_pow : 243 ≤ a ^ p := by
        calc 243 = 3 ^ 5 := by decide
          _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide : 0 < 3) hp5
          _ ≤ a ^ p := Nat.pow_le_pow_left ha3 p
      have hb_pow : 2187 ≤ b ^ q := by
        calc 2187 = 3 ^ 7 := by decide
          _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) hq7
          _ ≤ b ^ q := Nat.pow_le_pow_left hb3 q
      have hk_pow : 2 ^ k ≤ 2048 := by
        calc 2 ^ k ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          _ = 2048 := by decide
      omega
    have h4096 : 4096 ∣ a ^ p + b ^ q := by
      rw [heq, show (4096 : ℕ) = 2 ^ 12 by decide]
      exact pow_dvd_pow 2 hk12
    exact h2 a b p q k ha3 hb3 hoa hob hg hab hpp hqp hp5 hpq hq7 hk12 hmod3
      h16_0 h16_sum h4096 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1
