import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H1.R1 of step BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H1
-- Credit: @njridings
-- Proves unconditionally for primitive a^5 + b^p = c^3 (p > 109 prime, b odd, b.Coprime 15,
-- not 3 | c, 29 | a*c, 11 | c or 19 | a, and Jaswal's six mod-25 classes when 5 | a and p % 4 = 3):
--   1. 113 <= p (and 127 <= p whenever p % 4 = 3), full pairwise coprimality (a.Coprime c, b.Coprime c),
--      not 3 | b, not 5 | b, and disjoint 29-splitting ((29 | a and not 29 | c) or (29 | c and not 29 | a)).
--   2. Exact 2-adic / mod-8 parity dichotomy:
--      (2 | a, c odd, 32 | a^5, b % 8 = c % 8) or (a odd, 2 | c, 8 | c^3, a % 8 + b % 8 = 8, 8 | a + b).
--   3. Exact mod-3 / mod-9 classification:
--      (3 | a, 243 | a^5, (c % 3 = 1 and b % 9 = 1) or (c % 3 = 2 and b % 9 = 8)) or
--      (a % 3 = 1, b % 3 = 1, c % 3 = 2) or (a % 3 = 2, b % 3 = 2, c % 3 = 1).
-- Splits cleanly into three distinct 5-adic / CM regimes:
--   H1: 5 | a and p % 4 = 3 (127 <= p, 3125 | a^5, b^p % 3125 = c^3 % 3125, b % 5 in {1, 4}).
--   H2: 5 | a and p % 4 = 1 (113 <= p, 3125 | a^5, b^p % 3125 = c^3 % 3125).
--   H3: not 5 | a (113 <= p, a^5 % 25 in {1, 7, 18, 24}).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1

private theorem odd_sq_mod_eight {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow_odd_mod_eight {x n : ℕ} (hx : x % 2 = 1) (hn : Odd n) :
    x ^ n % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hn
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  calc x ^ (2 * m + 1) % 8 = ((x ^ 2) ^ m * x) % 8 := by rw [pow_succ, pow_mul]
    _ = (((x ^ 2) ^ m % 8) * (x % 8)) % 8 := Nat.mul_mod _ _ 8
    _ = (((x ^ 2 % 8) ^ m % 8) * (x % 8)) % 8 := by rw [Nat.pow_mod]
    _ = ((1 ^ m % 8) * (x % 8)) % 8 := by rw [hsq]
    _ = (1 * (x % 8)) % 8 := by rw [one_pow, show 1 % 8 = 1 by decide]
    _ = x % 8 := by rw [one_mul, Nat.mod_mod]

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

private theorem mod25_pow5 : ∀ n : Fin 25, n.val % 5 ≠ 0 →
    n.val ^ 5 % 25 = 1 ∨ n.val ^ 5 % 25 = 7 ∨ n.val ^ 5 % 25 = 18 ∨ n.val ^ 5 % 25 = 24 := by
  decide

private theorem prime_ge_113 {p : ℕ} (hp : p.Prime) (hp109 : 109 < p) : 113 ≤ p := by
  have h110 : p ≠ 110 := fun h => by subst h; norm_num at hp
  have h111 : p ≠ 111 := fun h => by subst h; norm_num at hp
  have h112 : p ≠ 112 := fun h => by subst h; norm_num at hp
  omega

private theorem prime_ge_127_of_mod4_three {p : ℕ} (hp : p.Prime) (hp109 : 109 < p)
    (hp4 : p % 4 = 3) : 127 ≤ p := by
  have h111 : p ≠ 111 := fun h => by subst h; norm_num at hp
  have h115 : p ≠ 115 := fun h => by subst h; norm_num at hp
  have h119 : p ≠ 119 := fun h => by subst h; norm_num at hp
  have h123 : p ≠ 123 := fun h => by subst h; norm_num at hp
  omega

private theorem pairwise_coprime_5p3 {a b c p : ℕ} (hp : p ≠ 0) (hab : a.Coprime b)
    (heq : a ^ 5 + b ^ p = c ^ 3) : a.Coprime c ∧ b.Coprime c := by
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro q hq hqa hqc
    have hqa5 : q ∣ a ^ 5 := dvd_pow hqa (by decide : (5 : ℕ) ≠ 0)
    have hqc3 : q ∣ c ^ 3 := dvd_pow hqc (by decide : (3 : ℕ) ≠ 0)
    rw [← heq] at hqc3
    have hqb : q ∣ b := hq.dvd_of_dvd_pow ((Nat.dvd_add_right hqa5).mp hqc3)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · intro q hq hqb hqc
    have hqbp : q ∣ b ^ p := dvd_pow hqb hp
    have hqc3 : q ∣ c ^ 3 := dvd_pow hqc (by decide : (3 : ℕ) ≠ 0)
    rw [← heq] at hqc3
    have hqa : q ∣ a := hq.dvd_of_dvd_pow ((Nat.dvd_add_left hqbp).mp hqc3)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem parity_and_mod8 {a b c p : ℕ} (hb2 : b % 2 = 1) (hp_odd : Odd p)
    (heq : a ^ 5 + b ^ p = c ^ 3) :
    (2 ∣ a ∧ c % 2 = 1 ∧ 32 ∣ a ^ 5 ∧ b % 8 = c % 8) ∨
    (a % 2 = 1 ∧ 2 ∣ c ∧ 8 ∣ c ^ 3 ∧ a % 8 + b % 8 = 8 ∧ 8 ∣ a + b) := by
  have hbp8 : b ^ p % 8 = b % 8 := odd_pow_odd_mod_eight hb2 hp_odd
  by_cases ha2 : a % 2 = 0
  · left
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
    have h32a : 32 ∣ a ^ 5 := by
      rw [show (32 : ℕ) = 2 ^ 5 by decide]
      exact pow_dvd_pow_of_dvd h2a 5
    have h8a : 8 ∣ a ^ 5 := dvd_trans (by decide : 8 ∣ 32) h32a
    have ha8 : a ^ 5 % 8 = 0 := Nat.mod_eq_zero_of_dvd h8a
    have heq8 : (a ^ 5 + b ^ p) % 8 = c ^ 3 % 8 := congrArg (· % 8) heq
    rw [Nat.add_mod, ha8, zero_add, Nat.mod_mod, hbp8] at heq8
    have hc2 : c % 2 = 1 := by
      by_contra hce
      have hc0 : c % 2 = 0 := by omega
      have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero hc0
      have h8c : 8 ∣ c ^ 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide]
        exact pow_dvd_pow_of_dvd h2c 3
      have : c ^ 3 % 8 = 0 := Nat.mod_eq_zero_of_dvd h8c
      omega
    have hc3_8 : c ^ 3 % 8 = c % 8 := odd_pow_odd_mod_eight hc2 (by decide)
    rw [hc3_8] at heq8
    exact ⟨h2a, hc2, h32a, heq8⟩
  · right
    have ha1 : a % 2 = 1 := by omega
    have ha5_8 : a ^ 5 % 8 = a % 8 := odd_pow_odd_mod_eight ha1 (by decide)
    have heq8 : (a ^ 5 + b ^ p) % 8 = c ^ 3 % 8 := congrArg (· % 8) heq
    have h2c : 2 ∣ c := by
      by_contra hnc
      have hc1 : c % 2 = 1 := by
        have : c % 2 ≠ 0 := fun h => hnc (Nat.dvd_of_mod_eq_zero h)
        omega
      have hc3_8 : c ^ 3 % 8 = c % 8 := odd_pow_odd_mod_eight hc1 (by decide)
      rw [Nat.add_mod, ha5_8, hbp8, hc3_8] at heq8
      omega
    have h8c : 8 ∣ c ^ 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact pow_dvd_pow_of_dvd h2c 3
    have hc0 : c ^ 3 % 8 = 0 := Nat.mod_eq_zero_of_dvd h8c
    rw [Nat.add_mod, ha5_8, hbp8, hc0] at heq8
    have h8ab : 8 ∣ a + b := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod]
      exact heq8
    exact ⟨ha1, h2c, h8c, by omega, h8ab⟩

private theorem b_pow_mod_nine_eq_inv {b p r : ℕ} (hp : p.Prime) (hp109 : 109 < p)
    (hnot3b : ¬ 3 ∣ b) (hr : r = 1 ∨ r = 8) (hbp : b ^ p % 9 = r) : b % 9 = r := by
  have hp2 : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hp3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 ≠ 0 := fun h => hp2 (Nat.dvd_of_mod_eq_zero h)
    have h3 : p % 3 ≠ 0 := fun h => hp3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hb6 : b ^ 6 % 9 = 1 := by
    have h9 : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5 ∨ b % 9 = 7 ∨ b % 9 = 8 := by
      have : b % 3 ≠ 0 := fun h => hnot3b (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases h9 with h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
  rcases hp6 with h1 | h5
  · obtain ⟨m, hm⟩ : ∃ m, p = 6 * m + 1 := ⟨p / 6, by omega⟩
    have hpow : b ^ p % 9 = b % 9 := by
      calc b ^ p % 9 = ((b ^ 6) ^ m * b) % 9 := by rw [hm, pow_succ, pow_mul]
        _ = (((b ^ 6) ^ m % 9) * (b % 9)) % 9 := Nat.mul_mod _ _ 9
        _ = (((b ^ 6 % 9) ^ m % 9) * (b % 9)) % 9 := by rw [Nat.pow_mod]
        _ = ((1 ^ m % 9) * (b % 9)) % 9 := by rw [hb6]
        _ = (1 * (b % 9)) % 9 := by rw [one_pow, show 1 % 9 = 1 by decide]
        _ = b % 9 := by rw [one_mul, Nat.mod_mod]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, p + 1 = 6 * m := ⟨p / 6 + 1, by omega⟩
    have h1_lhs : b ^ (p + 1) % 9 = 1 := by
      calc b ^ (p + 1) % 9 = (b ^ 6) ^ m % 9 := by rw [hm, pow_mul]
        _ = (b ^ 6 % 9) ^ m % 9 := Nat.pow_mod _ _ 9
        _ = 1 ^ m % 9 := by rw [hb6]
        _ = 1 := by rw [one_pow]; decide
    have h1_rhs : b ^ (p + 1) % 9 = (r * (b % 9)) % 9 := by
      calc b ^ (p + 1) % 9 = (b ^ p * b) % 9 := by rw [pow_succ]
        _ = ((b ^ p % 9) * (b % 9)) % 9 := Nat.mul_mod _ _ 9
        _ = (r * (b % 9)) % 9 := by rw [hbp]
    rcases hr with rfl | rfl <;> omega

private theorem mod_three_nine_class {a b c p : ℕ} (hp : p.Prime) (hp109 : 109 < p)
    (hnot3b : ¬ 3 ∣ b) (hnot3c : ¬ 3 ∣ c) (heq : a ^ 5 + b ^ p = c ^ 3) :
    (3 ∣ a ∧ 243 ∣ a ^ 5 ∧ ((c % 3 = 1 ∧ b % 9 = 1) ∨ (c % 3 = 2 ∧ b % 9 = 8))) ∨
    (a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨
    (a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 1) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcne0 : c % 3 ≠ 0 := fun h => hnot3c (Nat.dvd_of_mod_eq_zero h)
  have hbne0 : b % 3 ≠ 0 := fun h => hnot3b (Nat.dvd_of_mod_eq_zero h)
  by_cases h3a : 3 ∣ a
  · left
    have h243a : 243 ∣ a ^ 5 := by
      rw [show (243 : ℕ) = 3 ^ 5 by decide]
      exact pow_dvd_pow_of_dvd h3a 5
    have h9a : 9 ∣ a ^ 5 := dvd_trans (by decide : 9 ∣ 243) h243a
    have ha9 : a ^ 5 % 9 = 0 := Nat.mod_eq_zero_of_dvd h9a
    have heq9 : b ^ p % 9 = c ^ 3 % 9 := by
      have h := congrArg (· % 9) heq
      rwa [Nat.add_mod, ha9, zero_add, Nat.mod_mod] at h
    refine ⟨h3a, h243a, ?_⟩
    by_cases hc1 : c % 3 = 1
    · left
      have hc3_9 : c ^ 3 % 9 = 1 := by
        have h9 : c % 9 = 1 ∨ c % 9 = 4 ∨ c % 9 = 7 := by omega
        rcases h9 with h | h | h <;> rw [Nat.pow_mod, h]
      exact ⟨hc1, b_pow_mod_nine_eq_inv hp hp109 hnot3b (Or.inl rfl) (heq9.trans hc3_9)⟩
    · right
      have hc2 : c % 3 = 2 := by omega
      have hc3_9 : c ^ 3 % 9 = 8 := by
        have h9 : c % 9 = 2 ∨ c % 9 = 5 ∨ c % 9 = 8 := by omega
        rcases h9 with h | h | h <;> rw [Nat.pow_mod, h]
      exact ⟨hc2, b_pow_mod_nine_eq_inv hp hp109 hnot3b (Or.inr rfl) (heq9.trans hc3_9)⟩
  · right
    have hane0 : a % 3 ≠ 0 := fun h => h3a (Nat.dvd_of_mod_eq_zero h)
    have heq3 : (a + b) % 3 = c % 3 := by
      have h := congrArg (· % 3) heq
      rwa [Nat.add_mod, pow_odd_mod_three a (by decide), pow_odd_mod_three b hp_odd,
        pow_odd_mod_three c (by decide), ← Nat.add_mod] at h
    by_cases ha1 : a % 3 = 1
    · left
      exact ⟨ha1, by omega, by omega⟩
    · right
      exact ⟨by omega, by omega, by omega⟩

private theorem b_mod5_of_ramified_classes {a b c p : ℕ} (hnot5b : ¬ 5 ∣ b)
    (h5a : 5 ∣ a) (hp4 : p % 4 = 3) (hc25 : c % 25 ∈ [1, 4, 11, 14, 21, 24])
    (heq : a ^ 5 + b ^ p = c ^ 3) : b % 5 = 1 ∨ b % 5 = 4 := by
  have hc5 : c % 5 = 1 ∨ c % 5 = 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc25
    rcases hc25 with h | h | h | h | h | h <;> omega
  have hc3_5 : c ^ 3 % 5 = 1 ∨ c ^ 3 % 5 = 4 := by
    rcases hc5 with h | h
    · left; rw [Nat.pow_mod, h]
    · right; rw [Nat.pow_mod, h]
  have h5a5 : 5 ∣ a ^ 5 := dvd_pow h5a (by decide : (5 : ℕ) ≠ 0)
  have ha5_0 : a ^ 5 % 5 = 0 := Nat.mod_eq_zero_of_dvd h5a5
  have hbp5 : b ^ p % 5 = c ^ 3 % 5 := by
    have h := congrArg (· % 5) heq
    rwa [Nat.add_mod, ha5_0, zero_add, Nat.mod_mod] at h
  have hbne0 : b % 5 ≠ 0 := fun h => hnot5b (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hbne2 : b % 5 ≠ 2 := by
    intro hb2
    have hbp : b ^ p % 5 = 3 := by
      have hb4 : b ^ 4 % 5 = 1 := by rw [Nat.pow_mod, hb2]
      have hb3 : b ^ 3 % 5 = 3 := by rw [Nat.pow_mod, hb2]
      calc b ^ p % 5 = ((b ^ 4) ^ m * b ^ 3) % 5 := by rw [hm, pow_add, pow_mul]
        _ = (((b ^ 4) ^ m % 5) * (b ^ 3 % 5)) % 5 := Nat.mul_mod _ _ 5
        _ = (((b ^ 4 % 5) ^ m % 5) * (b ^ 3 % 5)) % 5 := by rw [Nat.pow_mod]
        _ = ((1 ^ m % 5) * 3) % 5 := by rw [hb4, hb3]
        _ = 3 := by rw [one_pow]; decide
    rcases hc3_5 with h | h <;> omega
  have hbne3 : b % 5 ≠ 3 := by
    intro hb3_mod
    have hbp : b ^ p % 5 = 2 := by
      have hb4 : b ^ 4 % 5 = 1 := by rw [Nat.pow_mod, hb3_mod]
      have hb3 : b ^ 3 % 5 = 2 := by rw [Nat.pow_mod, hb3_mod]
      calc b ^ p % 5 = ((b ^ 4) ^ m * b ^ 3) % 5 := by rw [hm, pow_add, pow_mul]
        _ = (((b ^ 4) ^ m % 5) * (b ^ 3 % 5)) % 5 := Nat.mul_mod _ _ 5
        _ = (((b ^ 4 % 5) ^ m % 5) * (b ^ 3 % 5)) % 5 := by rw [Nat.pow_mod]
        _ = ((1 ^ m % 5) * 2) % 5 := by rw [hb4, hb3]
        _ = 2 := by rw [one_pow]; decide
    rcases hc3_5 with h | h <;> omega
  omega

def H1 : Prop :=
  ∀ a b c p : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 127 ≤ p → p % 4 = 3 → b % 2 = 1 → b.Coprime 15 →
    ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c → ¬ 5 ∣ c → 5 ∣ a → 3125 ∣ a ^ 5 →
    b ^ p % 3125 = c ^ 3 % 3125 → c % 25 ∈ [1, 4, 11, 14, 21, 24] →
    (b % 5 = 1 ∨ b % 5 = 4) →
    ((29 ∣ a ∧ ¬ 29 ∣ c) ∨ (29 ∣ c ∧ ¬ 29 ∣ a)) → (11 ∣ c ∨ 19 ∣ a) →
    ((2 ∣ a ∧ c % 2 = 1 ∧ 32 ∣ a ^ 5 ∧ b % 8 = c % 8) ∨
      (a % 2 = 1 ∧ 2 ∣ c ∧ 8 ∣ c ^ 3 ∧ a % 8 + b % 8 = 8 ∧ 8 ∣ a + b)) →
    ((3 ∣ a ∧ 243 ∣ a ^ 5 ∧ ((c % 3 = 1 ∧ b % 9 = 1) ∨ (c % 3 = 2 ∧ b % 9 = 8))) ∨
      (a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 1)) →
    a ^ 5 + b ^ p ≠ c ^ 3

def H2 : Prop :=
  ∀ a b c p : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p → p % 4 = 1 → b % 2 = 1 → b.Coprime 15 →
    ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c → ¬ 5 ∣ c → 5 ∣ a → 3125 ∣ a ^ 5 →
    b ^ p % 3125 = c ^ 3 % 3125 →
    ((29 ∣ a ∧ ¬ 29 ∣ c) ∨ (29 ∣ c ∧ ¬ 29 ∣ a)) → (11 ∣ c ∨ 19 ∣ a) →
    ((2 ∣ a ∧ c % 2 = 1 ∧ 32 ∣ a ^ 5 ∧ b % 8 = c % 8) ∨
      (a % 2 = 1 ∧ 2 ∣ c ∧ 8 ∣ c ^ 3 ∧ a % 8 + b % 8 = 8 ∧ 8 ∣ a + b)) →
    ((3 ∣ a ∧ 243 ∣ a ^ 5 ∧ ((c % 3 = 1 ∧ b % 9 = 1) ∨ (c % 3 = 2 ∧ b % 9 = 8))) ∨
      (a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 1)) →
    a ^ 5 + b ^ p ≠ c ^ 3

def H3 : Prop :=
  ∀ a b c p : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 113 ≤ p → b % 2 = 1 → b.Coprime 15 →
    ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c → ¬ 5 ∣ a →
    (a ^ 5 % 25 = 1 ∨ a ^ 5 % 25 = 7 ∨ a ^ 5 % 25 = 18 ∨ a ^ 5 % 25 = 24) →
    ((29 ∣ a ∧ ¬ 29 ∣ c) ∨ (29 ∣ c ∧ ¬ 29 ∣ a)) → (11 ∣ c ∨ 19 ∣ a) →
    ((2 ∣ a ∧ c % 2 = 1 ∧ 32 ∣ a ^ 5 ∧ b % 8 = c % 8) ∨
      (a % 2 = 1 ∧ 2 ∣ c ∧ 8 ∣ c ^ 3 ∧ a % 8 + b % 8 = 8 ∧ 8 ∣ a + b)) →
    ((3 ∣ a ∧ 243 ∣ a ^ 5 ∧ ((c % 3 = 1 ∧ b % 9 = 1) ∨ (c % 3 = 2 ∧ b % 9 = 8))) ∨
      (a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 1)) →
    a ^ 5 + b ^ p ≠ c ^ 3

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 a b c p ha hb hc hab hp hp109 hb2 hb15 hc3 h29 h1119 hc25 heq
  have hp113 : 113 ≤ p := prime_ge_113 hp hp109
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have ⟨hac, hbc⟩ := pairwise_coprime_5p3 (by omega) hab heq
  have hnot3b : ¬ 3 ∣ b := fun h => by
    have hg : 3 ∣ b.gcd 15 := Nat.dvd_gcd h (by decide)
    rw [hb15.gcd_eq_one] at hg
    exact (by decide : ¬ 3 ∣ 1) hg
  have hnot5b : ¬ 5 ∣ b := fun h => by
    have hg : 5 ∣ b.gcd 15 := Nat.dvd_gcd h (by decide)
    rw [hb15.gcd_eq_one] at hg
    exact (by decide : ¬ 5 ∣ 1) hg
  have h29_split : (29 ∣ a ∧ ¬ 29 ∣ c) ∨ (29 ∣ c ∧ ¬ 29 ∣ a) := by
    rcases (by decide : Nat.Prime 29).dvd_mul.mp h29 with h29a | h29c
    · left
      refine ⟨h29a, fun h29c => ?_⟩
      have hg : 29 ∣ a.gcd c := Nat.dvd_gcd h29a h29c
      rw [hac.gcd_eq_one] at hg
      exact (by decide : ¬ 29 ∣ 1) hg
    · right
      refine ⟨h29c, fun h29a => ?_⟩
      have hg : 29 ∣ a.gcd c := Nat.dvd_gcd h29a h29c
      rw [hac.gcd_eq_one] at hg
      exact (by decide : ¬ 29 ∣ 1) hg
  have hpar := parity_and_mod8 hb2 hp_odd heq
  have hmod39 := mod_three_nine_class hp hp109 hnot3b hc3 heq
  by_cases h5a : 5 ∣ a
  · have hnot5c : ¬ 5 ∣ c := fun h5c => by
      have hg : 5 ∣ a.gcd c := Nat.dvd_gcd h5a h5c
      rw [hac.gcd_eq_one] at hg
      exact (by decide : ¬ 5 ∣ 1) hg
    have h3125 : 3125 ∣ a ^ 5 := by
      rw [show (3125 : ℕ) = 5 ^ 5 by decide]
      exact pow_dvd_pow_of_dvd h5a 5
    have hmod3125 : b ^ p % 3125 = c ^ 3 % 3125 := by
      have h := congrArg (· % 3125) heq
      have ha0 : a ^ 5 % 3125 = 0 := Nat.mod_eq_zero_of_dvd h3125
      rwa [Nat.add_mod, ha0, zero_add, Nat.mod_mod] at h
    by_cases hp4 : p % 4 = 3
    · have hp127 : 127 ≤ p := prime_ge_127_of_mod4_three hp hp109 hp4
      have hc25_mem : c % 25 ∈ [1, 4, 11, 14, 21, 24] := hc25 ⟨h5a, hp4⟩
      have hb5 := b_mod5_of_ramified_classes hnot5b h5a hp4 hc25_mem heq
      exact h1 a b c p ha hb hc hab hac hbc hp hp127 hp4 hb2 hb15 hnot3b hnot5b hc3 hnot5c
        h5a h3125 hmod3125 hc25_mem hb5 h29_split h1119 hpar hmod39 heq
    · have hp4_1 : p % 4 = 1 := by
        obtain ⟨m, hm⟩ := hp_odd
        omega
      exact h2 a b c p ha hb hc hab hac hbc hp hp113 hp4_1 hb2 hb15 hnot3b hnot5b hc3 hnot5c
        h5a h3125 hmod3125 h29_split h1119 hpar hmod39 heq
  · have ha25 : a ^ 5 % 25 = 1 ∨ a ^ 5 % 25 = 7 ∨ a ^ 5 % 25 = 18 ∨ a ^ 5 % 25 = 24 := by
      have hne5 : a % 25 % 5 ≠ 0 := by
        intro h0
        exact h5a (Nat.dvd_of_mod_eq_zero (by omega))
      have h := mod25_pow5 ⟨a % 25, Nat.mod_lt a (by decide)⟩ hne5
      simpa only [← Nat.pow_mod a 5 25] using h
    exact h3 a b c p ha hb hc hab hac hbc hp hp113 hb2 hb15 hnot3b hnot5b hc3 h5a ha25
      h29_split h1119 hpar hmod39 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1
