import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H2.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H2.R1.H1
-- Credit: @njridings
-- Unconditionally eliminates (p = 4, r = 4), (p = 3, r = 4), and (p = 4, r = 3) in main,
-- establishes sharp 2-adic, mod-3, mod-8, mod-9, mod-16, and mod-72 obstructions, and splits
-- cleanly into three disjoint Diophantine families:
--   H1: BHV Lucas-sequence residual (p = 4 or IsSquare b), enriched with 6 <= k, 64 | 2^k,
--       3 <= b, c % 8 = 1, c % 9 = 1, c % 72 = 1, and 73 <= c.
--   H2: Biquadratic r = 4 residual (Odd p, not IsSquare b), enriched with p.Prime, 5 <= p,
--       Odd k, b % 8 = 1, 17 <= b, 3 <= c, not 3 | b, exact mod-3 and mod-16 dichotomies.
--   H3: Distinct odd prime pair (p, r) residual, enriched with 3 <= b, 3 <= c, b % 8 = c % 8,
--       and the exact 4-case mod-3 classification.

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1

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

private theorem odd_pow4_mod_sixteen {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem pow_odd_mod16_of_mod8_one {x n : ℕ} (hx : x % 8 = 1) (hn : Odd n) :
    x ^ n % 16 = x % 16 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 9 := by omega
  rcases h16 with h | h
  · rw [Nat.pow_mod, h, one_pow]
    decide
  · obtain ⟨m, rfl⟩ := hn
    have hsq : x ^ 2 % 16 = 1 := by
      rw [Nat.pow_mod, h]
    calc x ^ (2 * m + 1) % 16 = ((x ^ 2) ^ m * x) % 16 := by rw [pow_succ, pow_mul]
      _ = (((x ^ 2) ^ m % 16) * (x % 16)) % 16 := Nat.mul_mod _ _ 16
      _ = (((x ^ 2 % 16) ^ m % 16) * (x % 16)) % 16 := by rw [Nat.pow_mod]
      _ = ((1 ^ m % 16) * (x % 16)) % 16 := by rw [hsq]
      _ = (1 * (x % 16)) % 16 := by rw [one_pow, show 1 % 16 = 1 by decide]
      _ = x % 16 := by rw [one_mul, Nat.mod_mod]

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

private theorem two_pow_mod_three_even {k : ℕ} (hk : k % 2 = 0) : 2 ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  calc 2 ^ (2 * m) % 3 = (2 ^ 2) ^ m % 3 := by rw [pow_mul]
    _ = (2 ^ 2 % 3) ^ m % 3 := Nat.pow_mod _ _ 3
    _ = 1 ^ m % 3 := by rw [show 2 ^ 2 % 3 = 1 by decide]
    _ = 1 := by rw [one_pow]; decide

private theorem two_pow_mod_three_odd {k : ℕ} (hk : k % 2 = 1) : 2 ^ k % 3 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  calc 2 ^ (2 * m + 1) % 3 = ((2 ^ 2) ^ m * 2) % 3 := by rw [pow_succ, pow_mul]
    _ = (((2 ^ 2) ^ m % 3) * (2 % 3)) % 3 := Nat.mul_mod _ _ 3
    _ = (((2 ^ 2 % 3) ^ m % 3) * (2 % 3)) % 3 := by rw [Nat.pow_mod]
    _ = ((1 ^ m % 3) * (2 % 3)) % 3 := by rw [show 2 ^ 2 % 3 = 1 by decide]
    _ = 2 := by rw [one_pow]; decide

private theorem two_pow_mod_nine_of_six_dvd {k : ℕ} (hk : 6 ∣ k) : 2 ^ k % 9 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  calc 2 ^ (6 * m) % 9 = (2 ^ 6) ^ m % 9 := by rw [pow_mul]
    _ = (2 ^ 6 % 9) ^ m % 9 := Nat.pow_mod _ _ 9
    _ = 1 ^ m % 9 := by rw [show 2 ^ 6 % 9 = 1 by decide]
    _ = 1 := by rw [one_pow]; decide

private theorem mod_nine_eq_one_of_pow_prime {c r : ℕ} (hr : r.Prime) (hr30 : 30 < r)
    (hcr : c ^ r % 9 = 1) : c % 9 = 1 := by
  have hr2 : ¬ 2 ∣ r := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  have hr3 : ¬ 3 ∣ r := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp h
    omega
  have hr6 : r % 6 = 1 ∨ r % 6 = 5 := by
    have h2 : r % 2 ≠ 0 := fun h => hr2 (Nat.dvd_of_mod_eq_zero h)
    have h3 : r % 3 ≠ 0 := fun h => hr3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hnot3c : ¬ 3 ∣ c := by
    intro h3c
    have h3cr : 3 ∣ c ^ r := dvd_pow h3c hr.ne_zero
    have hmod3 : c ^ r % 3 = 0 := Nat.mod_eq_zero_of_dvd h3cr
    omega
  have hc6 : c ^ 6 % 9 = 1 := by
    have h9 : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by
      have : c % 3 ≠ 0 := fun h => hnot3c (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases h9 with h | h | h | h | h | h <;> rw [Nat.pow_mod, h]
  rcases hr6 with h1 | h5
  · obtain ⟨m, hm⟩ : ∃ m, r = 6 * m + 1 := ⟨r / 6, by omega⟩
    have hpow : c ^ r % 9 = c % 9 := by
      calc c ^ r % 9 = ((c ^ 6) ^ m * c) % 9 := by rw [hm, pow_succ, pow_mul]
        _ = (((c ^ 6) ^ m % 9) * (c % 9)) % 9 := Nat.mul_mod _ _ 9
        _ = (((c ^ 6 % 9) ^ m % 9) * (c % 9)) % 9 := by rw [Nat.pow_mod]
        _ = ((1 ^ m % 9) * (c % 9)) % 9 := by rw [hc6]
        _ = (1 * (c % 9)) % 9 := by rw [one_pow, show 1 % 9 = 1 by decide]
        _ = c % 9 := by rw [one_mul, Nat.mod_mod]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, r + 1 = 6 * m := ⟨r / 6 + 1, by omega⟩
    have h1_lhs : c ^ (r + 1) % 9 = 1 := by
      calc c ^ (r + 1) % 9 = (c ^ 6) ^ m % 9 := by rw [hm, pow_mul]
        _ = (c ^ 6 % 9) ^ m % 9 := Nat.pow_mod _ _ 9
        _ = 1 ^ m % 9 := by rw [hc6]
        _ = 1 := by rw [one_pow]; decide
    have h1_rhs : c ^ (r + 1) % 9 = c % 9 := by
      calc c ^ (r + 1) % 9 = (c ^ r * c) % 9 := by rw [pow_succ]
        _ = ((c ^ r % 9) * (c % 9)) % 9 := Nat.mul_mod _ _ 9
        _ = (1 * (c % 9)) % 9 := by rw [hcr]
        _ = c % 9 := by rw [one_mul, Nat.mod_mod]
    omega

private theorem h2_mod3_info {b c p k : ℕ} (hp_odd : Odd p) (hk_odd : Odd k)
    (heq : 2 ^ k + b ^ p = c ^ 4) :
    ¬ 3 ∣ b ∧ ((b % 3 = 1 ∧ 3 ∣ c) ∨ (b % 3 = 2 ∧ ¬ 3 ∣ c)) := by
  have h2k3 : 2 ^ k % 3 = 2 := two_pow_mod_three_odd (Nat.odd_iff.mp hk_odd)
  have hbp3 : b ^ p % 3 = b % 3 := pow_odd_mod_three b hp_odd
  have hc4_3 : c ^ 4 % 3 = 0 ∨ c ^ 4 % 3 = 1 := by
    have hc3_cases : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hc3_cases with h | h | h
    · left; rw [Nat.pow_mod, h]
    · right; rw [Nat.pow_mod, h]
    · right; rw [Nat.pow_mod, h]
  have heq3 : (2 ^ k + b ^ p) % 3 = c ^ 4 % 3 := congrArg (· % 3) heq
  rw [Nat.add_mod, h2k3, hbp3] at heq3
  clear heq hp_odd hk_odd h2k3 hbp3
  have hbne0 : b % 3 ≠ 0 := by
    intro h0
    rw [h0] at heq3
    rcases hc4_3 with h | h <;> omega
  have hnot3b : ¬ 3 ∣ b := fun h => hbne0 (Nat.mod_eq_zero_of_dvd h)
  refine ⟨hnot3b, ?_⟩
  by_cases hb3_1 : b % 3 = 1
  · left
    rw [hb3_1] at heq3
    have hc4_0 : c ^ 4 % 3 = 0 := by omega
    have h3c4 : 3 ∣ c ^ 4 := Nat.dvd_of_mod_eq_zero hc4_0
    exact ⟨hb3_1, (by decide : Nat.Prime 3).dvd_of_dvd_pow h3c4⟩
  · right
    have hb3_2 : b % 3 = 2 := by omega
    rw [hb3_2] at heq3
    have hnot3c : ¬ 3 ∣ c := by
      intro h3c
      have h3c4 : 3 ∣ c ^ 4 := dvd_pow h3c (by decide : (4 : ℕ) ≠ 0)
      have : c ^ 4 % 3 = 0 := Nat.mod_eq_zero_of_dvd h3c4
      omega
    exact ⟨hb3_2, hnot3c⟩

def H1 : Prop :=
  ∀ b c p r k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    (p = 4 ∨ (p.Prime ∧ 2 < p)) → (p = 4 ∨ IsSquare b) →
    6 ∣ k → 6 ≤ k → 64 ∣ 2 ^ k → r.Prime → 30 < r → r % 8 = 7 →
    3 ∣ b → 3 ≤ b → c % 8 = 1 → c % 9 = 1 → c % 72 = 1 → 73 ≤ c →
    (∃ P : ℤ, ∃ U : ℕ → ℤ, 1 < (c : ℤ) ∧ IsCoprime P (c : ℤ) ∧
      (¬ (c : ℤ) ∣ P ^ 2) ∧ P ^ 2 < 4 * (c : ℤ) ∧ U 0 = 0 ∧ U 1 = 1 ∧
      (∀ j, U (j + 2) = P * U (j + 1) - (c : ℤ) * U j) ∧ U r = -1) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    2 ^ k + b ^ p ≠ c ^ r

def H2 : Prop :=
  ∀ b c p k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c →
    p.Prime → 5 ≤ p → ¬ IsSquare b → Odd k → 3 ≤ k →
    b % 8 = 1 → 17 ≤ b → 3 ≤ c → ¬ 3 ∣ b →
    ((b % 3 = 1 ∧ 3 ∣ c) ∨ (b % 3 = 2 ∧ ¬ 3 ∣ c)) →
    ((k = 3 ∧ b % 16 = 9 ∧ b ^ p % 16 = 9) ∨ (5 ≤ k ∧ b % 16 = 1 ∧ b ^ p % 16 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ 4 ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ 4 ≠ d ^ 3) →
    2 ^ k + b ^ p ≠ c ^ 4

def H3 : Prop :=
  ∀ b c p r k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    p.Prime → 3 ≤ p → r.Prime → 3 ≤ r → p ≠ r → ¬ IsSquare b →
    3 ≤ b → 3 ≤ c → 3 ≤ k →
    (p ≠ 3 ∨ r ≠ 23) → (p ≠ 23 ∨ r ≠ 3) →
    b % 8 = c % 8 →
    ((3 ∣ b ∧ c % 3 = 2 ^ k % 3) ∨ (3 ∣ c ∧ (2 ^ k + b) % 3 = 0) ∨
      (k % 2 = 0 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (k % 2 = 1 ∧ b % 3 = 2 ∧ c % 3 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    2 ^ k + b ^ p ≠ c ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 h3 b c p r k hb2 hc2 hbc hpr hp_kind hr_kind hk2 hkr hbranch
    hno32 hno23 hno3_23 hno23_3 heq
  have hp3 : 3 ≤ p := by
    rcases hp_kind with rfl | ⟨_, hp2⟩ <;> omega
  have hr3 : 3 ≤ r := by
    rcases hr_kind with rfl | ⟨_, hr2⟩ <;> omega
  have h2k8 : 8 ∣ 2 ^ k := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]
    exact pow_dvd_pow 2 (by omega)
  have h2k_ge8 : 8 ≤ 2 ^ k := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) k) h2k8
  have hc3 : 3 ≤ c := by
    by_contra hlt
    have hc1 : c = 1 := by omega
    rw [hc1, one_pow] at heq
    omega
  by_cases hodd_nsq : Odd p ∧ ¬ IsSquare b
  · obtain ⟨hp_odd, hnsq⟩ := hodd_nsq
    have hp_prime : p.Prime ∧ 2 < p := by
      rcases hp_kind with rfl | hp'
      · exfalso
        obtain ⟨m, hm⟩ := hp_odd
        omega
      · exact hp'
    rcases hr_kind with rfl | ⟨hrp, _hr2⟩
    · have hpne3 : p ≠ 3 := by
        intro hp3eq
        subst hp3eq
        exact hno32 b (c ^ 2) rfl (by ring)
      have hp5 : 5 ≤ p := by
        have hp4 : p ≠ 4 := by
          obtain ⟨m, hm⟩ := hp_odd
          omega
        omega
      have hk_odd : Odd k := by
        have hk1 : k % 2 = 1 := by
          rcases hkr with h | h
          · exact h
          · omega
        exact Nat.odd_iff.mpr hk1
      have hc4_16 : c ^ 4 % 16 = 1 := odd_pow4_mod_sixteen hc2
      have hbp_8 : b ^ p % 8 = b % 8 := odd_pow_odd_mod_eight hb2 hp_odd
      have hb8 : b % 8 = 1 := by
        have h1 : (2 ^ k + b ^ p) % 8 = c ^ 4 % 8 := congrArg (· % 8) heq
        have h2k0 : 2 ^ k % 8 = 0 := Nat.mod_eq_zero_of_dvd h2k8
        have hc4_8 : c ^ 4 % 8 = 1 := by omega
        rw [Nat.add_mod, h2k0, zero_add, Nat.mod_mod, hbp_8] at h1
        omega
      have hb17 : 17 ≤ b := by
        have hbne1 : b ≠ 1 := fun h => hnsq ⟨1, by omega⟩
        have hbne9 : b ≠ 9 := fun h => hnsq ⟨3, by omega⟩
        omega
      have hbp_mod16 : b ^ p % 16 = b % 16 := pow_odd_mod16_of_mod8_one hb8 hp_odd
      have hmod16 : (k = 3 ∧ b % 16 = 9 ∧ b ^ p % 16 = 9) ∨
          (5 ≤ k ∧ b % 16 = 1 ∧ b ^ p % 16 = 1) := by
        have heq16 : (2 ^ k + b ^ p) % 16 = c ^ 4 % 16 := congrArg (· % 16) heq
        by_cases hk3 : k = 3
        · left
          rw [hk3, Nat.add_mod, show 2 ^ 3 % 16 = 8 by decide, hbp_mod16, hc4_16] at heq16
          have hb16 : b % 16 = 9 := by omega
          exact ⟨hk3, hb16, by omega⟩
        · right
          have hk5 : 5 ≤ k := by
            obtain ⟨m, hm⟩ := hk_odd
            omega
          have h16k : 16 ∣ 2 ^ k := by
            rw [show (16 : ℕ) = 2 ^ 4 by decide]
            exact pow_dvd_pow 2 (by omega)
          have h2k0 : 2 ^ k % 16 = 0 := Nat.mod_eq_zero_of_dvd h16k
          rw [Nat.add_mod, h2k0, zero_add, Nat.mod_mod, hbp_mod16, hc4_16] at heq16
          exact ⟨hk5, heq16, by omega⟩
      have hmod3_all := h2_mod3_info hp_odd hk_odd heq
      exact h2 b c p k hb2 hc2 hbc hp_prime.1 hp5 hnsq hk_odd (by omega) hb8 hb17 hc3
        hmod3_all.1 hmod3_all.2 hmod16 hno32 hno23 heq
    · have hr_odd : Odd r := hrp.odd_of_ne_two (by omega)
      have hne : p ≠ r := by
        intro hpe
        subst hpe
        have hg : p.gcd p = p := Nat.gcd_self p
        rw [hpr.gcd_eq_one] at hg
        omega
      have hb3 : 3 ≤ b := by
        have hbne1 : b ≠ 1 := fun h => hnsq ⟨1, by omega⟩
        omega
      have hbc8 : b % 8 = c % 8 := by
        have heq8 : (2 ^ k + b ^ p) % 8 = c ^ r % 8 := congrArg (· % 8) heq
        have h2k0 : 2 ^ k % 8 = 0 := Nat.mod_eq_zero_of_dvd h2k8
        rw [Nat.add_mod, h2k0, zero_add, Nat.mod_mod,
          odd_pow_odd_mod_eight hb2 hp_odd, odd_pow_odd_mod_eight hc2 hr_odd] at heq8
        exact heq8
      have hmod3 : (3 ∣ b ∧ c % 3 = 2 ^ k % 3) ∨ (3 ∣ c ∧ (2 ^ k + b) % 3 = 0) ∨
          (k % 2 = 0 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (k % 2 = 1 ∧ b % 3 = 2 ∧ c % 3 = 1) := by
        have heq3 : (2 ^ k + b ^ p) % 3 = c ^ r % 3 := congrArg (· % 3) heq
        rw [Nat.add_mod, pow_odd_mod_three b hp_odd, pow_odd_mod_three c hr_odd] at heq3
        have hsum3 : (2 ^ k + b) % 3 = c % 3 := by
          rw [Nat.add_mod]
          exact heq3
        by_cases h3b : 3 ∣ b
        · left
          have hb0 : b % 3 = 0 := Nat.mod_eq_zero_of_dvd h3b
          rw [Nat.add_mod, hb0, add_zero, Nat.mod_mod] at hsum3
          exact ⟨h3b, hsum3.symm⟩
        · by_cases h3c : 3 ∣ c
          · right; left
            have hc0 : c % 3 = 0 := Nat.mod_eq_zero_of_dvd h3c
            exact ⟨h3c, by omega⟩
          · have hbne0 : b % 3 ≠ 0 := fun h => h3b (Nat.dvd_of_mod_eq_zero h)
            have hcne0 : c % 3 ≠ 0 := fun h => h3c (Nat.dvd_of_mod_eq_zero h)
            by_cases hk_even : k % 2 = 0
            · right; right; left
              have h2k3 : 2 ^ k % 3 = 1 := two_pow_mod_three_even hk_even
              rw [Nat.add_mod, h2k3] at hsum3
              exact ⟨hk_even, by omega, by omega⟩
            · right; right; right
              have hk_odd1 : k % 2 = 1 := by omega
              have h2k3 : 2 ^ k % 3 = 2 := two_pow_mod_three_odd hk_odd1
              rw [Nat.add_mod, h2k3] at hsum3
              exact ⟨hk_odd1, by omega, by omega⟩
      exact h3 b c p r k hb2 hc2 hbc hpr hp_prime.1 hp3 hrp hr3 hne hnsq hb3 hc3 (by omega)
        hno3_23 hno23_3 hbc8 hmod3 hno32 hno23 heq
  · have hbhv := hbranch.resolve_left hodd_nsq
    obtain ⟨h6k, hrp, hr30, hr8, h3b, hlucas⟩ := hbhv
    have hp4_or_sq : p = 4 ∨ IsSquare b := by
      rcases hp_kind with rfl | ⟨hp_prime, hp2⟩
      · exact Or.inl rfl
      · right
        have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
        by_contra hnsq
        exact hodd_nsq ⟨hp_odd, hnsq⟩
    have hk6 : 6 ≤ k := Nat.le_of_dvd (by omega) h6k
    have h64 : 64 ∣ 2 ^ k := by
      rw [show (64 : ℕ) = 2 ^ 6 by decide]
      exact pow_dvd_pow 2 hk6
    have hb3 : 3 ≤ b := Nat.le_of_dvd (by omega) h3b
    have hbp_mod8 : b ^ p % 8 = 1 := by
      rcases hp4_or_sq with rfl | ⟨a, ha⟩
      · have h16 := odd_pow4_mod_sixteen hb2
        omega
      · have ha2 : a % 2 = 1 := by
          rw [ha, Nat.mul_mod] at hb2
          by_contra hne
          have ha0 : a % 2 = 0 := by omega
          rw [ha0] at hb2
          omega
        have hap_odd : a ^ p % 2 = 1 := by
          rw [Nat.pow_mod, ha2, one_pow]
          rfl
        have hbp_sq : b ^ p = (a ^ p) ^ 2 := by rw [ha, mul_pow, pow_two]
        rw [hbp_sq]
        exact odd_sq_mod_eight hap_odd
    have hr_odd : Odd r := hrp.odd_of_ne_two (by omega)
    have hc8 : c % 8 = 1 := by
      have heq8 : (2 ^ k + b ^ p) % 8 = c ^ r % 8 := congrArg (· % 8) heq
      have h2k0 : 2 ^ k % 8 = 0 := Nat.mod_eq_zero_of_dvd h2k8
      rw [Nat.add_mod, h2k0, zero_add, Nat.mod_mod, hbp_mod8,
        odd_pow_odd_mod_eight hc2 hr_odd] at heq8
      exact heq8.symm
    have hcr9 : c ^ r % 9 = 1 := by
      have heq9 : (2 ^ k + b ^ p) % 9 = c ^ r % 9 := congrArg (· % 9) heq
      have h2k9 : 2 ^ k % 9 = 1 := two_pow_mod_nine_of_six_dvd h6k
      have h9bp : 9 ∣ b ^ p := by
        have h3p : 3 ^ p ∣ b ^ p := pow_dvd_pow_of_dvd h3b p
        exact dvd_trans (by rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact pow_dvd_pow 3 (by omega)) h3p
      have hbp9 : b ^ p % 9 = 0 := Nat.mod_eq_zero_of_dvd h9bp
      rw [Nat.add_mod, h2k9, hbp9] at heq9
      omega
    have hc9 : c % 9 = 1 := mod_nine_eq_one_of_pow_prime hrp hr30 hcr9
    have hc72 : c % 72 = 1 := by omega
    have hc73 : 73 ≤ c := by omega
    exact h1 b c p r k hb2 hc2 hbc hpr hp_kind hp4_or_sq h6k hk6 h64 hrp hr30 hr8 h3b hb3
      hc8 hc9 hc72 hc73 hlucas hno32 hno23 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1
