import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H2
-- Credit: @njridings
-- Decomposes the pure-N pairwise-coprime (p, q, 4) generalized Fermat system
-- (a^p + b^q != w^4, a^p != b^q + w^4, b^q != a^p + w^4) into two structurally sharp walls
-- equipped with exact 2-adic / 8-adic / 16-adic parity congruences (using x^k % 8 = x % 8 for odd x, k):
--   H1 (sum): a^p + b^q != w^4 with 2 <= w and the exact 3-way 2-adic wall
--       (2 | w -> (a + b) % 8 = 0 and 16 | a^p + b^q; 2 | a -> b % 8 = 1; 2 | b -> a % 8 = 1).
--   H2 (unified difference): x^r != y^s + w^4 (2 < r, 2 < s primes) with 2 <= x and the exact 3-way wall
--       (2 | x -> y % 8 = 7; 2 | y -> x % 8 = 1 and 9 <= x; 2 | w -> x % 8 = y % 8 and 16 | w^4).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1

private theorem odd_sq_mod8 {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow4_mod8 {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 8 = 1 := by
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  calc x ^ 4 % 8 = (x ^ 2) ^ 2 % 8 := by rw [← pow_mul]
    _ = (x ^ 2 % 8) ^ 2 % 8 := Nat.pow_mod _ _ 8
    _ = 1 ^ 2 % 8 := by rw [hsq]
    _ = 1 := by decide

private theorem odd_pow_odd_mod8 {x k : ℕ} (hx : x % 2 = 1) (hk : k % 2 = 1) :
    x ^ k % 8 = x % 8 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  have h2m : ∀ n : ℕ, x ^ (2 * n) % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by ring
      rw [hstep, Nat.mul_mod, ih, hsq]
  rw [hm, pow_succ, Nat.mul_mod, h2m m, one_mul, Nat.mod_mod]

private theorem even_pow_dvd8 {x k : ℕ} (hx : 2 ∣ x) (hk : 3 ≤ k) : 8 ∣ x ^ k := by
  have h1 : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk
  have h2 : 2 ^ k ∣ x ^ k := pow_dvd_pow_of_dvd hx k
  exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (dvd_trans h1 h2)

private theorem even_pow4_dvd16 {w : ℕ} (hw : 2 ∣ w) : 16 ∣ w ^ 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide]
  exact pow_dvd_pow_of_dvd hw 4

private theorem two_dvd_one_of_three {a b w : ℕ} (h2 : 2 ∣ a * b * w) :
    2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ w := by
  rcases Nat.prime_two.dvd_mul.mp h2 with h2ab | h2w
  · rcases Nat.prime_two.dvd_mul.mp h2ab with h2a | h2b
    · exact Or.inl h2a
    · exact Or.inr (Or.inl h2b)
  · exact Or.inr (Or.inr h2w)

private theorem odd_of_coprime_even {x y : ℕ} (hxy : x.Coprime y) (hy : 2 ∣ y) : x % 2 = 1 := by
  by_contra hxe
  have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
  have h2g : 2 ∣ x.gcd y := Nat.dvd_gcd h2x hy
  rw [hxy.gcd_eq_one] at h2g
  exact (by decide : ¬ 2 ∣ 1) h2g

def H1 : Prop :=
  ∀ {p q a b w : ℕ},
    p.Prime → q.Prime → 2 < p → p ≤ q →
    0 < a → 0 < b → 2 ≤ w →
    a.Coprime b → a.Coprime w → b.Coprime w →
    ((2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 16 ∣ a ^ p + b ^ q) ∨
     (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ 8 ∣ a ^ p) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ 8 ∣ b ^ q)) →
    a ^ p + b ^ q ≠ w ^ 4

def H2 : Prop :=
  ∀ {r s x y w : ℕ},
    r.Prime → s.Prime → 2 < r → 2 < s →
    2 ≤ x → 0 < y → 0 < w →
    x.Coprime y → x.Coprime w → y.Coprime w →
    ((2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ 8 ∣ x ^ r) ∨
     (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ 9 ≤ x ∧ 8 ∣ y ^ s) ∨
     (2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ 16 ∣ w ^ 4)) →
    x ^ r ≠ y ^ s + w ^ 4

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 p q a b w hp hq hp2 hpq ha hb hw hab haw hbw hev
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hdiff_core : ∀ {r s x y : ℕ}, r.Prime → s.Prime → 2 < r → 2 < s →
      0 < x → 0 < y → x.Coprime y → x.Coprime w → y.Coprime w →
      2 ∣ x * y * w → x ^ r ≠ y ^ s + w ^ 4 := by
    intro r s x y hr hs hr2 hs2 hx hy hxy hxw hyw h2xyw heq
    have hr_odd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
    have hs_odd : s % 2 = 1 := hs.eq_two_or_odd.resolve_left (by omega)
    have hx2 : 2 ≤ x := by
      by_contra hlt
      have hx1 : x = 1 := by omega
      rw [hx1, one_pow] at heq
      have hy1 : 1 ≤ y ^ s := pow_pos hy s
      have hw1 : 1 ≤ w ^ 4 := pow_pos hw 4
      omega
    have hwall :
        (2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ 8 ∣ x ^ r) ∨
        (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ 9 ≤ x ∧ 8 ∣ y ^ s) ∨
        (2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ 16 ∣ w ^ 4) := by
      rcases two_dvd_one_of_three h2xyw with h2x | h2y | h2w
      · left
        have hyo : y % 2 = 1 := odd_of_coprime_even hxy.symm h2x
        have hwo : w % 2 = 1 := odd_of_coprime_even hxw.symm h2x
        have h8x : 8 ∣ x ^ r := even_pow_dvd8 h2x (by omega)
        have h8 := congrArg (· % 8) heq
        rw [Nat.mod_eq_zero_of_dvd h8x, Nat.add_mod, odd_pow_odd_mod8 hyo hs_odd,
          odd_pow4_mod8 hwo] at h8
        exact ⟨h2x, hyo, hwo, by omega, h8x⟩
      · right; left
        have hxo : x % 2 = 1 := odd_of_coprime_even hxy h2y
        have hwo : w % 2 = 1 := odd_of_coprime_even hyw.symm h2y
        have h8y : 8 ∣ y ^ s := even_pow_dvd8 h2y (by omega)
        have h8 := congrArg (· % 8) heq
        rw [odd_pow_odd_mod8 hxo hr_odd, Nat.add_mod, Nat.mod_eq_zero_of_dvd h8y,
          odd_pow4_mod8 hwo] at h8
        exact ⟨h2y, hxo, hwo, by omega, by omega, h8y⟩
      · right; right
        have hxo : x % 2 = 1 := odd_of_coprime_even hxw h2w
        have hyo : y % 2 = 1 := odd_of_coprime_even hyw h2w
        have h16w : 16 ∣ w ^ 4 := even_pow4_dvd16 h2w
        have h8w : 8 ∣ w ^ 4 := dvd_trans (by decide : 8 ∣ 16) h16w
        have h8 := congrArg (· % 8) heq
        rw [odd_pow_odd_mod8 hxo hr_odd, Nat.add_mod, odd_pow_odd_mod8 hyo hs_odd,
          Nat.mod_eq_zero_of_dvd h8w] at h8
        exact ⟨h2w, hxo, hyo, by omega, h16w⟩
    exact h2 hr hs hr2 hs2 hx2 hy hw hxy hxw hyw hwall heq
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hw2 : 2 ≤ w := by
      by_contra hlt
      have hw1 : w = 1 := by omega
      rw [hw1, one_pow] at heq
      have ha1 : 1 ≤ a ^ p := pow_pos ha p
      have hb1 : 1 ≤ b ^ q := pow_pos hb q
      omega
    have hwall :
        (2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 16 ∣ a ^ p + b ^ q) ∨
        (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ 8 ∣ a ^ p) ∨
        (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ 8 ∣ b ^ q) := by
      rcases two_dvd_one_of_three hev with h2a | h2b | h2w
      · right; left
        have hbo : b % 2 = 1 := odd_of_coprime_even hab.symm h2a
        have hwo : w % 2 = 1 := odd_of_coprime_even haw.symm h2a
        have h8a : 8 ∣ a ^ p := even_pow_dvd8 h2a (by omega)
        have h8 := congrArg (· % 8) heq
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h8a, odd_pow_odd_mod8 hbo hq_odd,
          odd_pow4_mod8 hwo] at h8
        exact ⟨h2a, hbo, hwo, by omega, h8a⟩
      · right; right
        have hao : a % 2 = 1 := odd_of_coprime_even hab h2b
        have hwo : w % 2 = 1 := odd_of_coprime_even hbw.symm h2b
        have h8b : 8 ∣ b ^ q := even_pow_dvd8 h2b (by omega)
        have h8 := congrArg (· % 8) heq
        rw [Nat.add_mod, odd_pow_odd_mod8 hao hp_odd, Nat.mod_eq_zero_of_dvd h8b,
          odd_pow4_mod8 hwo] at h8
        exact ⟨h2b, hao, hwo, by omega, h8b⟩
      · left
        have hao : a % 2 = 1 := odd_of_coprime_even haw h2w
        have hbo : b % 2 = 1 := odd_of_coprime_even hbw h2w
        have h16w : 16 ∣ a ^ p + b ^ q := by
          rw [heq]
          exact even_pow4_dvd16 h2w
        have h8w : 8 ∣ a ^ p + b ^ q := dvd_trans (by decide : 8 ∣ 16) h16w
        have h8 : (a ^ p + b ^ q) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8w
        rw [Nat.add_mod, odd_pow_odd_mod8 hao hp_odd, odd_pow_odd_mod8 hbo hq_odd] at h8
        exact ⟨h2w, hao, hbo, by omega, h16w⟩
    exact h1 hp hq hp2 hpq ha hb hw2 hab haw hbw hwall heq
  · exact hdiff_core hp hq hp2 (by omega) ha hb hab haw hbw hev
  · exact hdiff_core hq hp (by omega) hp2 hb ha hab.symm hbw haw
      (by rwa [mul_comm b a])

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1
