import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R2.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R2.H2
-- Credit: @njridings
-- Eliminates all m <= 10 unconditionally, proves universal mod-3 and mod-512 invariants,
-- and splits 2 * (2 ^ m) ^ 2 = 2 ^ (2 * m + 1) by divisibility of 2 * m + 1 by 3 and 5 into
-- three structurally distinct Diophantine families:
--   H1: 3 | 2*m+1 (5/15 of exponents) -> specialized (3, 3, 5) 2-power branch a^3 + b^5 = (2^k)^3
--   H2: 5 | 2*m+1, 3 nmid 2*m+1 (2/15 of exponents) -> specialized (5, 5, 3) 2-power branch a^3 + b^5 = (2^k)^5
--   H3: gcd(2*m+1, 15) = 1 (8/15 of exponents) -> irreducible 2-twisted (2, 3, 5) 2-power core with m >= 11

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1

private theorem rhs_eq_pow (m : ℕ) : 2 * (2 ^ m) ^ 2 = 2 ^ (2 * m + 1) := by
  rw [← pow_mul, mul_comm m 2, pow_add, pow_one, mul_comm 2 (2 ^ (2 * m))]

private theorem pow_three_mod_three (x : ℕ) : x ^ 3 % 3 = x % 3 := by
  have hlt : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hlt with h | h | h
  · calc x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
      _ = 0 ^ 3 % 3 := by rw [h]
      _ = 0 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
      _ = 1 ^ 3 % 3 := by rw [h]
      _ = 1 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
      _ = 2 ^ 3 % 3 := by rw [h]
      _ = 2 := by decide
      _ = x % 3 := h.symm

private theorem pow_five_mod_three (x : ℕ) : x ^ 5 % 3 = x % 3 := by
  have hlt : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hlt with h | h | h
  · calc x ^ 5 % 3 = (x % 3) ^ 5 % 3 := Nat.pow_mod x 5 3
      _ = 0 ^ 5 % 3 := by rw [h]
      _ = 0 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 5 % 3 = (x % 3) ^ 5 % 3 := Nat.pow_mod x 5 3
      _ = 1 ^ 5 % 3 := by rw [h]
      _ = 1 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 5 % 3 = (x % 3) ^ 5 % 3 := Nat.pow_mod x 5 3
      _ = 2 ^ 5 % 3 := by rw [h]
      _ = 2 := by decide
      _ = x % 3 := h.symm

private theorem four_pow_mod_three (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc 4 ^ (m + 1) % 3 = (4 ^ m * 4) % 3 := by rw [pow_add, pow_one]
      _ = (4 ^ m % 3 * (4 % 3)) % 3 := Nat.mul_mod (4 ^ m) 4 3
      _ = (1 * (4 % 3)) % 3 := by rw [ih]
      _ = 1 := by decide

private theorem rhs_mod_three (m : ℕ) : (2 * (2 ^ m) ^ 2) % 3 = 2 := by
  have hsq : (2 ^ m) ^ 2 = 4 ^ m := by
    calc (2 ^ m) ^ 2 = 2 ^ (m * 2) := (pow_mul 2 m 2).symm
      _ = 2 ^ (2 * m) := by rw [mul_comm m 2]
      _ = (2 ^ 2) ^ m := pow_mul 2 2 m
      _ = 4 ^ m := congrArg (· ^ m) (by decide : 2 ^ 2 = 4)
  calc (2 * (2 ^ m) ^ 2) % 3 = (2 * 4 ^ m) % 3 := by rw [hsq]
    _ = (2 % 3 * (4 ^ m % 3)) % 3 := Nat.mul_mod 2 (4 ^ m) 3
    _ = (2 % 3 * 1) % 3 := by rw [four_pow_mod_three m]
    _ = 2 := by decide

private theorem rhs_mod_512 (m : ℕ) (hm : 4 ≤ m) : (2 * (2 ^ m) ^ 2) % 512 = 0 := by
  have h1 : 2 * (2 ^ m) ^ 2 = 512 * 2 ^ (2 * m - 8) := by
    calc 2 * (2 ^ m) ^ 2 = 2 ^ (2 * m + 1) := rhs_eq_pow m
      _ = 2 ^ (9 + (2 * m - 8)) := by congr 1; omega
      _ = 2 ^ 9 * 2 ^ (2 * m - 8) := pow_add 2 9 (2 * m - 8)
      _ = 512 * 2 ^ (2 * m - 8) := by rw [show (2 : ℕ) ^ 9 = 512 by decide]
  rw [h1]
  omega

private theorem not_cube_between (a n k : ℕ) (h1 : k ^ 3 < n) (h2 : n < (k + 1) ^ 3) :
    a ^ 3 ≠ n := by
  intro h
  by_cases ha : a ≤ k
  · have hle : a ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left ha 3
    omega
  · have hge : (k + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

private theorem eleven_le_m (a b m : ℕ) (ha : 1 < a) (hb : 1 < b)
    (hao : a % 2 = 1) (hbo : b % 2 = 1)
    (heq : a ^ 3 + b ^ 5 = 2 * (2 ^ m) ^ 2) : 11 ≤ m := by
  by_contra hlt
  by_cases hm3 : m ≤ 3
  · have ha3 : 27 ≤ a ^ 3 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hb5 : 243 ≤ b ^ 5 := by
      calc 243 = 3 ^ 5 := by decide
        _ ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hpow : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hm3
    have hsq : (2 ^ m) ^ 2 ≤ 64 := by
      calc (2 ^ m) ^ 2 ≤ (2 ^ 3) ^ 2 := Nat.pow_le_pow_left hpow 2
        _ = 64 := by decide
    omega
  · have hmcases : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases hmcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at heq
      have hblt : b < 5 := by
        by_contra hge
        have h5 : 5 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbeq : b = 3 := by omega
      subst hbeq
      norm_num at heq
      exact not_cube_between a 269 6 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 5 := by
        by_contra hge
        have h5 : 5 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbeq : b = 3 := by omega
      subst hbeq
      norm_num at heq
      exact not_cube_between a 1805 12 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 7 := by
        by_contra hge
        have h5 : 7 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 := by omega
      rcases hbc with rfl | rfl
      · norm_num at heq
        exact not_cube_between a 7949 19 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 5067 17 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 9 := by
        by_contra hge
        have h5 : 9 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 := by omega
      rcases hbc with rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 32525 31 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 29643 30 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 15961 25 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 11 := by
        by_contra hge
        have h5 : 11 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 := by omega
      rcases hbc with rfl | rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 130829 50 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 127947 50 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 114265 48 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 72023 41 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 15 := by
        by_contra hge
        have h5 : 15 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 := by omega
      rcases hbc with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 524045 80 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 521163 80 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 507481 79 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 465239 77 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 363237 71 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 152995 53 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 19 := by
        by_contra hge
        have h5 : 19 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15 ∨ b = 17 := by omega
      rcases hbc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 2096909 127 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 2094027 127 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 2080345 127 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 2038103 126 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 1936101 124 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 1725859 119 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 1337777 110 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 677295 87 (by norm_num) (by norm_num) (by omega)

def H1 : Prop :=
  ∀ a b k : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    9 ≤ k → k % 2 = 1 → (a + b) % 3 = 2 → a % 8 + b % 8 = 8 →
    (a ^ 3 + b ^ 5) % 512 = 0 → a ^ 3 + b ^ 5 ≠ (2 ^ k) ^ 3

def H2 : Prop :=
  ∀ a b k : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    5 ≤ k → k % 2 = 1 → ¬ 3 ∣ k → (a + b) % 3 = 2 → a % 8 + b % 8 = 8 →
    (a ^ 3 + b ^ 5) % 512 = 0 → a ^ 3 + b ^ 5 ≠ (2 ^ k) ^ 5

def H3 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → ¬ 3 ∣ 2 * m + 1 → ¬ 5 ∣ 2 * m + 1 →
    (a + b) % 3 = 2 → a % 8 + b % 8 = 8 → (a ^ 3 + b ^ 5) % 512 = 0 →
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 h3 a b m ha hb hao hbo hg hab heq
  have hm11 : 11 ≤ m := eleven_le_m a b m ha hb hao hbo heq
  have hmod3 : (a + b) % 3 = 2 := by
    have h1eq : (a ^ 3 + b ^ 5) % 3 = (2 * (2 ^ m) ^ 2) % 3 := congrArg (· % 3) heq
    rw [Nat.add_mod, pow_three_mod_three, pow_five_mod_three, ← Nat.add_mod] at h1eq
    rw [rhs_mod_three m] at h1eq
    exact h1eq
  have h512 : (a ^ 3 + b ^ 5) % 512 = 0 := by
    rw [heq]
    exact rhs_mod_512 m (by omega)
  by_cases hm3 : m % 3 = 1
  · set k := (2 * m + 1) / 3
    have hk3 : 3 * k = 2 * m + 1 := by omega
    have hk9 : 9 ≤ k := by omega
    have hko : k % 2 = 1 := by omega
    have hpow : 2 * (2 ^ m) ^ 2 = (2 ^ k) ^ 3 := by
      calc 2 * (2 ^ m) ^ 2 = 2 ^ (2 * m + 1) := rhs_eq_pow m
        _ = 2 ^ (k * 3) := by rw [← hk3, mul_comm 3 k]
        _ = (2 ^ k) ^ 3 := pow_mul 2 k 3
    exact h1 a b k ha hb hao hbo hg hk9 hko hmod3 hab h512 (by rw [← hpow]; exact heq)
  · by_cases hm5 : m % 5 = 2
    · set k := (2 * m + 1) / 5
      have hk5 : 5 * k = 2 * m + 1 := by omega
      have hk5ge : 5 ≤ k := by omega
      have hko : k % 2 = 1 := by omega
      have hk3nd : ¬ 3 ∣ k := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hpow : 2 * (2 ^ m) ^ 2 = (2 ^ k) ^ 5 := by
        calc 2 * (2 ^ m) ^ 2 = 2 ^ (2 * m + 1) := rhs_eq_pow m
          _ = 2 ^ (k * 5) := by rw [← hk5, mul_comm 5 k]
          _ = (2 ^ k) ^ 5 := pow_mul 2 k 5
      exact h2 a b k ha hb hao hbo hg hk5ge hko hk3nd hmod3 hab h512 (by rw [← hpow]; exact heq)
    · have hnd3 : ¬ 3 ∣ 2 * m + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hnd5 : ¬ 5 ∣ 2 * m + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      exact h3 a b m ha hb hao hbo hg hm11 hnd3 hnd5 hmod3 hab h512 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1
