import OMAReductions.R_oeis_a306240_R1_H3_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a306240.R1.H3.R1 at n = 42.
  For every n ≤ 42, we exhibit x ≤ 2 and y with x^6 + y^3 ≤ n such that
  2 * (n - (x^6 + y^3)) + 1 is 1, a perfect square, or a prime ≡ 1 (mod 4),
  so every prime p ≡ 3 (mod 4) has even factorization exponent. Leftover: n > 42.
-/

namespace OMA.R_oeis_a306240_R1_H3_R1_H1_R1

private lemma even_fac_one : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((1 : ℕ).factorization p) := by
  intro p _ _; simp

private lemma even_fac_sq (k : ℕ) : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((k ^ 2).factorization p) := by
  intro p _ _
  rw [Nat.factorization_pow]
  exact ⟨k.factorization p, by simp [two_mul]⟩

private lemma even_fac_prime_mod4_one {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (q.factorization p) := by
  intro p _ hp4
  have hne : p ≠ q := by omega
  rw [hq.factorization, Finsupp.single_eq_of_ne hne]
  exact ⟨0, rfl⟩

private theorem exists_0 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 0 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (0 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (0 - (0^6 + 0^3)) + 1 = 1 by norm_num]; exact even_fac_one⟩
private theorem exists_1 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (1 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (1 - (0^6 + 1^3)) + 1 = 1 by norm_num]; exact even_fac_one⟩
private theorem exists_2 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 2 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (2 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (2 - (0^6 + 0^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_3 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 3 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (3 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (3 - (0^6 + 1^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_4 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 4 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (4 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (4 - (0^6 + 0^3)) + 1 = 3 ^ 2 by norm_num]; exact even_fac_sq 3⟩
private theorem exists_5 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 5 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (5 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (5 - (0^6 + 1^3)) + 1 = 3 ^ 2 by norm_num]; exact even_fac_sq 3⟩
private theorem exists_6 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 6 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (6 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (6 - (0^6 + 0^3)) + 1 = 13 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (13 : ℕ).Prime) (by norm_num)⟩
private theorem exists_7 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 7 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (7 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (7 - (0^6 + 1^3)) + 1 = 13 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (13 : ℕ).Prime) (by norm_num)⟩
private theorem exists_8 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 8 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (8 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (8 - (0^6 + 0^3)) + 1 = 17 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (17 : ℕ).Prime) (by norm_num)⟩
private theorem exists_9 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 9 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (9 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (9 - (0^6 + 1^3)) + 1 = 17 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (17 : ℕ).Prime) (by norm_num)⟩
private theorem exists_10 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 10 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (10 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (10 - (0^6 + 2^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_11 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 11 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (11 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 2, by norm_num, by norm_num, by rw [show 2 * (11 - (1^6 + 2^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_12 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 12 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (12 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (12 - (0^6 + 0^3)) + 1 = 5 ^ 2 by norm_num]; exact even_fac_sq 5⟩
private theorem exists_13 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 13 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (13 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (13 - (0^6 + 1^3)) + 1 = 5 ^ 2 by norm_num]; exact even_fac_sq 5⟩
private theorem exists_14 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 14 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (14 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (14 - (0^6 + 0^3)) + 1 = 29 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (29 : ℕ).Prime) (by norm_num)⟩
private theorem exists_15 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 15 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (15 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (15 - (0^6 + 1^3)) + 1 = 29 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (29 : ℕ).Prime) (by norm_num)⟩
private theorem exists_16 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 16 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (16 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (16 - (0^6 + 2^3)) + 1 = 17 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (17 : ℕ).Prime) (by norm_num)⟩
private theorem exists_17 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 17 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (17 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 2, by norm_num, by norm_num, by rw [show 2 * (17 - (1^6 + 2^3)) + 1 = 17 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (17 : ℕ).Prime) (by norm_num)⟩
private theorem exists_18 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 18 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (18 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (18 - (0^6 + 0^3)) + 1 = 37 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (37 : ℕ).Prime) (by norm_num)⟩
private theorem exists_19 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 19 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (19 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (19 - (0^6 + 1^3)) + 1 = 37 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (37 : ℕ).Prime) (by norm_num)⟩
private theorem exists_20 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 20 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (20 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (20 - (0^6 + 0^3)) + 1 = 41 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (41 : ℕ).Prime) (by norm_num)⟩
private theorem exists_21 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 21 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (21 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (21 - (0^6 + 1^3)) + 1 = 41 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (41 : ℕ).Prime) (by norm_num)⟩
private theorem exists_22 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 22 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (22 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (22 - (0^6 + 2^3)) + 1 = 29 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (29 : ℕ).Prime) (by norm_num)⟩
private theorem exists_23 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 23 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (23 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 2, by norm_num, by norm_num, by rw [show 2 * (23 - (1^6 + 2^3)) + 1 = 29 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (29 : ℕ).Prime) (by norm_num)⟩
private theorem exists_24 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 24 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (24 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (24 - (0^6 + 0^3)) + 1 = 7 ^ 2 by norm_num]; exact even_fac_sq 7⟩
private theorem exists_25 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 25 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (25 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (25 - (0^6 + 1^3)) + 1 = 7 ^ 2 by norm_num]; exact even_fac_sq 7⟩
private theorem exists_26 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 26 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (26 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (26 - (0^6 + 0^3)) + 1 = 53 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (53 : ℕ).Prime) (by norm_num)⟩
private theorem exists_27 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 27 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (27 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (27 - (0^6 + 1^3)) + 1 = 53 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (53 : ℕ).Prime) (by norm_num)⟩
private theorem exists_28 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 28 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (28 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (28 - (0^6 + 2^3)) + 1 = 41 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (41 : ℕ).Prime) (by norm_num)⟩
private theorem exists_29 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 29 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (29 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (29 - (0^6 + 3^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_30 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 30 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (30 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (30 - (0^6 + 0^3)) + 1 = 61 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (61 : ℕ).Prime) (by norm_num)⟩
private theorem exists_31 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 31 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (31 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (31 - (0^6 + 1^3)) + 1 = 61 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (61 : ℕ).Prime) (by norm_num)⟩
private theorem exists_32 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 32 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (32 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (32 - (0^6 + 2^3)) + 1 = 7 ^ 2 by norm_num]; exact even_fac_sq 7⟩
private theorem exists_33 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 33 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (33 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (33 - (0^6 + 3^3)) + 1 = 13 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (13 : ℕ).Prime) (by norm_num)⟩
private theorem exists_34 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 34 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (34 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (34 - (0^6 + 2^3)) + 1 = 53 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (53 : ℕ).Prime) (by norm_num)⟩
private theorem exists_35 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 35 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (35 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (35 - (0^6 + 3^3)) + 1 = 17 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (17 : ℕ).Prime) (by norm_num)⟩
private theorem exists_36 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 36 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (36 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (36 - (0^6 + 0^3)) + 1 = 73 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (73 : ℕ).Prime) (by norm_num)⟩
private theorem exists_37 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 37 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (37 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (37 - (0^6 + 1^3)) + 1 = 73 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (73 : ℕ).Prime) (by norm_num)⟩
private theorem exists_38 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 38 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (38 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (38 - (0^6 + 2^3)) + 1 = 61 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (61 : ℕ).Prime) (by norm_num)⟩
private theorem exists_39 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 39 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (39 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (39 - (0^6 + 3^3)) + 1 = 5 ^ 2 by norm_num]; exact even_fac_sq 5⟩
private theorem exists_40 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 40 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (40 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (40 - (0^6 + 0^3)) + 1 = 9 ^ 2 by norm_num]; exact even_fac_sq 9⟩
private theorem exists_41 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 41 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (41 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (41 - (0^6 + 1^3)) + 1 = 9 ^ 2 by norm_num]; exact even_fac_sq 9⟩
private theorem exists_42 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 42 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (42 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 1, by norm_num, by norm_num, by rw [show 2 * (42 - (1^6 + 1^3)) + 1 = 9 ^ 2 by norm_num]; exact even_fac_sq 9⟩
private theorem exists_block_0_21 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 21) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
private theorem exists_block_22_42 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 42) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42

def H1 : Prop := ∀ n : ℕ, n ≤ 42 → ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p))

def H2 : Prop := ∀ n : ℕ, 42 < n → ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p))

theorem H1_holds : H1 := by
  intro n hn
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_0_21 n (Nat.zero_le n) (Nat.lt_succ_iff.mp h22)
  exact exists_block_22_42 n h22 hn

theorem main : H1 → H2 → OMA.R_oeis_a306240_R1_H3_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 42 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a306240_R1_H3_R1_H1_R1
