import OMAReductions.R_oeis_a276825_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 7 ≤ k ≤ 156 of H1 of oeis-a276825.R1.H2.R1.
  The leftover is the same statement for k > 156.
-/

namespace OMA.R_oeis_a276825_R1_H2_R1_H1_R1

private theorem exists_7 : ∃ x : ℕ, 0 < x ∧ x < 7 ∧ let q := 7 ^ 2 + 7 * x + x ^ 2; (7 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (7 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_8 : ∃ x : ℕ, 0 < x ∧ x < 8 ∧ let q := 8 ^ 2 + 8 * x + x ^ 2; (8 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (8 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_9 : ∃ x : ℕ, 0 < x ∧ x < 9 ∧ let q := 9 ^ 2 + 9 * x + x ^ 2; (9 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (9 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_10 : ∃ x : ℕ, 0 < x ∧ x < 10 ∧ let q := 10 ^ 2 + 10 * x + x ^ 2; (10 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (10 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_11 : ∃ x : ℕ, 0 < x ∧ x < 11 ∧ let q := 11 ^ 2 + 11 * x + x ^ 2; (11 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (11 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_12 : ∃ x : ℕ, 0 < x ∧ x < 12 ∧ let q := 12 ^ 2 + 12 * x + x ^ 2; (12 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (12 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_13 : ∃ x : ℕ, 0 < x ∧ x < 13 ∧ let q := 13 ^ 2 + 13 * x + x ^ 2; (13 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (13 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_14 : ∃ x : ℕ, 0 < x ∧ x < 14 ∧ let q := 14 ^ 2 + 14 * x + x ^ 2; (14 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (14 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_15 : ∃ x : ℕ, 0 < x ∧ x < 15 ∧ let q := 15 ^ 2 + 15 * x + x ^ 2; (15 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (15 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16 : ∃ x : ℕ, 0 < x ∧ x < 16 ∧ let q := 16 ^ 2 + 16 * x + x ^ 2; (16 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (16 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_17 : ∃ x : ℕ, 0 < x ∧ x < 17 ∧ let q := 17 ^ 2 + 17 * x + x ^ 2; (17 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (17 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_18 : ∃ x : ℕ, 0 < x ∧ x < 18 ∧ let q := 18 ^ 2 + 18 * x + x ^ 2; (18 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (18 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_19 : ∃ x : ℕ, 0 < x ∧ x < 19 ∧ let q := 19 ^ 2 + 19 * x + x ^ 2; (19 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (19 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_20 : ∃ x : ℕ, 0 < x ∧ x < 20 ∧ let q := 20 ^ 2 + 20 * x + x ^ 2; (20 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (20 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_21 : ∃ x : ℕ, 0 < x ∧ x < 21 ∧ let q := 21 ^ 2 + 21 * x + x ^ 2; (21 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (21 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_22 : ∃ x : ℕ, 0 < x ∧ x < 22 ∧ let q := 22 ^ 2 + 22 * x + x ^ 2; (22 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (22 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_23 : ∃ x : ℕ, 0 < x ∧ x < 23 ∧ let q := 23 ^ 2 + 23 * x + x ^ 2; (23 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (23 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_24 : ∃ x : ℕ, 0 < x ∧ x < 24 ∧ let q := 24 ^ 2 + 24 * x + x ^ 2; (24 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (24 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_25 : ∃ x : ℕ, 0 < x ∧ x < 25 ∧ let q := 25 ^ 2 + 25 * x + x ^ 2; (25 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (25 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_26 : ∃ x : ℕ, 0 < x ∧ x < 26 ∧ let q := 26 ^ 2 + 26 * x + x ^ 2; (26 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (26 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_27 : ∃ x : ℕ, 0 < x ∧ x < 27 ∧ let q := 27 ^ 2 + 27 * x + x ^ 2; (27 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (27 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_28 : ∃ x : ℕ, 0 < x ∧ x < 28 ∧ let q := 28 ^ 2 + 28 * x + x ^ 2; (28 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (28 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_29 : ∃ x : ℕ, 0 < x ∧ x < 29 ∧ let q := 29 ^ 2 + 29 * x + x ^ 2; (29 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (29 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_30 : ∃ x : ℕ, 0 < x ∧ x < 30 ∧ let q := 30 ^ 2 + 30 * x + x ^ 2; (30 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (30 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_31 : ∃ x : ℕ, 0 < x ∧ x < 31 ∧ let q := 31 ^ 2 + 31 * x + x ^ 2; (31 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (31 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_32 : ∃ x : ℕ, 0 < x ∧ x < 32 ∧ let q := 32 ^ 2 + 32 * x + x ^ 2; (32 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (32 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_33 : ∃ x : ℕ, 0 < x ∧ x < 33 ∧ let q := 33 ^ 2 + 33 * x + x ^ 2; (33 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (33 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_34 : ∃ x : ℕ, 0 < x ∧ x < 34 ∧ let q := 34 ^ 2 + 34 * x + x ^ 2; (34 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (34 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_35 : ∃ x : ℕ, 0 < x ∧ x < 35 ∧ let q := 35 ^ 2 + 35 * x + x ^ 2; (35 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (35 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_36 : ∃ x : ℕ, 0 < x ∧ x < 36 ∧ let q := 36 ^ 2 + 36 * x + x ^ 2; (36 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (36 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_37 : ∃ x : ℕ, 0 < x ∧ x < 37 ∧ let q := 37 ^ 2 + 37 * x + x ^ 2; (37 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (37 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_38 : ∃ x : ℕ, 0 < x ∧ x < 38 ∧ let q := 38 ^ 2 + 38 * x + x ^ 2; (38 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (38 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_39 : ∃ x : ℕ, 0 < x ∧ x < 39 ∧ let q := 39 ^ 2 + 39 * x + x ^ 2; (39 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (39 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_40 : ∃ x : ℕ, 0 < x ∧ x < 40 ∧ let q := 40 ^ 2 + 40 * x + x ^ 2; (40 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (40 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_41 : ∃ x : ℕ, 0 < x ∧ x < 41 ∧ let q := 41 ^ 2 + 41 * x + x ^ 2; (41 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (41 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_42 : ∃ x : ℕ, 0 < x ∧ x < 42 ∧ let q := 42 ^ 2 + 42 * x + x ^ 2; (42 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (42 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_43 : ∃ x : ℕ, 0 < x ∧ x < 43 ∧ let q := 43 ^ 2 + 43 * x + x ^ 2; (43 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (43 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_44 : ∃ x : ℕ, 0 < x ∧ x < 44 ∧ let q := 44 ^ 2 + 44 * x + x ^ 2; (44 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (44 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_45 : ∃ x : ℕ, 0 < x ∧ x < 45 ∧ let q := 45 ^ 2 + 45 * x + x ^ 2; (45 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (45 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_46 : ∃ x : ℕ, 0 < x ∧ x < 46 ∧ let q := 46 ^ 2 + 46 * x + x ^ 2; (46 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (46 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_47 : ∃ x : ℕ, 0 < x ∧ x < 47 ∧ let q := 47 ^ 2 + 47 * x + x ^ 2; (47 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (47 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_48 : ∃ x : ℕ, 0 < x ∧ x < 48 ∧ let q := 48 ^ 2 + 48 * x + x ^ 2; (48 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (48 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_49 : ∃ x : ℕ, 0 < x ∧ x < 49 ∧ let q := 49 ^ 2 + 49 * x + x ^ 2; (49 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (49 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_50 : ∃ x : ℕ, 0 < x ∧ x < 50 ∧ let q := 50 ^ 2 + 50 * x + x ^ 2; (50 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (50 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_51 : ∃ x : ℕ, 0 < x ∧ x < 51 ∧ let q := 51 ^ 2 + 51 * x + x ^ 2; (51 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (51 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_52 : ∃ x : ℕ, 0 < x ∧ x < 52 ∧ let q := 52 ^ 2 + 52 * x + x ^ 2; (52 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (52 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_53 : ∃ x : ℕ, 0 < x ∧ x < 53 ∧ let q := 53 ^ 2 + 53 * x + x ^ 2; (53 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (53 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_54 : ∃ x : ℕ, 0 < x ∧ x < 54 ∧ let q := 54 ^ 2 + 54 * x + x ^ 2; (54 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (54 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_55 : ∃ x : ℕ, 0 < x ∧ x < 55 ∧ let q := 55 ^ 2 + 55 * x + x ^ 2; (55 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (55 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_56 : ∃ x : ℕ, 0 < x ∧ x < 56 ∧ let q := 56 ^ 2 + 56 * x + x ^ 2; (56 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (56 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_57 : ∃ x : ℕ, 0 < x ∧ x < 57 ∧ let q := 57 ^ 2 + 57 * x + x ^ 2; (57 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (57 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_58 : ∃ x : ℕ, 0 < x ∧ x < 58 ∧ let q := 58 ^ 2 + 58 * x + x ^ 2; (58 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (58 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_59 : ∃ x : ℕ, 0 < x ∧ x < 59 ∧ let q := 59 ^ 2 + 59 * x + x ^ 2; (59 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (59 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_60 : ∃ x : ℕ, 0 < x ∧ x < 60 ∧ let q := 60 ^ 2 + 60 * x + x ^ 2; (60 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (60 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_61 : ∃ x : ℕ, 0 < x ∧ x < 61 ∧ let q := 61 ^ 2 + 61 * x + x ^ 2; (61 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (61 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_62 : ∃ x : ℕ, 0 < x ∧ x < 62 ∧ let q := 62 ^ 2 + 62 * x + x ^ 2; (62 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (62 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_63 : ∃ x : ℕ, 0 < x ∧ x < 63 ∧ let q := 63 ^ 2 + 63 * x + x ^ 2; (63 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (63 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_64 : ∃ x : ℕ, 0 < x ∧ x < 64 ∧ let q := 64 ^ 2 + 64 * x + x ^ 2; (64 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (64 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_65 : ∃ x : ℕ, 0 < x ∧ x < 65 ∧ let q := 65 ^ 2 + 65 * x + x ^ 2; (65 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (65 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_66 : ∃ x : ℕ, 0 < x ∧ x < 66 ∧ let q := 66 ^ 2 + 66 * x + x ^ 2; (66 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (66 - x) ∧ Nat.Prime q) :=
  ⟨37, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_67 : ∃ x : ℕ, 0 < x ∧ x < 67 ∧ let q := 67 ^ 2 + 67 * x + x ^ 2; (67 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (67 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_68 : ∃ x : ℕ, 0 < x ∧ x < 68 ∧ let q := 68 ^ 2 + 68 * x + x ^ 2; (68 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (68 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_69 : ∃ x : ℕ, 0 < x ∧ x < 69 ∧ let q := 69 ^ 2 + 69 * x + x ^ 2; (69 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (69 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_70 : ∃ x : ℕ, 0 < x ∧ x < 70 ∧ let q := 70 ^ 2 + 70 * x + x ^ 2; (70 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (70 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_71 : ∃ x : ℕ, 0 < x ∧ x < 71 ∧ let q := 71 ^ 2 + 71 * x + x ^ 2; (71 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (71 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_72 : ∃ x : ℕ, 0 < x ∧ x < 72 ∧ let q := 72 ^ 2 + 72 * x + x ^ 2; (72 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (72 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_73 : ∃ x : ℕ, 0 < x ∧ x < 73 ∧ let q := 73 ^ 2 + 73 * x + x ^ 2; (73 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (73 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_74 : ∃ x : ℕ, 0 < x ∧ x < 74 ∧ let q := 74 ^ 2 + 74 * x + x ^ 2; (74 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (74 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_75 : ∃ x : ℕ, 0 < x ∧ x < 75 ∧ let q := 75 ^ 2 + 75 * x + x ^ 2; (75 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (75 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_76 : ∃ x : ℕ, 0 < x ∧ x < 76 ∧ let q := 76 ^ 2 + 76 * x + x ^ 2; (76 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (76 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_77 : ∃ x : ℕ, 0 < x ∧ x < 77 ∧ let q := 77 ^ 2 + 77 * x + x ^ 2; (77 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (77 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_78 : ∃ x : ℕ, 0 < x ∧ x < 78 ∧ let q := 78 ^ 2 + 78 * x + x ^ 2; (78 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (78 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_79 : ∃ x : ℕ, 0 < x ∧ x < 79 ∧ let q := 79 ^ 2 + 79 * x + x ^ 2; (79 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (79 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_80 : ∃ x : ℕ, 0 < x ∧ x < 80 ∧ let q := 80 ^ 2 + 80 * x + x ^ 2; (80 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (80 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_81 : ∃ x : ℕ, 0 < x ∧ x < 81 ∧ let q := 81 ^ 2 + 81 * x + x ^ 2; (81 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (81 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_82 : ∃ x : ℕ, 0 < x ∧ x < 82 ∧ let q := 82 ^ 2 + 82 * x + x ^ 2; (82 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (82 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_83 : ∃ x : ℕ, 0 < x ∧ x < 83 ∧ let q := 83 ^ 2 + 83 * x + x ^ 2; (83 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (83 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_84 : ∃ x : ℕ, 0 < x ∧ x < 84 ∧ let q := 84 ^ 2 + 84 * x + x ^ 2; (84 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (84 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_85 : ∃ x : ℕ, 0 < x ∧ x < 85 ∧ let q := 85 ^ 2 + 85 * x + x ^ 2; (85 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (85 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_86 : ∃ x : ℕ, 0 < x ∧ x < 86 ∧ let q := 86 ^ 2 + 86 * x + x ^ 2; (86 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (86 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_87 : ∃ x : ℕ, 0 < x ∧ x < 87 ∧ let q := 87 ^ 2 + 87 * x + x ^ 2; (87 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (87 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_88 : ∃ x : ℕ, 0 < x ∧ x < 88 ∧ let q := 88 ^ 2 + 88 * x + x ^ 2; (88 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (88 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_89 : ∃ x : ℕ, 0 < x ∧ x < 89 ∧ let q := 89 ^ 2 + 89 * x + x ^ 2; (89 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (89 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_90 : ∃ x : ℕ, 0 < x ∧ x < 90 ∧ let q := 90 ^ 2 + 90 * x + x ^ 2; (90 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (90 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_91 : ∃ x : ℕ, 0 < x ∧ x < 91 ∧ let q := 91 ^ 2 + 91 * x + x ^ 2; (91 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (91 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_92 : ∃ x : ℕ, 0 < x ∧ x < 92 ∧ let q := 92 ^ 2 + 92 * x + x ^ 2; (92 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (92 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_93 : ∃ x : ℕ, 0 < x ∧ x < 93 ∧ let q := 93 ^ 2 + 93 * x + x ^ 2; (93 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (93 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_94 : ∃ x : ℕ, 0 < x ∧ x < 94 ∧ let q := 94 ^ 2 + 94 * x + x ^ 2; (94 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (94 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_95 : ∃ x : ℕ, 0 < x ∧ x < 95 ∧ let q := 95 ^ 2 + 95 * x + x ^ 2; (95 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (95 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_96 : ∃ x : ℕ, 0 < x ∧ x < 96 ∧ let q := 96 ^ 2 + 96 * x + x ^ 2; (96 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (96 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_97 : ∃ x : ℕ, 0 < x ∧ x < 97 ∧ let q := 97 ^ 2 + 97 * x + x ^ 2; (97 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (97 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_98 : ∃ x : ℕ, 0 < x ∧ x < 98 ∧ let q := 98 ^ 2 + 98 * x + x ^ 2; (98 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (98 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_99 : ∃ x : ℕ, 0 < x ∧ x < 99 ∧ let q := 99 ^ 2 + 99 * x + x ^ 2; (99 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (99 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_100 : ∃ x : ℕ, 0 < x ∧ x < 100 ∧ let q := 100 ^ 2 + 100 * x + x ^ 2; (100 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (100 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_101 : ∃ x : ℕ, 0 < x ∧ x < 101 ∧ let q := 101 ^ 2 + 101 * x + x ^ 2; (101 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (101 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_102 : ∃ x : ℕ, 0 < x ∧ x < 102 ∧ let q := 102 ^ 2 + 102 * x + x ^ 2; (102 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (102 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_103 : ∃ x : ℕ, 0 < x ∧ x < 103 ∧ let q := 103 ^ 2 + 103 * x + x ^ 2; (103 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (103 - x) ∧ Nat.Prime q) :=
  ⟨32, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_104 : ∃ x : ℕ, 0 < x ∧ x < 104 ∧ let q := 104 ^ 2 + 104 * x + x ^ 2; (104 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (104 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_105 : ∃ x : ℕ, 0 < x ∧ x < 105 ∧ let q := 105 ^ 2 + 105 * x + x ^ 2; (105 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (105 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_106 : ∃ x : ℕ, 0 < x ∧ x < 106 ∧ let q := 106 ^ 2 + 106 * x + x ^ 2; (106 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (106 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_107 : ∃ x : ℕ, 0 < x ∧ x < 107 ∧ let q := 107 ^ 2 + 107 * x + x ^ 2; (107 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (107 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_108 : ∃ x : ℕ, 0 < x ∧ x < 108 ∧ let q := 108 ^ 2 + 108 * x + x ^ 2; (108 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (108 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_109 : ∃ x : ℕ, 0 < x ∧ x < 109 ∧ let q := 109 ^ 2 + 109 * x + x ^ 2; (109 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (109 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_110 : ∃ x : ℕ, 0 < x ∧ x < 110 ∧ let q := 110 ^ 2 + 110 * x + x ^ 2; (110 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (110 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_111 : ∃ x : ℕ, 0 < x ∧ x < 111 ∧ let q := 111 ^ 2 + 111 * x + x ^ 2; (111 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (111 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_112 : ∃ x : ℕ, 0 < x ∧ x < 112 ∧ let q := 112 ^ 2 + 112 * x + x ^ 2; (112 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (112 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_113 : ∃ x : ℕ, 0 < x ∧ x < 113 ∧ let q := 113 ^ 2 + 113 * x + x ^ 2; (113 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (113 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_114 : ∃ x : ℕ, 0 < x ∧ x < 114 ∧ let q := 114 ^ 2 + 114 * x + x ^ 2; (114 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (114 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_115 : ∃ x : ℕ, 0 < x ∧ x < 115 ∧ let q := 115 ^ 2 + 115 * x + x ^ 2; (115 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (115 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_116 : ∃ x : ℕ, 0 < x ∧ x < 116 ∧ let q := 116 ^ 2 + 116 * x + x ^ 2; (116 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (116 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_117 : ∃ x : ℕ, 0 < x ∧ x < 117 ∧ let q := 117 ^ 2 + 117 * x + x ^ 2; (117 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (117 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_118 : ∃ x : ℕ, 0 < x ∧ x < 118 ∧ let q := 118 ^ 2 + 118 * x + x ^ 2; (118 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (118 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_119 : ∃ x : ℕ, 0 < x ∧ x < 119 ∧ let q := 119 ^ 2 + 119 * x + x ^ 2; (119 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (119 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_120 : ∃ x : ℕ, 0 < x ∧ x < 120 ∧ let q := 120 ^ 2 + 120 * x + x ^ 2; (120 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (120 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_121 : ∃ x : ℕ, 0 < x ∧ x < 121 ∧ let q := 121 ^ 2 + 121 * x + x ^ 2; (121 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (121 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_122 : ∃ x : ℕ, 0 < x ∧ x < 122 ∧ let q := 122 ^ 2 + 122 * x + x ^ 2; (122 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (122 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_123 : ∃ x : ℕ, 0 < x ∧ x < 123 ∧ let q := 123 ^ 2 + 123 * x + x ^ 2; (123 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (123 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_124 : ∃ x : ℕ, 0 < x ∧ x < 124 ∧ let q := 124 ^ 2 + 124 * x + x ^ 2; (124 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (124 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_125 : ∃ x : ℕ, 0 < x ∧ x < 125 ∧ let q := 125 ^ 2 + 125 * x + x ^ 2; (125 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (125 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_126 : ∃ x : ℕ, 0 < x ∧ x < 126 ∧ let q := 126 ^ 2 + 126 * x + x ^ 2; (126 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (126 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_127 : ∃ x : ℕ, 0 < x ∧ x < 127 ∧ let q := 127 ^ 2 + 127 * x + x ^ 2; (127 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (127 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_128 : ∃ x : ℕ, 0 < x ∧ x < 128 ∧ let q := 128 ^ 2 + 128 * x + x ^ 2; (128 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (128 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_129 : ∃ x : ℕ, 0 < x ∧ x < 129 ∧ let q := 129 ^ 2 + 129 * x + x ^ 2; (129 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (129 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_130 : ∃ x : ℕ, 0 < x ∧ x < 130 ∧ let q := 130 ^ 2 + 130 * x + x ^ 2; (130 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (130 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_131 : ∃ x : ℕ, 0 < x ∧ x < 131 ∧ let q := 131 ^ 2 + 131 * x + x ^ 2; (131 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (131 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_132 : ∃ x : ℕ, 0 < x ∧ x < 132 ∧ let q := 132 ^ 2 + 132 * x + x ^ 2; (132 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (132 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_133 : ∃ x : ℕ, 0 < x ∧ x < 133 ∧ let q := 133 ^ 2 + 133 * x + x ^ 2; (133 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (133 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_134 : ∃ x : ℕ, 0 < x ∧ x < 134 ∧ let q := 134 ^ 2 + 134 * x + x ^ 2; (134 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (134 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_135 : ∃ x : ℕ, 0 < x ∧ x < 135 ∧ let q := 135 ^ 2 + 135 * x + x ^ 2; (135 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (135 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_136 : ∃ x : ℕ, 0 < x ∧ x < 136 ∧ let q := 136 ^ 2 + 136 * x + x ^ 2; (136 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (136 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_137 : ∃ x : ℕ, 0 < x ∧ x < 137 ∧ let q := 137 ^ 2 + 137 * x + x ^ 2; (137 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (137 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_138 : ∃ x : ℕ, 0 < x ∧ x < 138 ∧ let q := 138 ^ 2 + 138 * x + x ^ 2; (138 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (138 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_139 : ∃ x : ℕ, 0 < x ∧ x < 139 ∧ let q := 139 ^ 2 + 139 * x + x ^ 2; (139 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (139 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_140 : ∃ x : ℕ, 0 < x ∧ x < 140 ∧ let q := 140 ^ 2 + 140 * x + x ^ 2; (140 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (140 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_141 : ∃ x : ℕ, 0 < x ∧ x < 141 ∧ let q := 141 ^ 2 + 141 * x + x ^ 2; (141 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (141 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_142 : ∃ x : ℕ, 0 < x ∧ x < 142 ∧ let q := 142 ^ 2 + 142 * x + x ^ 2; (142 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (142 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_143 : ∃ x : ℕ, 0 < x ∧ x < 143 ∧ let q := 143 ^ 2 + 143 * x + x ^ 2; (143 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (143 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_144 : ∃ x : ℕ, 0 < x ∧ x < 144 ∧ let q := 144 ^ 2 + 144 * x + x ^ 2; (144 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (144 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_145 : ∃ x : ℕ, 0 < x ∧ x < 145 ∧ let q := 145 ^ 2 + 145 * x + x ^ 2; (145 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (145 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_146 : ∃ x : ℕ, 0 < x ∧ x < 146 ∧ let q := 146 ^ 2 + 146 * x + x ^ 2; (146 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (146 - x) ∧ Nat.Prime q) :=
  ⟨37, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_147 : ∃ x : ℕ, 0 < x ∧ x < 147 ∧ let q := 147 ^ 2 + 147 * x + x ^ 2; (147 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (147 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_148 : ∃ x : ℕ, 0 < x ∧ x < 148 ∧ let q := 148 ^ 2 + 148 * x + x ^ 2; (148 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (148 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_149 : ∃ x : ℕ, 0 < x ∧ x < 149 ∧ let q := 149 ^ 2 + 149 * x + x ^ 2; (149 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (149 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_150 : ∃ x : ℕ, 0 < x ∧ x < 150 ∧ let q := 150 ^ 2 + 150 * x + x ^ 2; (150 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (150 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_151 : ∃ x : ℕ, 0 < x ∧ x < 151 ∧ let q := 151 ^ 2 + 151 * x + x ^ 2; (151 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (151 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_152 : ∃ x : ℕ, 0 < x ∧ x < 152 ∧ let q := 152 ^ 2 + 152 * x + x ^ 2; (152 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (152 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_153 : ∃ x : ℕ, 0 < x ∧ x < 153 ∧ let q := 153 ^ 2 + 153 * x + x ^ 2; (153 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (153 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_154 : ∃ x : ℕ, 0 < x ∧ x < 154 ∧ let q := 154 ^ 2 + 154 * x + x ^ 2; (154 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (154 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_155 : ∃ x : ℕ, 0 < x ∧ x < 155 ∧ let q := 155 ^ 2 + 155 * x + x ^ 2; (155 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (155 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_156 : ∃ x : ℕ, 0 < x ∧ x < 156 ∧ let q := 156 ^ 2 + 156 * x + x ^ 2; (156 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (156 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_block_7_26 (k : ℕ) (hlo : 7 ≤ k) (hhi : k ≤ 26) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
private theorem exists_block_27_46 (k : ℕ) (hlo : 27 ≤ k) (hhi : k ≤ 46) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
private theorem exists_block_47_66 (k : ℕ) (hlo : 47 ≤ k) (hhi : k ≤ 66) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
private theorem exists_block_67_86 (k : ℕ) (hlo : 67 ≤ k) (hhi : k ≤ 86) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
private theorem exists_block_87_106 (k : ℕ) (hlo : 87 ≤ k) (hhi : k ≤ 106) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
private theorem exists_block_107_126 (k : ℕ) (hlo : 107 ≤ k) (hhi : k ≤ 126) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
private theorem exists_block_127_146 (k : ℕ) (hlo : 127 ≤ k) (hhi : k ≤ 146) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
private theorem exists_block_147_156 (k : ℕ) (hlo : 147 ≤ k) (hhi : k ≤ 156) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156

private theorem exists_of_range (k : ℕ) (hlo : 7 ≤ k) (hN : k ≤ 156) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  rcases Nat.lt_or_ge k 27 with h27 | h27
  · exact exists_block_7_26 k hlo (Nat.lt_succ_iff.mp h27)
  rcases Nat.lt_or_ge k 47 with h47 | h47
  · exact exists_block_27_46 k h27 (Nat.lt_succ_iff.mp h47)
  rcases Nat.lt_or_ge k 67 with h67 | h67
  · exact exists_block_47_66 k h47 (Nat.lt_succ_iff.mp h67)
  rcases Nat.lt_or_ge k 87 with h87 | h87
  · exact exists_block_67_86 k h67 (Nat.lt_succ_iff.mp h87)
  rcases Nat.lt_or_ge k 107 with h107 | h107
  · exact exists_block_87_106 k h87 (Nat.lt_succ_iff.mp h107)
  rcases Nat.lt_or_ge k 127 with h127 | h127
  · exact exists_block_107_126 k h107 (Nat.lt_succ_iff.mp h127)
  rcases Nat.lt_or_ge k 147 with h147 | h147
  · exact exists_block_127_146 k h127 (Nat.lt_succ_iff.mp h147)
  exact exists_block_147_156 k h147 hN

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 156 → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

def H2 : Prop :=
  ∀ k : ℕ, 156 < k → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k hk hN

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 156 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a276825_R1_H2_R1_H1_R1
