import OMAReductions.R_oeis_a343460_R1_H2_R1
import Mathlib

/-
  Every n with 50000 < n ≤ 50150 satisfies the leftover claim H2 of oeis-a343460.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 50150.
-/

namespace OMA.R_oeis_a343460_R1_H2_R1_H2_R1

private theorem exists_50001 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50001 ∧ let q := 24 * (50001 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 22, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50001 - (2 ^ 6 + 22 ^ 3 + 2 ^ 2)) + 1 = 971 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50002 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50002 ∧ let q := 24 * (50002 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 27, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50002 - (0 ^ 6 + 27 ^ 3 + 2 ^ 1)) + 1 = 853 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50003 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50003 ∧ let q := 24 * (50003 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 27, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50003 - (1 ^ 6 + 27 ^ 3 + 2 ^ 1)) + 1 = 853 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50004 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50004 ∧ let q := 24 * (50004 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 30, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50004 - (0 ^ 6 + 30 ^ 3 + 2 ^ 1)) + 1 = 743 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50005 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50005 ∧ let q := 24 * (50005 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 30, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50005 - (1 ^ 6 + 30 ^ 3 + 2 ^ 1)) + 1 = 743 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50006 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50006 ∧ let q := 24 * (50006 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 30, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50006 - (0 ^ 6 + 30 ^ 3 + 2 ^ 2)) + 1 = 743 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50007 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50007 ∧ let q := 24 * (50007 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 30, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50007 - (1 ^ 6 + 30 ^ 3 + 2 ^ 2)) + 1 = 743 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50008 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50008 ∧ let q := 24 * (50008 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 27, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50008 - (0 ^ 6 + 27 ^ 3 + 2 ^ 3)) + 1 = 853 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50009 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50009 ∧ let q := 24 * (50009 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 27, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50009 - (1 ^ 6 + 27 ^ 3 + 2 ^ 3)) + 1 = 853 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50010 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50010 ∧ let q := 24 * (50010 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 13, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50010 - (3 ^ 6 + 13 ^ 3 + 2 ^ 1)) + 1 = 1063 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50011 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50011 ∧ let q := 24 * (50011 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 23, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50011 - (0 ^ 6 + 23 ^ 3 + 2 ^ 1)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50012 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50012 ∧ let q := 24 * (50012 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 23, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50012 - (1 ^ 6 + 23 ^ 3 + 2 ^ 1)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50013 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50013 ∧ let q := 24 * (50013 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 23, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50013 - (0 ^ 6 + 23 ^ 3 + 2 ^ 2)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50014 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50014 ∧ let q := 24 * (50014 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 23, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50014 - (1 ^ 6 + 23 ^ 3 + 2 ^ 2)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50015 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50015 ∧ let q := 24 * (50015 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 35, 5, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50015 - (1 ^ 6 + 35 ^ 3 + 2 ^ 5)) + 1 = 413 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50016 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50016 ∧ let q := 24 * (50016 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 7, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50016 - (6 ^ 6 + 7 ^ 3 + 2 ^ 1)) + 1 = 269 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50017 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50017 ∧ let q := 24 * (50017 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 29, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50017 - (3 ^ 6 + 29 ^ 3 + 2 ^ 1)) + 1 = 773 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50018 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50018 ∧ let q := 24 * (50018 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 21, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50018 - (0 ^ 6 + 21 ^ 3 + 2 ^ 1)) + 1 = 989 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50019 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50019 ∧ let q := 24 * (50019 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 21, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50019 - (1 ^ 6 + 21 ^ 3 + 2 ^ 1)) + 1 = 989 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50020 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50020 ∧ let q := 24 * (50020 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 21, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50020 - (0 ^ 6 + 21 ^ 3 + 2 ^ 2)) + 1 = 989 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50021 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50021 ∧ let q := 24 * (50021 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 21, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50021 - (1 ^ 6 + 21 ^ 3 + 2 ^ 2)) + 1 = 989 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50022 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50022 ∧ let q := 24 * (50022 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 3, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50022 - (6 ^ 6 + 3 ^ 3 + 2 ^ 1)) + 1 = 283 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50023 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50023 ∧ let q := 24 * (50023 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 11, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50023 - (0 ^ 6 + 11 ^ 3 + 2 ^ 1)) + 1 = 1081 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50024 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50024 ∧ let q := 24 * (50024 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 11, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50024 - (1 ^ 6 + 11 ^ 3 + 2 ^ 1)) + 1 = 1081 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50025 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50025 ∧ let q := 24 * (50025 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 6, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50025 - (6 ^ 6 + 6 ^ 3 + 2 ^ 1)) + 1 = 275 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50026 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50026 ∧ let q := 24 * (50026 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 22, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50026 - (5 ^ 6 + 22 ^ 3 + 2 ^ 1)) + 1 = 755 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50027 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50027 ∧ let q := 24 * (50027 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 9, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50027 - (2 ^ 6 + 9 ^ 3 + 2 ^ 1)) + 1 = 1087 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50028 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50028 ∧ let q := 24 * (50028 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 22, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50028 - (5 ^ 6 + 22 ^ 3 + 2 ^ 2)) + 1 = 755 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50029 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50029 ∧ let q := 24 * (50029 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 5, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50029 - (5 ^ 6 + 5 ^ 3 + 2 ^ 1)) + 1 = 907 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50030 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50030 ∧ let q := 24 * (50030 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 11, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50030 - (1 ^ 6 + 11 ^ 3 + 2 ^ 3)) + 1 = 1081 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50031 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50031 ∧ let q := 24 * (50031 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 25, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50031 - (3 ^ 6 + 25 ^ 3 + 2 ^ 1)) + 1 = 899 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50032 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50032 ∧ let q := 24 * (50032 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 22, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50032 - (5 ^ 6 + 22 ^ 3 + 2 ^ 3)) + 1 = 755 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50033 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50033 ∧ let q := 24 * (50033 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 35, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50033 - (4 ^ 6 + 35 ^ 3 + 2 ^ 1)) + 1 = 271 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50034 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50034 ∧ let q := 24 * (50034 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 11, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50034 - (3 ^ 6 + 11 ^ 3 + 2 ^ 1)) + 1 = 1073 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50035 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50035 ∧ let q := 24 * (50035 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 31, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50035 - (0 ^ 6 + 31 ^ 3 + 2 ^ 1)) + 1 = 697 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50036 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50036 ∧ let q := 24 * (50036 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 31, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50036 - (1 ^ 6 + 31 ^ 3 + 2 ^ 1)) + 1 = 697 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50037 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50037 ∧ let q := 24 * (50037 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 31, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50037 - (0 ^ 6 + 31 ^ 3 + 2 ^ 2)) + 1 = 697 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50038 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50038 ∧ let q := 24 * (50038 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 10, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50038 - (6 ^ 6 + 10 ^ 3 + 2 ^ 1)) + 1 = 239 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50039 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50039 ∧ let q := 24 * (50039 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 28, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50039 - (0 ^ 6 + 28 ^ 3 + 2 ^ 1)) + 1 = 821 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50040 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50040 ∧ let q := 24 * (50040 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 28, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50040 - (1 ^ 6 + 28 ^ 3 + 2 ^ 1)) + 1 = 821 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50041 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50041 ∧ let q := 24 * (50041 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 28, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50041 - (0 ^ 6 + 28 ^ 3 + 2 ^ 2)) + 1 = 821 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50042 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50042 ∧ let q := 24 * (50042 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 28, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50042 - (1 ^ 6 + 28 ^ 3 + 2 ^ 2)) + 1 = 821 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50043 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50043 ∧ let q := 24 * (50043 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 24, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50043 - (5 ^ 6 + 24 ^ 3 + 2 ^ 1)) + 1 = 703 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50044 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50044 ∧ let q := 24 * (50044 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 10, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50044 - (6 ^ 6 + 10 ^ 3 + 2 ^ 3)) + 1 = 239 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50045 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50045 ∧ let q := 24 * (50045 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 32, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50045 - (5 ^ 6 + 32 ^ 3 + 2 ^ 1)) + 1 = 199 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50046 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50046 ∧ let q := 24 * (50046 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 28, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50046 - (5 ^ 6 + 28 ^ 3 + 2 ^ 1)) + 1 = 547 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50047 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50047 ∧ let q := 24 * (50047 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 32, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50047 - (5 ^ 6 + 32 ^ 3 + 2 ^ 2)) + 1 = 199 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50048 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50048 ∧ let q := 24 * (50048 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 35, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50048 - (2 ^ 6 + 35 ^ 3 + 2 ^ 1)) + 1 = 413 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50049 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50049 ∧ let q := 24 * (50049 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 24, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50049 - (5 ^ 6 + 24 ^ 3 + 2 ^ 3)) + 1 = 703 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50050 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50050 ∧ let q := 24 * (50050 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 35, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50050 - (2 ^ 6 + 35 ^ 3 + 2 ^ 2)) + 1 = 413 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50051 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50051 ∧ let q := 24 * (50051 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 32, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50051 - (5 ^ 6 + 32 ^ 3 + 2 ^ 3)) + 1 = 199 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50052 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50052 ∧ let q := 24 * (50052 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 24, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50052 - (3 ^ 6 + 24 ^ 3 + 2 ^ 1)) + 1 = 923 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50053 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50053 ∧ let q := 24 * (50053 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 10, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50053 - (0 ^ 6 + 10 ^ 3 + 2 ^ 1)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50054 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50054 ∧ let q := 24 * (50054 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 10, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50054 - (1 ^ 6 + 10 ^ 3 + 2 ^ 1)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50055 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50055 ∧ let q := 24 * (50055 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 15, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50055 - (6 ^ 6 + 15 ^ 3 + 2 ^ 1)) + 1 = 23 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50056 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50056 ∧ let q := 24 * (50056 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 10, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50056 - (1 ^ 6 + 10 ^ 3 + 2 ^ 2)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50057 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50057 ∧ let q := 24 * (50057 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 15, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50057 - (6 ^ 6 + 15 ^ 3 + 2 ^ 2)) + 1 = 23 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50058 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50058 ∧ let q := 24 * (50058 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 24, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50058 - (3 ^ 6 + 24 ^ 3 + 2 ^ 3)) + 1 = 923 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50059 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50059 ∧ let q := 24 * (50059 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 6, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50059 - (2 ^ 6 + 6 ^ 3 + 2 ^ 1)) + 1 = 1093 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50060 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50060 ∧ let q := 24 * (50060 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 10, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50060 - (1 ^ 6 + 10 ^ 3 + 2 ^ 3)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50061 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50061 ∧ let q := 24 * (50061 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 32, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50061 - (2 ^ 6 + 32 ^ 3 + 2 ^ 1)) + 1 = 643 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50062 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50062 ∧ let q := 24 * (50062 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 35, 4, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50062 - (2 ^ 6 + 35 ^ 3 + 2 ^ 4)) + 1 = 413 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50063 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50063 ∧ let q := 24 * (50063 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 32, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50063 - (2 ^ 6 + 32 ^ 3 + 2 ^ 2)) + 1 = 643 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50064 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50064 ∧ let q := 24 * (50064 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 11, 5, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50064 - (3 ^ 6 + 11 ^ 3 + 2 ^ 5)) + 1 = 1073 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50065 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50065 ∧ let q := 24 * (50065 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 26, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50065 - (0 ^ 6 + 26 ^ 3 + 2 ^ 1)) + 1 = 883 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50066 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50066 ∧ let q := 24 * (50066 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 26, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50066 - (1 ^ 6 + 26 ^ 3 + 2 ^ 1)) + 1 = 883 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50067 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50067 ∧ let q := 24 * (50067 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 29, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50067 - (0 ^ 6 + 29 ^ 3 + 2 ^ 1)) + 1 = 785 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50068 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50068 ∧ let q := 24 * (50068 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 29, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50068 - (1 ^ 6 + 29 ^ 3 + 2 ^ 1)) + 1 = 785 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50069 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50069 ∧ let q := 24 * (50069 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 29, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50069 - (0 ^ 6 + 29 ^ 3 + 2 ^ 2)) + 1 = 785 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50070 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50070 ∧ let q := 24 * (50070 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 29, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50070 - (1 ^ 6 + 29 ^ 3 + 2 ^ 2)) + 1 = 785 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50071 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50071 ∧ let q := 24 * (50071 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 13, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50071 - (4 ^ 6 + 13 ^ 3 + 2 ^ 1)) + 1 = 1025 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50072 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50072 ∧ let q := 24 * (50072 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 26, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50072 - (1 ^ 6 + 26 ^ 3 + 2 ^ 3)) + 1 = 883 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50073 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50073 ∧ let q := 24 * (50073 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 31, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50073 - (3 ^ 6 + 31 ^ 3 + 2 ^ 1)) + 1 = 685 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50074 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50074 ∧ let q := 24 * (50074 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 12, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50074 - (3 ^ 6 + 12 ^ 3 + 2 ^ 1)) + 1 = 1069 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50075 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50075 ∧ let q := 24 * (50075 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 23, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50075 - (2 ^ 6 + 23 ^ 3 + 2 ^ 1)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50076 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50076 ∧ let q := 24 * (50076 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 12, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50076 - (3 ^ 6 + 12 ^ 3 + 2 ^ 2)) + 1 = 1069 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50077 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50077 ∧ let q := 24 * (50077 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 23, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50077 - (2 ^ 6 + 23 ^ 3 + 2 ^ 2)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50078 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50078 ∧ let q := 24 * (50078 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 10, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50078 - (4 ^ 6 + 10 ^ 3 + 2 ^ 1)) + 1 = 1039 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50079 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50079 ∧ let q := 24 * (50079 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 31, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50079 - (3 ^ 6 + 31 ^ 3 + 2 ^ 3)) + 1 = 685 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50080 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50080 ∧ let q := 24 * (50080 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 34, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50080 - (3 ^ 6 + 34 ^ 3 + 2 ^ 1)) + 1 = 491 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50081 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50081 ∧ let q := 24 * (50081 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 23, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50081 - (2 ^ 6 + 23 ^ 3 + 2 ^ 3)) + 1 = 953 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50082 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50082 ∧ let q := 24 * (50082 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 21, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50082 - (2 ^ 6 + 21 ^ 3 + 2 ^ 1)) + 1 = 989 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50083 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50083 ∧ let q := 24 * (50083 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 10, 5, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50083 - (0 ^ 6 + 10 ^ 3 + 2 ^ 5)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50084 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50084 ∧ let q := 24 * (50084 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 15, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50084 - (6 ^ 6 + 15 ^ 3 + 2 ^ 1)) + 1 = 35 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50085 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50085 ∧ let q := 24 * (50085 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 13, 4, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50085 - (4 ^ 6 + 13 ^ 3 + 2 ^ 4)) + 1 = 1025 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50086 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50086 ∧ let q := 24 * (50086 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 15, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50086 - (6 ^ 6 + 15 ^ 3 + 2 ^ 2)) + 1 = 35 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50087 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50087 ∧ let q := 24 * (50087 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 11, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50087 - (2 ^ 6 + 11 ^ 3 + 2 ^ 1)) + 1 = 1081 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50088 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50088 ∧ let q := 24 * (50088 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 5, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50088 - (3 ^ 6 + 5 ^ 3 + 2 ^ 1)) + 1 = 1087 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50089 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50089 ∧ let q := 24 * (50089 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 32, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50089 - (3 ^ 6 + 32 ^ 3 + 2 ^ 1)) + 1 = 631 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50090 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50090 ∧ let q := 24 * (50090 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 36, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50090 - (0 ^ 6 + 36 ^ 3 + 2 ^ 1)) + 1 = 287 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50091 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50091 ∧ let q := 24 * (50091 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 36, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50091 - (1 ^ 6 + 36 ^ 3 + 2 ^ 1)) + 1 = 287 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50092 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50092 ∧ let q := 24 * (50092 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 36, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50092 - (0 ^ 6 + 36 ^ 3 + 2 ^ 2)) + 1 = 287 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50093 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50093 ∧ let q := 24 * (50093 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 36, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50093 - (1 ^ 6 + 36 ^ 3 + 2 ^ 2)) + 1 = 287 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50094 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50094 ∧ let q := 24 * (50094 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 18, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50094 - (5 ^ 6 + 18 ^ 3 + 2 ^ 1)) + 1 = 829 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50095 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50095 ∧ let q := 24 * (50095 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 32, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50095 - (3 ^ 6 + 32 ^ 3 + 2 ^ 3)) + 1 = 631 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50096 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50096 ∧ let q := 24 * (50096 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 7, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50096 - (5 ^ 6 + 7 ^ 3 + 2 ^ 1)) + 1 = 905 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50097 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50097 ∧ let q := 24 * (50097 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 22, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50097 - (0 ^ 6 + 22 ^ 3 + 2 ^ 1)) + 1 = 973 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50098 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50098 ∧ let q := 24 * (50098 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 22, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50098 - (1 ^ 6 + 22 ^ 3 + 2 ^ 1)) + 1 = 973 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50099 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50099 ∧ let q := 24 * (50099 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 31, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50099 - (2 ^ 6 + 31 ^ 3 + 2 ^ 1)) + 1 = 697 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50100 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50100 ∧ let q := 24 * (50100 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 22, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50100 - (1 ^ 6 + 22 ^ 3 + 2 ^ 2)) + 1 = 973 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50101 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50101 ∧ let q := 24 * (50101 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 33, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50101 - (0 ^ 6 + 33 ^ 3 + 2 ^ 1)) + 1 = 583 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50102 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50102 ∧ let q := 24 * (50102 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 33, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50102 - (1 ^ 6 + 33 ^ 3 + 2 ^ 1)) + 1 = 583 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50103 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50103 ∧ let q := 24 * (50103 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 28, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50103 - (2 ^ 6 + 28 ^ 3 + 2 ^ 1)) + 1 = 821 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50104 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50104 ∧ let q := 24 * (50104 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 33, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50104 - (1 ^ 6 + 33 ^ 3 + 2 ^ 2)) + 1 = 583 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50105 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50105 ∧ let q := 24 * (50105 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 28, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50105 - (2 ^ 6 + 28 ^ 3 + 2 ^ 2)) + 1 = 821 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50106 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50106 ∧ let q := 24 * (50106 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 17, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50106 - (3 ^ 6 + 17 ^ 3 + 2 ^ 1)) + 1 = 1033 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50107 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50107 ∧ let q := 24 * (50107 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 35, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50107 - (3 ^ 6 + 35 ^ 3 + 2 ^ 1)) + 1 = 395 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50108 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50108 ∧ let q := 24 * (50108 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 17, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50108 - (3 ^ 6 + 17 ^ 3 + 2 ^ 2)) + 1 = 1033 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50109 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50109 ∧ let q := 24 * (50109 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 8, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50109 - (0 ^ 6 + 8 ^ 3 + 2 ^ 1)) + 1 = 1091 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50110 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50110 ∧ let q := 24 * (50110 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 8, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50110 - (1 ^ 6 + 8 ^ 3 + 2 ^ 1)) + 1 = 1091 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50111 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50111 ∧ let q := 24 * (50111 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 8, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50111 - (4 ^ 6 + 8 ^ 3 + 2 ^ 1)) + 1 = 1045 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50112 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50112 ∧ let q := 24 * (50112 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 32, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50112 - (5 ^ 6 + 32 ^ 3 + 2 ^ 1)) + 1 = 203 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50113 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50113 ∧ let q := 24 * (50113 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 8, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50113 - (4 ^ 6 + 8 ^ 3 + 2 ^ 2)) + 1 = 1045 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50114 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50114 ∧ let q := 24 * (50114 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 32, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50114 - (5 ^ 6 + 32 ^ 3 + 2 ^ 2)) + 1 = 203 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50115 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50115 ∧ let q := 24 * (50115 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 8, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50115 - (0 ^ 6 + 8 ^ 3 + 2 ^ 3)) + 1 = 1091 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50116 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50116 ∧ let q := 24 * (50116 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 12, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50116 - (4 ^ 6 + 12 ^ 3 + 2 ^ 1)) + 1 = 1031 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50117 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50117 ∧ let q := 24 * (50117 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 10, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50117 - (2 ^ 6 + 10 ^ 3 + 2 ^ 1)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50118 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50118 ∧ let q := 24 * (50118 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 30, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50118 - (3 ^ 6 + 30 ^ 3 + 2 ^ 1)) + 1 = 733 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50119 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50119 ∧ let q := 24 * (50119 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 10, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50119 - (2 ^ 6 + 10 ^ 3 + 2 ^ 2)) + 1 = 1085 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50120 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50120 ∧ let q := 24 * (50120 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 6, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50120 - (5 ^ 6 + 6 ^ 3 + 2 ^ 1)) + 1 = 907 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50121 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50121 ∧ let q := 24 * (50121 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 35, 4, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50121 - (3 ^ 6 + 35 ^ 3 + 2 ^ 4)) + 1 = 395 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50122 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50122 ∧ let q := 24 * (50122 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 7, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50122 - (0 ^ 6 + 7 ^ 3 + 2 ^ 1)) + 1 = 1093 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50123 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50123 ∧ let q := 24 * (50123 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 16, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50123 - (0 ^ 6 + 16 ^ 3 + 2 ^ 1)) + 1 = 1051 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50124 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50124 ∧ let q := 24 * (50124 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 18, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50124 - (0 ^ 6 + 18 ^ 3 + 2 ^ 1)) + 1 = 1031 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50125 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50125 ∧ let q := 24 * (50125 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 18, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50125 - (1 ^ 6 + 18 ^ 3 + 2 ^ 1)) + 1 = 1031 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50126 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50126 ∧ let q := 24 * (50126 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 19, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50126 - (0 ^ 6 + 19 ^ 3 + 2 ^ 1)) + 1 = 1019 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50127 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50127 ∧ let q := 24 * (50127 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 19, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50127 - (1 ^ 6 + 19 ^ 3 + 2 ^ 1)) + 1 = 1019 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50128 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50128 ∧ let q := 24 * (50128 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 30, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50128 - (0 ^ 6 + 30 ^ 3 + 2 ^ 1)) + 1 = 745 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50129 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50129 ∧ let q := 24 * (50129 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 30, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50129 - (1 ^ 6 + 30 ^ 3 + 2 ^ 1)) + 1 = 745 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50130 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50130 ∧ let q := 24 * (50130 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 30, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50130 - (0 ^ 6 + 30 ^ 3 + 2 ^ 2)) + 1 = 745 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50131 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50131 ∧ let q := 24 * (50131 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨2, 29, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50131 - (2 ^ 6 + 29 ^ 3 + 2 ^ 1)) + 1 = 785 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50132 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50132 ∧ let q := 24 * (50132 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 19, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50132 - (0 ^ 6 + 19 ^ 3 + 2 ^ 3)) + 1 = 1019 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50133 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50133 ∧ let q := 24 * (50133 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 15, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50133 - (6 ^ 6 + 15 ^ 3 + 2 ^ 1)) + 1 = 49 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50134 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50134 ∧ let q := 24 * (50134 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 30, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50134 - (0 ^ 6 + 30 ^ 3 + 2 ^ 3)) + 1 = 745 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50135 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50135 ∧ let q := 24 * (50135 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 15, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50135 - (6 ^ 6 + 15 ^ 3 + 2 ^ 2)) + 1 = 49 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50136 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50136 ∧ let q := 24 * (50136 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 11, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50136 - (6 ^ 6 + 11 ^ 3 + 2 ^ 1)) + 1 = 227 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50137 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50137 ∧ let q := 24 * (50137 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 12, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50137 - (5 ^ 6 + 12 ^ 3 + 2 ^ 1)) + 1 = 887 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50138 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50138 ∧ let q := 24 * (50138 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 36, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50138 - (0 ^ 6 + 36 ^ 3 + 2 ^ 1)) + 1 = 289 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50139 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50139 ∧ let q := 24 * (50139 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 36, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50139 - (1 ^ 6 + 36 ^ 3 + 2 ^ 1)) + 1 = 289 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50140 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50140 ∧ let q := 24 * (50140 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 36, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50140 - (0 ^ 6 + 36 ^ 3 + 2 ^ 2)) + 1 = 289 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50141 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50141 ∧ let q := 24 * (50141 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 36, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50141 - (1 ^ 6 + 36 ^ 3 + 2 ^ 2)) + 1 = 289 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50142 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50142 ∧ let q := 24 * (50142 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨6, 11, 3, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50142 - (6 ^ 6 + 11 ^ 3 + 2 ^ 3)) + 1 = 227 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50143 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50143 ∧ let q := 24 * (50143 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨5, 29, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50143 - (5 ^ 6 + 29 ^ 3 + 2 ^ 1)) + 1 = 493 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50144 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50144 ∧ let q := 24 * (50144 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 0, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50144 - (0 ^ 6 + 0 ^ 3 + 2 ^ 1)) + 1 = 1097 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50145 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50145 ∧ let q := 24 * (50145 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨0, 1, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50145 - (0 ^ 6 + 1 ^ 3 + 2 ^ 1)) + 1 = 1097 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50146 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50146 ∧ let q := 24 * (50146 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨1, 1, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50146 - (1 ^ 6 + 1 ^ 3 + 2 ^ 1)) + 1 = 1097 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50147 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50147 ∧ let q := 24 * (50147 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 29, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50147 - (4 ^ 6 + 29 ^ 3 + 2 ^ 1)) + 1 = 721 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50148 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50148 ∧ let q := 24 * (50148 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 20, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50148 - (3 ^ 6 + 20 ^ 3 + 2 ^ 1)) + 1 = 997 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50149 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50149 ∧ let q := 24 * (50149 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨4, 29, 2, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50149 - (4 ^ 6 + 29 ^ 3 + 2 ^ 2)) + 1 = 721 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_50150 :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ 50150 ∧ let q := 24 * (50150 - s) + 1; q.sqrt ^ 2 = q := by
  refine ⟨3, 9, 1, by norm_num, by norm_num, ?_⟩
  have hq : 24 * (50150 - (3 ^ 6 + 9 ^ 3 + 2 ^ 1)) + 1 = 1081 ^ 2 := by decide
  dsimp only
  rw [hq, Nat.sqrt_eq' _]
private theorem exists_block_50001_50020 (n : ℕ) (hlo : 50001 ≤ n) (hhi : n ≤ 50020) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50001
  · exact exists_50002
  · exact exists_50003
  · exact exists_50004
  · exact exists_50005
  · exact exists_50006
  · exact exists_50007
  · exact exists_50008
  · exact exists_50009
  · exact exists_50010
  · exact exists_50011
  · exact exists_50012
  · exact exists_50013
  · exact exists_50014
  · exact exists_50015
  · exact exists_50016
  · exact exists_50017
  · exact exists_50018
  · exact exists_50019
  · exact exists_50020
private theorem exists_block_50021_50040 (n : ℕ) (hlo : 50021 ≤ n) (hhi : n ≤ 50040) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50021
  · exact exists_50022
  · exact exists_50023
  · exact exists_50024
  · exact exists_50025
  · exact exists_50026
  · exact exists_50027
  · exact exists_50028
  · exact exists_50029
  · exact exists_50030
  · exact exists_50031
  · exact exists_50032
  · exact exists_50033
  · exact exists_50034
  · exact exists_50035
  · exact exists_50036
  · exact exists_50037
  · exact exists_50038
  · exact exists_50039
  · exact exists_50040
private theorem exists_block_50041_50060 (n : ℕ) (hlo : 50041 ≤ n) (hhi : n ≤ 50060) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50041
  · exact exists_50042
  · exact exists_50043
  · exact exists_50044
  · exact exists_50045
  · exact exists_50046
  · exact exists_50047
  · exact exists_50048
  · exact exists_50049
  · exact exists_50050
  · exact exists_50051
  · exact exists_50052
  · exact exists_50053
  · exact exists_50054
  · exact exists_50055
  · exact exists_50056
  · exact exists_50057
  · exact exists_50058
  · exact exists_50059
  · exact exists_50060
private theorem exists_block_50061_50080 (n : ℕ) (hlo : 50061 ≤ n) (hhi : n ≤ 50080) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50061
  · exact exists_50062
  · exact exists_50063
  · exact exists_50064
  · exact exists_50065
  · exact exists_50066
  · exact exists_50067
  · exact exists_50068
  · exact exists_50069
  · exact exists_50070
  · exact exists_50071
  · exact exists_50072
  · exact exists_50073
  · exact exists_50074
  · exact exists_50075
  · exact exists_50076
  · exact exists_50077
  · exact exists_50078
  · exact exists_50079
  · exact exists_50080
private theorem exists_block_50081_50100 (n : ℕ) (hlo : 50081 ≤ n) (hhi : n ≤ 50100) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50081
  · exact exists_50082
  · exact exists_50083
  · exact exists_50084
  · exact exists_50085
  · exact exists_50086
  · exact exists_50087
  · exact exists_50088
  · exact exists_50089
  · exact exists_50090
  · exact exists_50091
  · exact exists_50092
  · exact exists_50093
  · exact exists_50094
  · exact exists_50095
  · exact exists_50096
  · exact exists_50097
  · exact exists_50098
  · exact exists_50099
  · exact exists_50100
private theorem exists_block_50101_50120 (n : ℕ) (hlo : 50101 ≤ n) (hhi : n ≤ 50120) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50101
  · exact exists_50102
  · exact exists_50103
  · exact exists_50104
  · exact exists_50105
  · exact exists_50106
  · exact exists_50107
  · exact exists_50108
  · exact exists_50109
  · exact exists_50110
  · exact exists_50111
  · exact exists_50112
  · exact exists_50113
  · exact exists_50114
  · exact exists_50115
  · exact exists_50116
  · exact exists_50117
  · exact exists_50118
  · exact exists_50119
  · exact exists_50120
private theorem exists_block_50121_50140 (n : ℕ) (hlo : 50121 ≤ n) (hhi : n ≤ 50140) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50121
  · exact exists_50122
  · exact exists_50123
  · exact exists_50124
  · exact exists_50125
  · exact exists_50126
  · exact exists_50127
  · exact exists_50128
  · exact exists_50129
  · exact exists_50130
  · exact exists_50131
  · exact exists_50132
  · exact exists_50133
  · exact exists_50134
  · exact exists_50135
  · exact exists_50136
  · exact exists_50137
  · exact exists_50138
  · exact exists_50139
  · exact exists_50140
private theorem exists_block_50141_50150 (n : ℕ) (hlo : 50141 ≤ n) (hhi : n ≤ 50150) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  interval_cases n
  · exact exists_50141
  · exact exists_50142
  · exact exists_50143
  · exact exists_50144
  · exact exists_50145
  · exact exists_50146
  · exact exists_50147
  · exact exists_50148
  · exact exists_50149
  · exact exists_50150

private theorem exists_of_range (n : ℕ) (hn : 50000 < n) (hN : n ≤ 50150) :
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q := by
  rcases Nat.lt_or_ge n 50021 with h50021 | h50021
  · exact exists_block_50001_50020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h50021)
  rcases Nat.lt_or_ge n 50041 with h50041 | h50041
  · exact exists_block_50021_50040 n h50021 (Nat.lt_succ_iff.mp h50041)
  rcases Nat.lt_or_ge n 50061 with h50061 | h50061
  · exact exists_block_50041_50060 n h50041 (Nat.lt_succ_iff.mp h50061)
  rcases Nat.lt_or_ge n 50081 with h50081 | h50081
  · exact exists_block_50061_50080 n h50061 (Nat.lt_succ_iff.mp h50081)
  rcases Nat.lt_or_ge n 50101 with h50101 | h50101
  · exact exists_block_50081_50100 n h50081 (Nat.lt_succ_iff.mp h50101)
  rcases Nat.lt_or_ge n 50121 with h50121 | h50121
  · exact exists_block_50101_50120 n h50101 (Nat.lt_succ_iff.mp h50121)
  rcases Nat.lt_or_ge n 50141 with h50141 | h50141
  · exact exists_block_50121_50140 n h50121 (Nat.lt_succ_iff.mp h50141)
  exact exists_block_50141_50150 n h50141 hN

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 50150 →
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q

def H2 : Prop :=
  ∀ n : ℕ, 50150 < n →
    ∃ x y k : ℕ, 0 < k ∧
    let s := x ^ 6 + y ^ 3 + 2 ^ k
    s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a343460_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 50150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a343460_R1_H2_R1_H2_R1
