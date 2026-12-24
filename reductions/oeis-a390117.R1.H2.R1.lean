import OMAReductions.R_oeis_a390117_R1
import Mathlib

/-
  Every n with 1 ≤ n ≤ 150: unless n ∈ {1, 13, 118}, some 0 < k with k^2 ≤ n has 2kn - 1 prime.
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a390117_R1_H2_R1

private theorem exists_1 (hA : 1 ≠ 1) (h13 : 1 ≠ 13) (h118 : 1 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 1 ∧ (2 * k * 1 - 1).Prime :=
  absurd hA (by decide)
private theorem exists_2 (hA : 2 ≠ 1) (h13 : 2 ≠ 13) (h118 : 2 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 2 ∧ (2 * k * 2 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hA : 3 ≠ 1) (h13 : 3 ≠ 13) (h118 : 3 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 3 ∧ (2 * k * 3 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hA : 4 ≠ 1) (h13 : 4 ≠ 13) (h118 : 4 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 4 ∧ (2 * k * 4 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hA : 5 ≠ 1) (h13 : 5 ≠ 13) (h118 : 5 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 5 ∧ (2 * k * 5 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hA : 6 ≠ 1) (h13 : 6 ≠ 13) (h118 : 6 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 6 ∧ (2 * k * 6 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hA : 7 ≠ 1) (h13 : 7 ≠ 13) (h118 : 7 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 7 ∧ (2 * k * 7 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hA : 8 ≠ 1) (h13 : 8 ≠ 13) (h118 : 8 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 8 ∧ (2 * k * 8 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hA : 9 ≠ 1) (h13 : 9 ≠ 13) (h118 : 9 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 9 ∧ (2 * k * 9 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hA : 10 ≠ 1) (h13 : 10 ≠ 13) (h118 : 10 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 10 ∧ (2 * k * 10 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hA : 11 ≠ 1) (h13 : 11 ≠ 13) (h118 : 11 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 11 ∧ (2 * k * 11 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hA : 12 ≠ 1) (h13 : 12 ≠ 13) (h118 : 12 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 12 ∧ (2 * k * 12 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hA : 13 ≠ 1) (h13 : 13 ≠ 13) (h118 : 13 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 13 ∧ (2 * k * 13 - 1).Prime :=
  absurd h13 (by decide)
private theorem exists_14 (hA : 14 ≠ 1) (h13 : 14 ≠ 13) (h118 : 14 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 14 ∧ (2 * k * 14 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hA : 15 ≠ 1) (h13 : 15 ≠ 13) (h118 : 15 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 15 ∧ (2 * k * 15 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hA : 16 ≠ 1) (h13 : 16 ≠ 13) (h118 : 16 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 16 ∧ (2 * k * 16 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hA : 17 ≠ 1) (h13 : 17 ≠ 13) (h118 : 17 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 17 ∧ (2 * k * 17 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hA : 18 ≠ 1) (h13 : 18 ≠ 13) (h118 : 18 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 18 ∧ (2 * k * 18 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hA : 19 ≠ 1) (h13 : 19 ≠ 13) (h118 : 19 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 19 ∧ (2 * k * 19 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hA : 20 ≠ 1) (h13 : 20 ≠ 13) (h118 : 20 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 20 ∧ (2 * k * 20 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hA : 21 ≠ 1) (h13 : 21 ≠ 13) (h118 : 21 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 21 ∧ (2 * k * 21 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hA : 22 ≠ 1) (h13 : 22 ≠ 13) (h118 : 22 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 22 ∧ (2 * k * 22 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hA : 23 ≠ 1) (h13 : 23 ≠ 13) (h118 : 23 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 23 ∧ (2 * k * 23 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hA : 24 ≠ 1) (h13 : 24 ≠ 13) (h118 : 24 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 24 ∧ (2 * k * 24 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hA : 25 ≠ 1) (h13 : 25 ≠ 13) (h118 : 25 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 25 ∧ (2 * k * 25 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hA : 26 ≠ 1) (h13 : 26 ≠ 13) (h118 : 26 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 26 ∧ (2 * k * 26 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hA : 27 ≠ 1) (h13 : 27 ≠ 13) (h118 : 27 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 27 ∧ (2 * k * 27 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hA : 28 ≠ 1) (h13 : 28 ≠ 13) (h118 : 28 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 28 ∧ (2 * k * 28 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hA : 29 ≠ 1) (h13 : 29 ≠ 13) (h118 : 29 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 29 ∧ (2 * k * 29 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hA : 30 ≠ 1) (h13 : 30 ≠ 13) (h118 : 30 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 30 ∧ (2 * k * 30 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hA : 31 ≠ 1) (h13 : 31 ≠ 13) (h118 : 31 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 31 ∧ (2 * k * 31 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hA : 32 ≠ 1) (h13 : 32 ≠ 13) (h118 : 32 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 32 ∧ (2 * k * 32 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hA : 33 ≠ 1) (h13 : 33 ≠ 13) (h118 : 33 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 33 ∧ (2 * k * 33 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hA : 34 ≠ 1) (h13 : 34 ≠ 13) (h118 : 34 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 34 ∧ (2 * k * 34 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hA : 35 ≠ 1) (h13 : 35 ≠ 13) (h118 : 35 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 35 ∧ (2 * k * 35 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hA : 36 ≠ 1) (h13 : 36 ≠ 13) (h118 : 36 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 36 ∧ (2 * k * 36 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hA : 37 ≠ 1) (h13 : 37 ≠ 13) (h118 : 37 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 37 ∧ (2 * k * 37 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hA : 38 ≠ 1) (h13 : 38 ≠ 13) (h118 : 38 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 38 ∧ (2 * k * 38 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hA : 39 ≠ 1) (h13 : 39 ≠ 13) (h118 : 39 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 39 ∧ (2 * k * 39 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hA : 40 ≠ 1) (h13 : 40 ≠ 13) (h118 : 40 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 40 ∧ (2 * k * 40 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hA : 41 ≠ 1) (h13 : 41 ≠ 13) (h118 : 41 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 41 ∧ (2 * k * 41 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hA : 42 ≠ 1) (h13 : 42 ≠ 13) (h118 : 42 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 42 ∧ (2 * k * 42 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hA : 43 ≠ 1) (h13 : 43 ≠ 13) (h118 : 43 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 43 ∧ (2 * k * 43 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hA : 44 ≠ 1) (h13 : 44 ≠ 13) (h118 : 44 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 44 ∧ (2 * k * 44 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hA : 45 ≠ 1) (h13 : 45 ≠ 13) (h118 : 45 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 45 ∧ (2 * k * 45 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hA : 46 ≠ 1) (h13 : 46 ≠ 13) (h118 : 46 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 46 ∧ (2 * k * 46 - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hA : 47 ≠ 1) (h13 : 47 ≠ 13) (h118 : 47 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 47 ∧ (2 * k * 47 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hA : 48 ≠ 1) (h13 : 48 ≠ 13) (h118 : 48 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 48 ∧ (2 * k * 48 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hA : 49 ≠ 1) (h13 : 49 ≠ 13) (h118 : 49 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 49 ∧ (2 * k * 49 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hA : 50 ≠ 1) (h13 : 50 ≠ 13) (h118 : 50 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 50 ∧ (2 * k * 50 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hA : 51 ≠ 1) (h13 : 51 ≠ 13) (h118 : 51 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 51 ∧ (2 * k * 51 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hA : 52 ≠ 1) (h13 : 52 ≠ 13) (h118 : 52 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 52 ∧ (2 * k * 52 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hA : 53 ≠ 1) (h13 : 53 ≠ 13) (h118 : 53 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 53 ∧ (2 * k * 53 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hA : 54 ≠ 1) (h13 : 54 ≠ 13) (h118 : 54 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 54 ∧ (2 * k * 54 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hA : 55 ≠ 1) (h13 : 55 ≠ 13) (h118 : 55 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 55 ∧ (2 * k * 55 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hA : 56 ≠ 1) (h13 : 56 ≠ 13) (h118 : 56 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 56 ∧ (2 * k * 56 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hA : 57 ≠ 1) (h13 : 57 ≠ 13) (h118 : 57 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 57 ∧ (2 * k * 57 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hA : 58 ≠ 1) (h13 : 58 ≠ 13) (h118 : 58 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 58 ∧ (2 * k * 58 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hA : 59 ≠ 1) (h13 : 59 ≠ 13) (h118 : 59 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 59 ∧ (2 * k * 59 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hA : 60 ≠ 1) (h13 : 60 ≠ 13) (h118 : 60 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 60 ∧ (2 * k * 60 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hA : 61 ≠ 1) (h13 : 61 ≠ 13) (h118 : 61 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 61 ∧ (2 * k * 61 - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hA : 62 ≠ 1) (h13 : 62 ≠ 13) (h118 : 62 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 62 ∧ (2 * k * 62 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hA : 63 ≠ 1) (h13 : 63 ≠ 13) (h118 : 63 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 63 ∧ (2 * k * 63 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hA : 64 ≠ 1) (h13 : 64 ≠ 13) (h118 : 64 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 64 ∧ (2 * k * 64 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hA : 65 ≠ 1) (h13 : 65 ≠ 13) (h118 : 65 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 65 ∧ (2 * k * 65 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hA : 66 ≠ 1) (h13 : 66 ≠ 13) (h118 : 66 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 66 ∧ (2 * k * 66 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hA : 67 ≠ 1) (h13 : 67 ≠ 13) (h118 : 67 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 67 ∧ (2 * k * 67 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hA : 68 ≠ 1) (h13 : 68 ≠ 13) (h118 : 68 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 68 ∧ (2 * k * 68 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hA : 69 ≠ 1) (h13 : 69 ≠ 13) (h118 : 69 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 69 ∧ (2 * k * 69 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hA : 70 ≠ 1) (h13 : 70 ≠ 13) (h118 : 70 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 70 ∧ (2 * k * 70 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hA : 71 ≠ 1) (h13 : 71 ≠ 13) (h118 : 71 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 71 ∧ (2 * k * 71 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hA : 72 ≠ 1) (h13 : 72 ≠ 13) (h118 : 72 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 72 ∧ (2 * k * 72 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hA : 73 ≠ 1) (h13 : 73 ≠ 13) (h118 : 73 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 73 ∧ (2 * k * 73 - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hA : 74 ≠ 1) (h13 : 74 ≠ 13) (h118 : 74 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 74 ∧ (2 * k * 74 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hA : 75 ≠ 1) (h13 : 75 ≠ 13) (h118 : 75 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 75 ∧ (2 * k * 75 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hA : 76 ≠ 1) (h13 : 76 ≠ 13) (h118 : 76 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 76 ∧ (2 * k * 76 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hA : 77 ≠ 1) (h13 : 77 ≠ 13) (h118 : 77 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 77 ∧ (2 * k * 77 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hA : 78 ≠ 1) (h13 : 78 ≠ 13) (h118 : 78 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 78 ∧ (2 * k * 78 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hA : 79 ≠ 1) (h13 : 79 ≠ 13) (h118 : 79 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 79 ∧ (2 * k * 79 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hA : 80 ≠ 1) (h13 : 80 ≠ 13) (h118 : 80 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 80 ∧ (2 * k * 80 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hA : 81 ≠ 1) (h13 : 81 ≠ 13) (h118 : 81 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 81 ∧ (2 * k * 81 - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hA : 82 ≠ 1) (h13 : 82 ≠ 13) (h118 : 82 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 82 ∧ (2 * k * 82 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hA : 83 ≠ 1) (h13 : 83 ≠ 13) (h118 : 83 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 83 ∧ (2 * k * 83 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hA : 84 ≠ 1) (h13 : 84 ≠ 13) (h118 : 84 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 84 ∧ (2 * k * 84 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hA : 85 ≠ 1) (h13 : 85 ≠ 13) (h118 : 85 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 85 ∧ (2 * k * 85 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hA : 86 ≠ 1) (h13 : 86 ≠ 13) (h118 : 86 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 86 ∧ (2 * k * 86 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hA : 87 ≠ 1) (h13 : 87 ≠ 13) (h118 : 87 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 87 ∧ (2 * k * 87 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hA : 88 ≠ 1) (h13 : 88 ≠ 13) (h118 : 88 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 88 ∧ (2 * k * 88 - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hA : 89 ≠ 1) (h13 : 89 ≠ 13) (h118 : 89 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 89 ∧ (2 * k * 89 - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hA : 90 ≠ 1) (h13 : 90 ≠ 13) (h118 : 90 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 90 ∧ (2 * k * 90 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hA : 91 ≠ 1) (h13 : 91 ≠ 13) (h118 : 91 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 91 ∧ (2 * k * 91 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hA : 92 ≠ 1) (h13 : 92 ≠ 13) (h118 : 92 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 92 ∧ (2 * k * 92 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hA : 93 ≠ 1) (h13 : 93 ≠ 13) (h118 : 93 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 93 ∧ (2 * k * 93 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hA : 94 ≠ 1) (h13 : 94 ≠ 13) (h118 : 94 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 94 ∧ (2 * k * 94 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hA : 95 ≠ 1) (h13 : 95 ≠ 13) (h118 : 95 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 95 ∧ (2 * k * 95 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hA : 96 ≠ 1) (h13 : 96 ≠ 13) (h118 : 96 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 96 ∧ (2 * k * 96 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hA : 97 ≠ 1) (h13 : 97 ≠ 13) (h118 : 97 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 97 ∧ (2 * k * 97 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hA : 98 ≠ 1) (h13 : 98 ≠ 13) (h118 : 98 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 98 ∧ (2 * k * 98 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hA : 99 ≠ 1) (h13 : 99 ≠ 13) (h118 : 99 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 99 ∧ (2 * k * 99 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hA : 100 ≠ 1) (h13 : 100 ≠ 13) (h118 : 100 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 100 ∧ (2 * k * 100 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hA : 101 ≠ 1) (h13 : 101 ≠ 13) (h118 : 101 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 101 ∧ (2 * k * 101 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hA : 102 ≠ 1) (h13 : 102 ≠ 13) (h118 : 102 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 102 ∧ (2 * k * 102 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hA : 103 ≠ 1) (h13 : 103 ≠ 13) (h118 : 103 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 103 ∧ (2 * k * 103 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hA : 104 ≠ 1) (h13 : 104 ≠ 13) (h118 : 104 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 104 ∧ (2 * k * 104 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hA : 105 ≠ 1) (h13 : 105 ≠ 13) (h118 : 105 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 105 ∧ (2 * k * 105 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hA : 106 ≠ 1) (h13 : 106 ≠ 13) (h118 : 106 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 106 ∧ (2 * k * 106 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hA : 107 ≠ 1) (h13 : 107 ≠ 13) (h118 : 107 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 107 ∧ (2 * k * 107 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hA : 108 ≠ 1) (h13 : 108 ≠ 13) (h118 : 108 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 108 ∧ (2 * k * 108 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hA : 109 ≠ 1) (h13 : 109 ≠ 13) (h118 : 109 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 109 ∧ (2 * k * 109 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hA : 110 ≠ 1) (h13 : 110 ≠ 13) (h118 : 110 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 110 ∧ (2 * k * 110 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hA : 111 ≠ 1) (h13 : 111 ≠ 13) (h118 : 111 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 111 ∧ (2 * k * 111 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hA : 112 ≠ 1) (h13 : 112 ≠ 13) (h118 : 112 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 112 ∧ (2 * k * 112 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hA : 113 ≠ 1) (h13 : 113 ≠ 13) (h118 : 113 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 113 ∧ (2 * k * 113 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hA : 114 ≠ 1) (h13 : 114 ≠ 13) (h118 : 114 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 114 ∧ (2 * k * 114 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hA : 115 ≠ 1) (h13 : 115 ≠ 13) (h118 : 115 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 115 ∧ (2 * k * 115 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hA : 116 ≠ 1) (h13 : 116 ≠ 13) (h118 : 116 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 116 ∧ (2 * k * 116 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hA : 117 ≠ 1) (h13 : 117 ≠ 13) (h118 : 117 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 117 ∧ (2 * k * 117 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hA : 118 ≠ 1) (h13 : 118 ≠ 13) (h118 : 118 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 118 ∧ (2 * k * 118 - 1).Prime :=
  absurd h118 (by decide)
private theorem exists_119 (hA : 119 ≠ 1) (h13 : 119 ≠ 13) (h118 : 119 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 119 ∧ (2 * k * 119 - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hA : 120 ≠ 1) (h13 : 120 ≠ 13) (h118 : 120 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 120 ∧ (2 * k * 120 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hA : 121 ≠ 1) (h13 : 121 ≠ 13) (h118 : 121 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 121 ∧ (2 * k * 121 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hA : 122 ≠ 1) (h13 : 122 ≠ 13) (h118 : 122 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 122 ∧ (2 * k * 122 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hA : 123 ≠ 1) (h13 : 123 ≠ 13) (h118 : 123 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 123 ∧ (2 * k * 123 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hA : 124 ≠ 1) (h13 : 124 ≠ 13) (h118 : 124 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 124 ∧ (2 * k * 124 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hA : 125 ≠ 1) (h13 : 125 ≠ 13) (h118 : 125 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 125 ∧ (2 * k * 125 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hA : 126 ≠ 1) (h13 : 126 ≠ 13) (h118 : 126 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 126 ∧ (2 * k * 126 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hA : 127 ≠ 1) (h13 : 127 ≠ 13) (h118 : 127 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 127 ∧ (2 * k * 127 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hA : 128 ≠ 1) (h13 : 128 ≠ 13) (h118 : 128 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 128 ∧ (2 * k * 128 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hA : 129 ≠ 1) (h13 : 129 ≠ 13) (h118 : 129 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 129 ∧ (2 * k * 129 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hA : 130 ≠ 1) (h13 : 130 ≠ 13) (h118 : 130 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 130 ∧ (2 * k * 130 - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hA : 131 ≠ 1) (h13 : 131 ≠ 13) (h118 : 131 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 131 ∧ (2 * k * 131 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hA : 132 ≠ 1) (h13 : 132 ≠ 13) (h118 : 132 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 132 ∧ (2 * k * 132 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hA : 133 ≠ 1) (h13 : 133 ≠ 13) (h118 : 133 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 133 ∧ (2 * k * 133 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hA : 134 ≠ 1) (h13 : 134 ≠ 13) (h118 : 134 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 134 ∧ (2 * k * 134 - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hA : 135 ≠ 1) (h13 : 135 ≠ 13) (h118 : 135 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 135 ∧ (2 * k * 135 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hA : 136 ≠ 1) (h13 : 136 ≠ 13) (h118 : 136 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 136 ∧ (2 * k * 136 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hA : 137 ≠ 1) (h13 : 137 ≠ 13) (h118 : 137 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 137 ∧ (2 * k * 137 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hA : 138 ≠ 1) (h13 : 138 ≠ 13) (h118 : 138 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 138 ∧ (2 * k * 138 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hA : 139 ≠ 1) (h13 : 139 ≠ 13) (h118 : 139 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 139 ∧ (2 * k * 139 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hA : 140 ≠ 1) (h13 : 140 ≠ 13) (h118 : 140 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 140 ∧ (2 * k * 140 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hA : 141 ≠ 1) (h13 : 141 ≠ 13) (h118 : 141 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 141 ∧ (2 * k * 141 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hA : 142 ≠ 1) (h13 : 142 ≠ 13) (h118 : 142 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 142 ∧ (2 * k * 142 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hA : 143 ≠ 1) (h13 : 143 ≠ 13) (h118 : 143 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 143 ∧ (2 * k * 143 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hA : 144 ≠ 1) (h13 : 144 ≠ 13) (h118 : 144 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 144 ∧ (2 * k * 144 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hA : 145 ≠ 1) (h13 : 145 ≠ 13) (h118 : 145 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 145 ∧ (2 * k * 145 - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hA : 146 ≠ 1) (h13 : 146 ≠ 13) (h118 : 146 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 146 ∧ (2 * k * 146 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hA : 147 ≠ 1) (h13 : 147 ≠ 13) (h118 : 147 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 147 ∧ (2 * k * 147 - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hA : 148 ≠ 1) (h13 : 148 ≠ 13) (h118 : 148 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 148 ∧ (2 * k * 148 - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hA : 149 ≠ 1) (h13 : 149 ≠ 13) (h118 : 149 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 149 ∧ (2 * k * 149 - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hA : 150 ≠ 1) (h13 : 150 ≠ 13) (h118 : 150 ≠ 118) : ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ 150 ∧ (2 * k * 150 - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_1 hA h13 h118
  · exact exists_2 hA h13 h118
  · exact exists_3 hA h13 h118
  · exact exists_4 hA h13 h118
  · exact exists_5 hA h13 h118
  · exact exists_6 hA h13 h118
  · exact exists_7 hA h13 h118
  · exact exists_8 hA h13 h118
  · exact exists_9 hA h13 h118
  · exact exists_10 hA h13 h118
  · exact exists_11 hA h13 h118
  · exact exists_12 hA h13 h118
  · exact exists_13 hA h13 h118
  · exact exists_14 hA h13 h118
  · exact exists_15 hA h13 h118
  · exact exists_16 hA h13 h118
  · exact exists_17 hA h13 h118
  · exact exists_18 hA h13 h118
  · exact exists_19 hA h13 h118
  · exact exists_20 hA h13 h118
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_21 hA h13 h118
  · exact exists_22 hA h13 h118
  · exact exists_23 hA h13 h118
  · exact exists_24 hA h13 h118
  · exact exists_25 hA h13 h118
  · exact exists_26 hA h13 h118
  · exact exists_27 hA h13 h118
  · exact exists_28 hA h13 h118
  · exact exists_29 hA h13 h118
  · exact exists_30 hA h13 h118
  · exact exists_31 hA h13 h118
  · exact exists_32 hA h13 h118
  · exact exists_33 hA h13 h118
  · exact exists_34 hA h13 h118
  · exact exists_35 hA h13 h118
  · exact exists_36 hA h13 h118
  · exact exists_37 hA h13 h118
  · exact exists_38 hA h13 h118
  · exact exists_39 hA h13 h118
  · exact exists_40 hA h13 h118
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_41 hA h13 h118
  · exact exists_42 hA h13 h118
  · exact exists_43 hA h13 h118
  · exact exists_44 hA h13 h118
  · exact exists_45 hA h13 h118
  · exact exists_46 hA h13 h118
  · exact exists_47 hA h13 h118
  · exact exists_48 hA h13 h118
  · exact exists_49 hA h13 h118
  · exact exists_50 hA h13 h118
  · exact exists_51 hA h13 h118
  · exact exists_52 hA h13 h118
  · exact exists_53 hA h13 h118
  · exact exists_54 hA h13 h118
  · exact exists_55 hA h13 h118
  · exact exists_56 hA h13 h118
  · exact exists_57 hA h13 h118
  · exact exists_58 hA h13 h118
  · exact exists_59 hA h13 h118
  · exact exists_60 hA h13 h118
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_61 hA h13 h118
  · exact exists_62 hA h13 h118
  · exact exists_63 hA h13 h118
  · exact exists_64 hA h13 h118
  · exact exists_65 hA h13 h118
  · exact exists_66 hA h13 h118
  · exact exists_67 hA h13 h118
  · exact exists_68 hA h13 h118
  · exact exists_69 hA h13 h118
  · exact exists_70 hA h13 h118
  · exact exists_71 hA h13 h118
  · exact exists_72 hA h13 h118
  · exact exists_73 hA h13 h118
  · exact exists_74 hA h13 h118
  · exact exists_75 hA h13 h118
  · exact exists_76 hA h13 h118
  · exact exists_77 hA h13 h118
  · exact exists_78 hA h13 h118
  · exact exists_79 hA h13 h118
  · exact exists_80 hA h13 h118
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_81 hA h13 h118
  · exact exists_82 hA h13 h118
  · exact exists_83 hA h13 h118
  · exact exists_84 hA h13 h118
  · exact exists_85 hA h13 h118
  · exact exists_86 hA h13 h118
  · exact exists_87 hA h13 h118
  · exact exists_88 hA h13 h118
  · exact exists_89 hA h13 h118
  · exact exists_90 hA h13 h118
  · exact exists_91 hA h13 h118
  · exact exists_92 hA h13 h118
  · exact exists_93 hA h13 h118
  · exact exists_94 hA h13 h118
  · exact exists_95 hA h13 h118
  · exact exists_96 hA h13 h118
  · exact exists_97 hA h13 h118
  · exact exists_98 hA h13 h118
  · exact exists_99 hA h13 h118
  · exact exists_100 hA h13 h118
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_101 hA h13 h118
  · exact exists_102 hA h13 h118
  · exact exists_103 hA h13 h118
  · exact exists_104 hA h13 h118
  · exact exists_105 hA h13 h118
  · exact exists_106 hA h13 h118
  · exact exists_107 hA h13 h118
  · exact exists_108 hA h13 h118
  · exact exists_109 hA h13 h118
  · exact exists_110 hA h13 h118
  · exact exists_111 hA h13 h118
  · exact exists_112 hA h13 h118
  · exact exists_113 hA h13 h118
  · exact exists_114 hA h13 h118
  · exact exists_115 hA h13 h118
  · exact exists_116 hA h13 h118
  · exact exists_117 hA h13 h118
  · exact exists_118 hA h13 h118
  · exact exists_119 hA h13 h118
  · exact exists_120 hA h13 h118
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_121 hA h13 h118
  · exact exists_122 hA h13 h118
  · exact exists_123 hA h13 h118
  · exact exists_124 hA h13 h118
  · exact exists_125 hA h13 h118
  · exact exists_126 hA h13 h118
  · exact exists_127 hA h13 h118
  · exact exists_128 hA h13 h118
  · exact exists_129 hA h13 h118
  · exact exists_130 hA h13 h118
  · exact exists_131 hA h13 h118
  · exact exists_132 hA h13 h118
  · exact exists_133 hA h13 h118
  · exact exists_134 hA h13 h118
  · exact exists_135 hA h13 h118
  · exact exists_136 hA h13 h118
  · exact exists_137 hA h13 h118
  · exact exists_138 hA h13 h118
  · exact exists_139 hA h13 h118
  · exact exists_140 hA h13 h118
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  interval_cases n
  · exact exists_141 hA h13 h118
  · exact exists_142 hA h13 h118
  · exact exists_143 hA h13 h118
  · exact exists_144 hA h13 h118
  · exact exists_145 hA h13 h118
  · exact exists_146 hA h13 h118
  · exact exists_147 hA h13 h118
  · exact exists_148 hA h13 h118
  · exact exists_149 hA h13 h118
  · exact exists_150 hA h13 h118

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) (hA : n ≠ 1) (h13 : n ≠ 13) (h118 : n ≠ 118) :
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hA h13 h118
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) hA h13 h118
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) hA h13 h118
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) hA h13 h118
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) hA h13 h118
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) hA h13 h118
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) hA h13 h118
  exact exists_block_141_150 n h141 hN hA h13 h118

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → n ≠ 1 → n ≠ 13 → n ≠ 118 → ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≠ 1 → n ≠ 13 → n ≠ 118 → ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hA h13 h118
  exact exists_of_range n hn hN hA h13 h118

theorem main : H1 → H2 → OMA.R_oeis_a390117_R1.H2 := by
  intro h1 h2 n hl hA h13 h118
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hA h13 h118
  · exact h1 n hl h hA h13 h118

end OMA.R_oeis_a390117_R1_H2_R1
