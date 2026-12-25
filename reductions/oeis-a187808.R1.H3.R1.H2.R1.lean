import OMAReductions.R_oeis_a187808_R1_H3_R1
import Mathlib

/-
  Every n with 35 < n ≤ 185 satisfies the leftover claim H2 of oeis-a187808.R1.H3.R1, by explicit witnesses.
  The leftover is every n > 185.
-/

namespace OMA.R_oeis_a187808_R1_H3_R1_H2_R1

private theorem exists_36 (ho : 36 % 2 = 1) (he : 36 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 36 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (36 * (36 - k) - 1).Prime ∧ (36 * (36 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_37 (ho : 37 % 2 = 1) (he : 37 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 37 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (37 * (37 - k) - 1).Prime ∧ (37 * (37 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : 38 % 2 = 1) (he : 38 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 38 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (38 * (38 - k) - 1).Prime ∧ (38 * (38 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_39 (ho : 39 % 2 = 1) (he : 39 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 39 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (39 * (39 - k) - 1).Prime ∧ (39 * (39 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : 40 % 2 = 1) (he : 40 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 40 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (40 * (40 - k) - 1).Prime ∧ (40 * (40 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_41 (ho : 41 % 2 = 1) (he : 41 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 41 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (41 * (41 - k) - 1).Prime ∧ (41 * (41 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : 42 % 2 = 1) (he : 42 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 42 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (42 * (42 - k) - 1).Prime ∧ (42 * (42 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_43 (ho : 43 % 2 = 1) (he : 43 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 43 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (43 * (43 - k) - 1).Prime ∧ (43 * (43 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : 44 % 2 = 1) (he : 44 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 44 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (44 * (44 - k) - 1).Prime ∧ (44 * (44 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_45 (ho : 45 % 2 = 1) (he : 45 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 45 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (45 * (45 - k) - 1).Prime ∧ (45 * (45 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : 46 % 2 = 1) (he : 46 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 46 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (46 * (46 - k) - 1).Prime ∧ (46 * (46 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_47 (ho : 47 % 2 = 1) (he : 47 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 47 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (47 * (47 - k) - 1).Prime ∧ (47 * (47 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : 48 % 2 = 1) (he : 48 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 48 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (48 * (48 - k) - 1).Prime ∧ (48 * (48 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_49 (ho : 49 % 2 = 1) (he : 49 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 49 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (49 * (49 - k) - 1).Prime ∧ (49 * (49 + k) - 1).Prime :=
  by exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : 50 % 2 = 1) (he : 50 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 50 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (50 * (50 - k) - 1).Prime ∧ (50 * (50 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_51 (ho : 51 % 2 = 1) (he : 51 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 51 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (51 * (51 - k) - 1).Prime ∧ (51 * (51 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : 52 % 2 = 1) (he : 52 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 52 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (52 * (52 - k) - 1).Prime ∧ (52 * (52 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_53 (ho : 53 % 2 = 1) (he : 53 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 53 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (53 * (53 - k) - 1).Prime ∧ (53 * (53 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : 54 % 2 = 1) (he : 54 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 54 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (54 * (54 - k) - 1).Prime ∧ (54 * (54 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_55 (ho : 55 % 2 = 1) (he : 55 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 55 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (55 * (55 - k) - 1).Prime ∧ (55 * (55 + k) - 1).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : 56 % 2 = 1) (he : 56 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 56 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (56 * (56 - k) - 1).Prime ∧ (56 * (56 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_57 (ho : 57 % 2 = 1) (he : 57 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 57 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (57 * (57 - k) - 1).Prime ∧ (57 * (57 + k) - 1).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : 58 % 2 = 1) (he : 58 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 58 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (58 * (58 - k) - 1).Prime ∧ (58 * (58 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_59 (ho : 59 % 2 = 1) (he : 59 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 59 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (59 * (59 - k) - 1).Prime ∧ (59 * (59 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : 60 % 2 = 1) (he : 60 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 60 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (60 * (60 - k) - 1).Prime ∧ (60 * (60 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_61 (ho : 61 % 2 = 1) (he : 61 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 61 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (61 * (61 - k) - 1).Prime ∧ (61 * (61 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : 62 % 2 = 1) (he : 62 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 62 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (62 * (62 - k) - 1).Prime ∧ (62 * (62 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_63 (ho : 63 % 2 = 1) (he : 63 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 63 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (63 * (63 - k) - 1).Prime ∧ (63 * (63 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : 64 % 2 = 1) (he : 64 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 64 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (64 * (64 - k) - 1).Prime ∧ (64 * (64 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_65 (ho : 65 % 2 = 1) (he : 65 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 65 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (65 * (65 - k) - 1).Prime ∧ (65 * (65 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : 66 % 2 = 1) (he : 66 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 66 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (66 * (66 - k) - 1).Prime ∧ (66 * (66 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_67 (ho : 67 % 2 = 1) (he : 67 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 67 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (67 * (67 - k) - 1).Prime ∧ (67 * (67 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : 68 % 2 = 1) (he : 68 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 68 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (68 * (68 - k) - 1).Prime ∧ (68 * (68 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_69 (ho : 69 % 2 = 1) (he : 69 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 69 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (69 * (69 - k) - 1).Prime ∧ (69 * (69 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : 70 % 2 = 1) (he : 70 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 70 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (70 * (70 - k) - 1).Prime ∧ (70 * (70 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_71 (ho : 71 % 2 = 1) (he : 71 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 71 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (71 * (71 - k) - 1).Prime ∧ (71 * (71 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : 72 % 2 = 1) (he : 72 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 72 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (72 * (72 - k) - 1).Prime ∧ (72 * (72 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_73 (ho : 73 % 2 = 1) (he : 73 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 73 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (73 * (73 - k) - 1).Prime ∧ (73 * (73 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : 74 % 2 = 1) (he : 74 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 74 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (74 * (74 - k) - 1).Prime ∧ (74 * (74 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_75 (ho : 75 % 2 = 1) (he : 75 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 75 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (75 * (75 - k) - 1).Prime ∧ (75 * (75 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : 76 % 2 = 1) (he : 76 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 76 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (76 * (76 - k) - 1).Prime ∧ (76 * (76 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_77 (ho : 77 % 2 = 1) (he : 77 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 77 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (77 * (77 - k) - 1).Prime ∧ (77 * (77 + k) - 1).Prime :=
  by exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : 78 % 2 = 1) (he : 78 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 78 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (78 * (78 - k) - 1).Prime ∧ (78 * (78 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_79 (ho : 79 % 2 = 1) (he : 79 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 79 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (79 * (79 - k) - 1).Prime ∧ (79 * (79 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : 80 % 2 = 1) (he : 80 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 80 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (80 * (80 - k) - 1).Prime ∧ (80 * (80 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_81 (ho : 81 % 2 = 1) (he : 81 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 81 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (81 * (81 - k) - 1).Prime ∧ (81 * (81 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : 82 % 2 = 1) (he : 82 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 82 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (82 * (82 - k) - 1).Prime ∧ (82 * (82 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_83 (ho : 83 % 2 = 1) (he : 83 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 83 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (83 * (83 - k) - 1).Prime ∧ (83 * (83 + k) - 1).Prime :=
  by exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : 84 % 2 = 1) (he : 84 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 84 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (84 * (84 - k) - 1).Prime ∧ (84 * (84 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_85 (ho : 85 % 2 = 1) (he : 85 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 85 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (85 * (85 - k) - 1).Prime ∧ (85 * (85 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : 86 % 2 = 1) (he : 86 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 86 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (86 * (86 - k) - 1).Prime ∧ (86 * (86 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_87 (ho : 87 % 2 = 1) (he : 87 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 87 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (87 * (87 - k) - 1).Prime ∧ (87 * (87 + k) - 1).Prime :=
  by exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : 88 % 2 = 1) (he : 88 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 88 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (88 * (88 - k) - 1).Prime ∧ (88 * (88 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_89 (ho : 89 % 2 = 1) (he : 89 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 89 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (89 * (89 - k) - 1).Prime ∧ (89 * (89 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : 90 % 2 = 1) (he : 90 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 90 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (90 * (90 - k) - 1).Prime ∧ (90 * (90 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_91 (ho : 91 % 2 = 1) (he : 91 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 91 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (91 * (91 - k) - 1).Prime ∧ (91 * (91 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : 92 % 2 = 1) (he : 92 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 92 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (92 * (92 - k) - 1).Prime ∧ (92 * (92 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_93 (ho : 93 % 2 = 1) (he : 93 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 93 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (93 * (93 - k) - 1).Prime ∧ (93 * (93 + k) - 1).Prime :=
  by exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : 94 % 2 = 1) (he : 94 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 94 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (94 * (94 - k) - 1).Prime ∧ (94 * (94 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_95 (ho : 95 % 2 = 1) (he : 95 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 95 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (95 * (95 - k) - 1).Prime ∧ (95 * (95 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : 96 % 2 = 1) (he : 96 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 96 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (96 * (96 - k) - 1).Prime ∧ (96 * (96 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_97 (ho : 97 % 2 = 1) (he : 97 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 97 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (97 * (97 - k) - 1).Prime ∧ (97 * (97 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : 98 % 2 = 1) (he : 98 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 98 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (98 * (98 - k) - 1).Prime ∧ (98 * (98 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_99 (ho : 99 % 2 = 1) (he : 99 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 99 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (99 * (99 - k) - 1).Prime ∧ (99 * (99 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : 100 % 2 = 1) (he : 100 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 100 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (100 * (100 - k) - 1).Prime ∧ (100 * (100 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_101 (ho : 101 % 2 = 1) (he : 101 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 101 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (101 * (101 - k) - 1).Prime ∧ (101 * (101 + k) - 1).Prime :=
  by exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : 102 % 2 = 1) (he : 102 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 102 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (102 * (102 - k) - 1).Prime ∧ (102 * (102 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_103 (ho : 103 % 2 = 1) (he : 103 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 103 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (103 * (103 - k) - 1).Prime ∧ (103 * (103 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : 104 % 2 = 1) (he : 104 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 104 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (104 * (104 - k) - 1).Prime ∧ (104 * (104 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_105 (ho : 105 % 2 = 1) (he : 105 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 105 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (105 * (105 - k) - 1).Prime ∧ (105 * (105 + k) - 1).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : 106 % 2 = 1) (he : 106 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 106 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (106 * (106 - k) - 1).Prime ∧ (106 * (106 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_107 (ho : 107 % 2 = 1) (he : 107 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 107 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (107 * (107 - k) - 1).Prime ∧ (107 * (107 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : 108 % 2 = 1) (he : 108 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 108 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (108 * (108 - k) - 1).Prime ∧ (108 * (108 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_109 (ho : 109 % 2 = 1) (he : 109 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 109 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (109 * (109 - k) - 1).Prime ∧ (109 * (109 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : 110 % 2 = 1) (he : 110 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 110 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (110 * (110 - k) - 1).Prime ∧ (110 * (110 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_111 (ho : 111 % 2 = 1) (he : 111 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 111 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (111 * (111 - k) - 1).Prime ∧ (111 * (111 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : 112 % 2 = 1) (he : 112 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 112 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (112 * (112 - k) - 1).Prime ∧ (112 * (112 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_113 (ho : 113 % 2 = 1) (he : 113 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 113 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (113 * (113 - k) - 1).Prime ∧ (113 * (113 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : 114 % 2 = 1) (he : 114 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 114 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (114 * (114 - k) - 1).Prime ∧ (114 * (114 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_115 (ho : 115 % 2 = 1) (he : 115 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 115 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (115 * (115 - k) - 1).Prime ∧ (115 * (115 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : 116 % 2 = 1) (he : 116 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 116 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (116 * (116 - k) - 1).Prime ∧ (116 * (116 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_117 (ho : 117 % 2 = 1) (he : 117 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 117 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (117 * (117 - k) - 1).Prime ∧ (117 * (117 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : 118 % 2 = 1) (he : 118 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 118 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (118 * (118 - k) - 1).Prime ∧ (118 * (118 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_119 (ho : 119 % 2 = 1) (he : 119 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 119 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (119 * (119 - k) - 1).Prime ∧ (119 * (119 + k) - 1).Prime :=
  by exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : 120 % 2 = 1) (he : 120 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 120 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (120 * (120 - k) - 1).Prime ∧ (120 * (120 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_121 (ho : 121 % 2 = 1) (he : 121 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 121 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (121 * (121 - k) - 1).Prime ∧ (121 * (121 + k) - 1).Prime :=
  by exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : 122 % 2 = 1) (he : 122 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 122 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (122 * (122 - k) - 1).Prime ∧ (122 * (122 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_123 (ho : 123 % 2 = 1) (he : 123 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 123 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (123 * (123 - k) - 1).Prime ∧ (123 * (123 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : 124 % 2 = 1) (he : 124 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 124 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (124 * (124 - k) - 1).Prime ∧ (124 * (124 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_125 (ho : 125 % 2 = 1) (he : 125 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 125 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (125 * (125 - k) - 1).Prime ∧ (125 * (125 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : 126 % 2 = 1) (he : 126 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 126 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (126 * (126 - k) - 1).Prime ∧ (126 * (126 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_127 (ho : 127 % 2 = 1) (he : 127 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 127 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (127 * (127 - k) - 1).Prime ∧ (127 * (127 + k) - 1).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : 128 % 2 = 1) (he : 128 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 128 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (128 * (128 - k) - 1).Prime ∧ (128 * (128 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_129 (ho : 129 % 2 = 1) (he : 129 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 129 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (129 * (129 - k) - 1).Prime ∧ (129 * (129 + k) - 1).Prime :=
  by exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : 130 % 2 = 1) (he : 130 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 130 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (130 * (130 - k) - 1).Prime ∧ (130 * (130 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_131 (ho : 131 % 2 = 1) (he : 131 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 131 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (131 * (131 - k) - 1).Prime ∧ (131 * (131 + k) - 1).Prime :=
  by exact ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : 132 % 2 = 1) (he : 132 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 132 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (132 * (132 - k) - 1).Prime ∧ (132 * (132 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_133 (ho : 133 % 2 = 1) (he : 133 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 133 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (133 * (133 - k) - 1).Prime ∧ (133 * (133 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : 134 % 2 = 1) (he : 134 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 134 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (134 * (134 - k) - 1).Prime ∧ (134 * (134 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_135 (ho : 135 % 2 = 1) (he : 135 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 135 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (135 * (135 - k) - 1).Prime ∧ (135 * (135 + k) - 1).Prime :=
  by exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : 136 % 2 = 1) (he : 136 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 136 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (136 * (136 - k) - 1).Prime ∧ (136 * (136 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_137 (ho : 137 % 2 = 1) (he : 137 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 137 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (137 * (137 - k) - 1).Prime ∧ (137 * (137 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : 138 % 2 = 1) (he : 138 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 138 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (138 * (138 - k) - 1).Prime ∧ (138 * (138 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_139 (ho : 139 % 2 = 1) (he : 139 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 139 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (139 * (139 - k) - 1).Prime ∧ (139 * (139 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : 140 % 2 = 1) (he : 140 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 140 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (140 * (140 - k) - 1).Prime ∧ (140 * (140 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_141 (ho : 141 % 2 = 1) (he : 141 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 141 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (141 * (141 - k) - 1).Prime ∧ (141 * (141 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : 142 % 2 = 1) (he : 142 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 142 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (142 * (142 - k) - 1).Prime ∧ (142 * (142 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_143 (ho : 143 % 2 = 1) (he : 143 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 143 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (143 * (143 - k) - 1).Prime ∧ (143 * (143 + k) - 1).Prime :=
  by exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : 144 % 2 = 1) (he : 144 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 144 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (144 * (144 - k) - 1).Prime ∧ (144 * (144 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_145 (ho : 145 % 2 = 1) (he : 145 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 145 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (145 * (145 - k) - 1).Prime ∧ (145 * (145 + k) - 1).Prime :=
  by exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : 146 % 2 = 1) (he : 146 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 146 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (146 * (146 - k) - 1).Prime ∧ (146 * (146 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_147 (ho : 147 % 2 = 1) (he : 147 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 147 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (147 * (147 - k) - 1).Prime ∧ (147 * (147 + k) - 1).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : 148 % 2 = 1) (he : 148 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 148 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (148 * (148 - k) - 1).Prime ∧ (148 * (148 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_149 (ho : 149 % 2 = 1) (he : 149 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 149 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (149 * (149 - k) - 1).Prime ∧ (149 * (149 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : 150 % 2 = 1) (he : 150 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 150 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (150 * (150 - k) - 1).Prime ∧ (150 * (150 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_151 (ho : 151 % 2 = 1) (he : 151 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 151 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (151 * (151 - k) - 1).Prime ∧ (151 * (151 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : 152 % 2 = 1) (he : 152 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 152 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (152 * (152 - k) - 1).Prime ∧ (152 * (152 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_153 (ho : 153 % 2 = 1) (he : 153 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 153 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (153 * (153 - k) - 1).Prime ∧ (153 * (153 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : 154 % 2 = 1) (he : 154 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 154 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (154 * (154 - k) - 1).Prime ∧ (154 * (154 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_155 (ho : 155 % 2 = 1) (he : 155 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 155 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (155 * (155 - k) - 1).Prime ∧ (155 * (155 + k) - 1).Prime :=
  by exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : 156 % 2 = 1) (he : 156 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 156 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (156 * (156 - k) - 1).Prime ∧ (156 * (156 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_157 (ho : 157 % 2 = 1) (he : 157 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 157 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (157 * (157 - k) - 1).Prime ∧ (157 * (157 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (ho : 158 % 2 = 1) (he : 158 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 158 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (158 * (158 - k) - 1).Prime ∧ (158 * (158 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_159 (ho : 159 % 2 = 1) (he : 159 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 159 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (159 * (159 - k) - 1).Prime ∧ (159 * (159 + k) - 1).Prime :=
  by exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (ho : 160 % 2 = 1) (he : 160 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 160 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (160 * (160 - k) - 1).Prime ∧ (160 * (160 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_161 (ho : 161 % 2 = 1) (he : 161 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 161 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (161 * (161 - k) - 1).Prime ∧ (161 * (161 + k) - 1).Prime :=
  by exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (ho : 162 % 2 = 1) (he : 162 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 162 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (162 * (162 - k) - 1).Prime ∧ (162 * (162 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_163 (ho : 163 % 2 = 1) (he : 163 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 163 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (163 * (163 - k) - 1).Prime ∧ (163 * (163 + k) - 1).Prime :=
  by exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (ho : 164 % 2 = 1) (he : 164 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 164 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (164 * (164 - k) - 1).Prime ∧ (164 * (164 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_165 (ho : 165 % 2 = 1) (he : 165 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 165 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (165 * (165 - k) - 1).Prime ∧ (165 * (165 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (ho : 166 % 2 = 1) (he : 166 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 166 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (166 * (166 - k) - 1).Prime ∧ (166 * (166 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_167 (ho : 167 % 2 = 1) (he : 167 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 167 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (167 * (167 - k) - 1).Prime ∧ (167 * (167 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (ho : 168 % 2 = 1) (he : 168 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 168 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (168 * (168 - k) - 1).Prime ∧ (168 * (168 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_169 (ho : 169 % 2 = 1) (he : 169 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 169 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (169 * (169 - k) - 1).Prime ∧ (169 * (169 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (ho : 170 % 2 = 1) (he : 170 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 170 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (170 * (170 - k) - 1).Prime ∧ (170 * (170 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_171 (ho : 171 % 2 = 1) (he : 171 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 171 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (171 * (171 - k) - 1).Prime ∧ (171 * (171 + k) - 1).Prime :=
  by exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (ho : 172 % 2 = 1) (he : 172 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 172 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (172 * (172 - k) - 1).Prime ∧ (172 * (172 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_173 (ho : 173 % 2 = 1) (he : 173 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 173 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (173 * (173 - k) - 1).Prime ∧ (173 * (173 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (ho : 174 % 2 = 1) (he : 174 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 174 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (174 * (174 - k) - 1).Prime ∧ (174 * (174 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_175 (ho : 175 % 2 = 1) (he : 175 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 175 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (175 * (175 - k) - 1).Prime ∧ (175 * (175 + k) - 1).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (ho : 176 % 2 = 1) (he : 176 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 176 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (176 * (176 - k) - 1).Prime ∧ (176 * (176 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_177 (ho : 177 % 2 = 1) (he : 177 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 177 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (177 * (177 - k) - 1).Prime ∧ (177 * (177 + k) - 1).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (ho : 178 % 2 = 1) (he : 178 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 178 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (178 * (178 - k) - 1).Prime ∧ (178 * (178 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_179 (ho : 179 % 2 = 1) (he : 179 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 179 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (179 * (179 - k) - 1).Prime ∧ (179 * (179 + k) - 1).Prime :=
  by exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (ho : 180 % 2 = 1) (he : 180 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 180 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (180 * (180 - k) - 1).Prime ∧ (180 * (180 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_181 (ho : 181 % 2 = 1) (he : 181 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 181 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (181 * (181 - k) - 1).Prime ∧ (181 * (181 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (ho : 182 % 2 = 1) (he : 182 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 182 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (182 * (182 - k) - 1).Prime ∧ (182 * (182 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_183 (ho : 183 % 2 = 1) (he : 183 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 183 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (183 * (183 - k) - 1).Prime ∧ (183 * (183 + k) - 1).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (ho : 184 % 2 = 1) (he : 184 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 184 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (184 * (184 - k) - 1).Prime ∧ (184 * (184 + k) - 1).Prime :=
  by exact absurd ho (by decide)
private theorem exists_185 (ho : 185 % 2 = 1) (he : 185 ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < 185 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (185 * (185 - k) - 1).Prime ∧ (185 * (185 + k) - 1).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_36_55 (n : ℕ) (hlo : 36 ≤ n) (hhi : n ≤ 55) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_36 ho he
  · exact exists_37 ho he
  · exact exists_38 ho he
  · exact exists_39 ho he
  · exact exists_40 ho he
  · exact exists_41 ho he
  · exact exists_42 ho he
  · exact exists_43 ho he
  · exact exists_44 ho he
  · exact exists_45 ho he
  · exact exists_46 ho he
  · exact exists_47 ho he
  · exact exists_48 ho he
  · exact exists_49 ho he
  · exact exists_50 ho he
  · exact exists_51 ho he
  · exact exists_52 ho he
  · exact exists_53 ho he
  · exact exists_54 ho he
  · exact exists_55 ho he
private theorem exists_block_56_75 (n : ℕ) (hlo : 56 ≤ n) (hhi : n ≤ 75) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_56 ho he
  · exact exists_57 ho he
  · exact exists_58 ho he
  · exact exists_59 ho he
  · exact exists_60 ho he
  · exact exists_61 ho he
  · exact exists_62 ho he
  · exact exists_63 ho he
  · exact exists_64 ho he
  · exact exists_65 ho he
  · exact exists_66 ho he
  · exact exists_67 ho he
  · exact exists_68 ho he
  · exact exists_69 ho he
  · exact exists_70 ho he
  · exact exists_71 ho he
  · exact exists_72 ho he
  · exact exists_73 ho he
  · exact exists_74 ho he
  · exact exists_75 ho he
private theorem exists_block_76_95 (n : ℕ) (hlo : 76 ≤ n) (hhi : n ≤ 95) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_76 ho he
  · exact exists_77 ho he
  · exact exists_78 ho he
  · exact exists_79 ho he
  · exact exists_80 ho he
  · exact exists_81 ho he
  · exact exists_82 ho he
  · exact exists_83 ho he
  · exact exists_84 ho he
  · exact exists_85 ho he
  · exact exists_86 ho he
  · exact exists_87 ho he
  · exact exists_88 ho he
  · exact exists_89 ho he
  · exact exists_90 ho he
  · exact exists_91 ho he
  · exact exists_92 ho he
  · exact exists_93 ho he
  · exact exists_94 ho he
  · exact exists_95 ho he
private theorem exists_block_96_115 (n : ℕ) (hlo : 96 ≤ n) (hhi : n ≤ 115) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_96 ho he
  · exact exists_97 ho he
  · exact exists_98 ho he
  · exact exists_99 ho he
  · exact exists_100 ho he
  · exact exists_101 ho he
  · exact exists_102 ho he
  · exact exists_103 ho he
  · exact exists_104 ho he
  · exact exists_105 ho he
  · exact exists_106 ho he
  · exact exists_107 ho he
  · exact exists_108 ho he
  · exact exists_109 ho he
  · exact exists_110 ho he
  · exact exists_111 ho he
  · exact exists_112 ho he
  · exact exists_113 ho he
  · exact exists_114 ho he
  · exact exists_115 ho he
private theorem exists_block_116_135 (n : ℕ) (hlo : 116 ≤ n) (hhi : n ≤ 135) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_116 ho he
  · exact exists_117 ho he
  · exact exists_118 ho he
  · exact exists_119 ho he
  · exact exists_120 ho he
  · exact exists_121 ho he
  · exact exists_122 ho he
  · exact exists_123 ho he
  · exact exists_124 ho he
  · exact exists_125 ho he
  · exact exists_126 ho he
  · exact exists_127 ho he
  · exact exists_128 ho he
  · exact exists_129 ho he
  · exact exists_130 ho he
  · exact exists_131 ho he
  · exact exists_132 ho he
  · exact exists_133 ho he
  · exact exists_134 ho he
  · exact exists_135 ho he
private theorem exists_block_136_155 (n : ℕ) (hlo : 136 ≤ n) (hhi : n ≤ 155) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_136 ho he
  · exact exists_137 ho he
  · exact exists_138 ho he
  · exact exists_139 ho he
  · exact exists_140 ho he
  · exact exists_141 ho he
  · exact exists_142 ho he
  · exact exists_143 ho he
  · exact exists_144 ho he
  · exact exists_145 ho he
  · exact exists_146 ho he
  · exact exists_147 ho he
  · exact exists_148 ho he
  · exact exists_149 ho he
  · exact exists_150 ho he
  · exact exists_151 ho he
  · exact exists_152 ho he
  · exact exists_153 ho he
  · exact exists_154 ho he
  · exact exists_155 ho he
private theorem exists_block_156_175 (n : ℕ) (hlo : 156 ≤ n) (hhi : n ≤ 175) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_156 ho he
  · exact exists_157 ho he
  · exact exists_158 ho he
  · exact exists_159 ho he
  · exact exists_160 ho he
  · exact exists_161 ho he
  · exact exists_162 ho he
  · exact exists_163 ho he
  · exact exists_164 ho he
  · exact exists_165 ho he
  · exact exists_166 ho he
  · exact exists_167 ho he
  · exact exists_168 ho he
  · exact exists_169 ho he
  · exact exists_170 ho he
  · exact exists_171 ho he
  · exact exists_172 ho he
  · exact exists_173 ho he
  · exact exists_174 ho he
  · exact exists_175 ho he
private theorem exists_block_176_185 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 185) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_176 ho he
  · exact exists_177 ho he
  · exact exists_178 ho he
  · exact exists_179 ho he
  · exact exists_180 ho he
  · exact exists_181 ho he
  · exact exists_182 ho he
  · exact exists_183 ho he
  · exact exists_184 ho he
  · exact exists_185 ho he

private theorem exists_of_range (n : ℕ) (hn : 35 < n) (hN : n ≤ 185) (ho : n % 2 = 1) (he : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  rcases Nat.lt_or_ge n 56 with h56 | h56
  · exact exists_block_36_55 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h56) ho he
  rcases Nat.lt_or_ge n 76 with h76 | h76
  · exact exists_block_56_75 n h56 (Nat.lt_succ_iff.mp h76) ho he
  rcases Nat.lt_or_ge n 96 with h96 | h96
  · exact exists_block_76_95 n h76 (Nat.lt_succ_iff.mp h96) ho he
  rcases Nat.lt_or_ge n 116 with h116 | h116
  · exact exists_block_96_115 n h96 (Nat.lt_succ_iff.mp h116) ho he
  rcases Nat.lt_or_ge n 136 with h136 | h136
  · exact exists_block_116_135 n h116 (Nat.lt_succ_iff.mp h136) ho he
  rcases Nat.lt_or_ge n 156 with h156 | h156
  · exact exists_block_136_155 n h136 (Nat.lt_succ_iff.mp h156) ho he
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact exists_block_156_175 n h156 (Nat.lt_succ_iff.mp h176) ho he
  exact exists_block_176_185 n h176 hN ho he

def H1 : Prop :=
  ∀ n : ℕ, 35 < n → n ≤ 185 → n % 2 = 1 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 185 < n → n % 2 = 1 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN ho he
  exact exists_of_range n hn hN ho he

theorem main : H1 → H2 → OMA.R_oeis_a187808_R1_H3_R1.H2 := by
  intro h1 h2 n hn ho he
  rcases Nat.lt_or_ge 185 n with h | h
  · exact h2 n h ho he
  · exact h1 n hn h ho he

end OMA.R_oeis_a187808_R1_H3_R1_H2_R1
