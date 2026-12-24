import OMAReductions.R_oeis_a258811_R1
import Mathlib

/-
  Every n with 0 < n ≤ 150 has twin prime witnesses (p, p+2) and (q, q+2) with q+1 = n(p+1) and p+n ≤ n^2+5.
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a258811_R1_H1_R1

private theorem exists_1 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 1 * (p + 1) ∧ p + 1 ≤ 1 ^ 2 + 5 :=
  by exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 2 * (p + 1) ∧ p + 2 ≤ 2 ^ 2 + 5 :=
  by exact ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 3 * (p + 1) ∧ p + 3 ≤ 3 ^ 2 + 5 :=
  by exact ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 4 * (p + 1) ∧ p + 4 ≤ 4 ^ 2 + 5 :=
  by exact ⟨17, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 5 * (p + 1) ∧ p + 5 ≤ 5 ^ 2 + 5 :=
  by exact ⟨5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 6 * (p + 1) ∧ p + 6 ≤ 6 ^ 2 + 5 :=
  by exact ⟨11, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 7 * (p + 1) ∧ p + 7 ≤ 7 ^ 2 + 5 :=
  by exact ⟨5, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 8 * (p + 1) ∧ p + 8 ≤ 8 ^ 2 + 5 :=
  by exact ⟨29, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 9 * (p + 1) ∧ p + 9 ≤ 9 ^ 2 + 5 :=
  by exact ⟨11, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 10 * (p + 1) ∧ p + 10 ≤ 10 ^ 2 + 5 :=
  by exact ⟨5, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 11 * (p + 1) ∧ p + 11 ≤ 11 ^ 2 + 5 :=
  by exact ⟨17, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 12 * (p + 1) ∧ p + 12 ≤ 12 ^ 2 + 5 :=
  by exact ⟨5, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 13 * (p + 1) ∧ p + 13 ≤ 13 ^ 2 + 5 :=
  by exact ⟨149, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 14 * (p + 1) ∧ p + 14 ≤ 14 ^ 2 + 5 :=
  by exact ⟨29, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 15 * (p + 1) ∧ p + 15 ≤ 15 ^ 2 + 5 :=
  by exact ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 16 * (p + 1) ∧ p + 16 ≤ 16 ^ 2 + 5 :=
  by exact ⟨11, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 17 * (p + 1) ∧ p + 17 ≤ 17 ^ 2 + 5 :=
  by exact ⟨5, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 18 * (p + 1) ∧ p + 18 ≤ 18 ^ 2 + 5 :=
  by exact ⟨3, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 19 * (p + 1) ∧ p + 19 ≤ 19 ^ 2 + 5 :=
  by exact ⟨11, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 20 * (p + 1) ∧ p + 20 ≤ 20 ^ 2 + 5 :=
  by exact ⟨11, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 21 * (p + 1) ∧ p + 21 ≤ 21 ^ 2 + 5 :=
  by exact ⟨41, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 22 * (p + 1) ∧ p + 22 ≤ 22 ^ 2 + 5 :=
  by exact ⟨29, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 23 * (p + 1) ∧ p + 23 ≤ 23 ^ 2 + 5 :=
  by exact ⟨5, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 24 * (p + 1) ∧ p + 24 ≤ 24 ^ 2 + 5 :=
  by exact ⟨17, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 25 * (p + 1) ∧ p + 25 ≤ 25 ^ 2 + 5 :=
  by exact ⟨5, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 26 * (p + 1) ∧ p + 26 ≤ 26 ^ 2 + 5 :=
  by exact ⟨11, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 27 * (p + 1) ∧ p + 27 ≤ 27 ^ 2 + 5 :=
  by exact ⟨3, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 28 * (p + 1) ∧ p + 28 ≤ 28 ^ 2 + 5 :=
  by exact ⟨269, 7559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 29 * (p + 1) ∧ p + 29 ≤ 29 ^ 2 + 5 :=
  by exact ⟨11, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 30 * (p + 1) ∧ p + 30 ≤ 30 ^ 2 + 5 :=
  by exact ⟨5, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 31 * (p + 1) ∧ p + 31 ≤ 31 ^ 2 + 5 :=
  by exact ⟨41, 1301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 32 * (p + 1) ∧ p + 32 ≤ 32 ^ 2 + 5 :=
  by exact ⟨5, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 33 * (p + 1) ∧ p + 33 ≤ 33 ^ 2 + 5 :=
  by exact ⟨5, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 34 * (p + 1) ∧ p + 34 ≤ 34 ^ 2 + 5 :=
  by exact ⟨29, 1019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 35 * (p + 1) ∧ p + 35 ≤ 35 ^ 2 + 5 :=
  by exact ⟨11, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 36 * (p + 1) ∧ p + 36 ≤ 36 ^ 2 + 5 :=
  by exact ⟨11, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 37 * (p + 1) ∧ p + 37 ≤ 37 ^ 2 + 5 :=
  by exact ⟨179, 6659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 38 * (p + 1) ∧ p + 38 ≤ 38 ^ 2 + 5 :=
  by exact ⟨5, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 39 * (p + 1) ∧ p + 39 ≤ 39 ^ 2 + 5 :=
  by exact ⟨59, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 40 * (p + 1) ∧ p + 40 ≤ 40 ^ 2 + 5 :=
  by exact ⟨5, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 41 * (p + 1) ∧ p + 41 ≤ 41 ^ 2 + 5 :=
  by exact ⟨29, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 42 * (p + 1) ∧ p + 42 ≤ 42 ^ 2 + 5 :=
  by exact ⟨149, 6299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 43 * (p + 1) ∧ p + 43 ≤ 43 ^ 2 + 5 :=
  by exact ⟨29, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 44 * (p + 1) ∧ p + 44 ≤ 44 ^ 2 + 5 :=
  by exact ⟨29, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 45 * (p + 1) ∧ p + 45 ≤ 45 ^ 2 + 5 :=
  by exact ⟨3, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 46 * (p + 1) ∧ p + 46 ≤ 46 ^ 2 + 5 :=
  by exact ⟨17, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 47 * (p + 1) ∧ p + 47 ≤ 47 ^ 2 + 5 :=
  by exact ⟨5, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 48 * (p + 1) ∧ p + 48 ≤ 48 ^ 2 + 5 :=
  by exact ⟨3, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 49 * (p + 1) ∧ p + 49 ≤ 49 ^ 2 + 5 :=
  by exact ⟨17, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 50 * (p + 1) ∧ p + 50 ≤ 50 ^ 2 + 5 :=
  by exact ⟨11, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 51 * (p + 1) ∧ p + 51 ≤ 51 ^ 2 + 5 :=
  by exact ⟨41, 2141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 52 * (p + 1) ∧ p + 52 ≤ 52 ^ 2 + 5 :=
  by exact ⟨5, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 53 * (p + 1) ∧ p + 53 ≤ 53 ^ 2 + 5 :=
  by exact ⟨149, 7949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 54 * (p + 1) ∧ p + 54 ≤ 54 ^ 2 + 5 :=
  by exact ⟨29, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 55 * (p + 1) ∧ p + 55 ≤ 55 ^ 2 + 5 :=
  by exact ⟨11, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 56 * (p + 1) ∧ p + 56 ≤ 56 ^ 2 + 5 :=
  by exact ⟨59, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 57 * (p + 1) ∧ p + 57 ≤ 57 ^ 2 + 5 :=
  by exact ⟨3, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 58 * (p + 1) ∧ p + 58 ≤ 58 ^ 2 + 5 :=
  by exact ⟨5, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 59 * (p + 1) ∧ p + 59 ≤ 59 ^ 2 + 5 :=
  by exact ⟨17, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 60 * (p + 1) ∧ p + 60 ≤ 60 ^ 2 + 5 :=
  by exact ⟨3, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 61 * (p + 1) ∧ p + 61 ≤ 61 ^ 2 + 5 :=
  by exact ⟨461, 28181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 62 * (p + 1) ∧ p + 62 ≤ 62 ^ 2 + 5 :=
  by exact ⟨179, 11159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 63 * (p + 1) ∧ p + 63 ≤ 63 ^ 2 + 5 :=
  by exact ⟨1229, 77489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 64 * (p + 1) ∧ p + 64 ≤ 64 ^ 2 + 5 :=
  by exact ⟨17, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 65 * (p + 1) ∧ p + 65 ≤ 65 ^ 2 + 5 :=
  by exact ⟨29, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 66 * (p + 1) ∧ p + 66 ≤ 66 ^ 2 + 5 :=
  by exact ⟨107, 7127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 67 * (p + 1) ∧ p + 67 ≤ 67 ^ 2 + 5 :=
  by exact ⟨59, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 68 * (p + 1) ∧ p + 68 ≤ 68 ^ 2 + 5 :=
  by exact ⟨179, 12239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 69 * (p + 1) ∧ p + 69 ≤ 69 ^ 2 + 5 :=
  by exact ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 70 * (p + 1) ∧ p + 70 ≤ 70 ^ 2 + 5 :=
  by exact ⟨5, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 71 * (p + 1) ∧ p + 71 ≤ 71 ^ 2 + 5 :=
  by exact ⟨17, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 72 * (p + 1) ∧ p + 72 ≤ 72 ^ 2 + 5 :=
  by exact ⟨5, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 73 * (p + 1) ∧ p + 73 ≤ 73 ^ 2 + 5 :=
  by exact ⟨569, 41609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 74 * (p + 1) ∧ p + 74 ≤ 74 ^ 2 + 5 :=
  by exact ⟨101, 7547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 75 * (p + 1) ∧ p + 75 ≤ 75 ^ 2 + 5 :=
  by exact ⟨461, 34649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 76 * (p + 1) ∧ p + 76 ≤ 76 ^ 2 + 5 :=
  by exact ⟨179, 13679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 77 * (p + 1) ∧ p + 77 ≤ 77 ^ 2 + 5 :=
  by exact ⟨5, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 78 * (p + 1) ∧ p + 78 ≤ 78 ^ 2 + 5 :=
  by exact ⟨3, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 79 * (p + 1) ∧ p + 79 ≤ 79 ^ 2 + 5 :=
  by exact ⟨197, 15641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 80 * (p + 1) ∧ p + 80 ≤ 80 ^ 2 + 5 :=
  by exact ⟨41, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 81 * (p + 1) ∧ p + 81 ≤ 81 ^ 2 + 5 :=
  by exact ⟨521, 42281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 82 * (p + 1) ∧ p + 82 ≤ 82 ^ 2 + 5 :=
  by exact ⟨599, 49199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 83 * (p + 1) ∧ p + 83 ≤ 83 ^ 2 + 5 :=
  by exact ⟨1049, 87149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 84 * (p + 1) ∧ p + 84 ≤ 84 ^ 2 + 5 :=
  by exact ⟨41, 3527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 85 * (p + 1) ∧ p + 85 ≤ 85 ^ 2 + 5 :=
  by exact ⟨11, 1019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 86 * (p + 1) ∧ p + 86 ≤ 86 ^ 2 + 5 :=
  by exact ⟨11, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 87 * (p + 1) ∧ p + 87 ≤ 87 ^ 2 + 5 :=
  by exact ⟨3, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 88 * (p + 1) ∧ p + 88 ≤ 88 ^ 2 + 5 :=
  by exact ⟨59, 5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 89 * (p + 1) ∧ p + 89 ≤ 89 ^ 2 + 5 :=
  by exact ⟨431, 38447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 90 * (p + 1) ∧ p + 90 ≤ 90 ^ 2 + 5 :=
  by exact ⟨17, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 91 * (p + 1) ∧ p + 91 ≤ 91 ^ 2 + 5 :=
  by exact ⟨11, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 92 * (p + 1) ∧ p + 92 ≤ 92 ^ 2 + 5 :=
  by exact ⟨59, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 93 * (p + 1) ∧ p + 93 ≤ 93 ^ 2 + 5 :=
  by exact ⟨29, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 94 * (p + 1) ∧ p + 94 ≤ 94 ^ 2 + 5 :=
  by exact ⟨59, 5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 95 * (p + 1) ∧ p + 95 ≤ 95 ^ 2 + 5 :=
  by exact ⟨5, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 96 * (p + 1) ∧ p + 96 ≤ 96 ^ 2 + 5 :=
  by exact ⟨11, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 97 * (p + 1) ∧ p + 97 ≤ 97 ^ 2 + 5 :=
  by exact ⟨149, 14549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 98 * (p + 1) ∧ p + 98 ≤ 98 ^ 2 + 5 :=
  by exact ⟨59, 5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 99 * (p + 1) ∧ p + 99 ≤ 99 ^ 2 + 5 :=
  by exact ⟨29, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 100 * (p + 1) ∧ p + 100 ≤ 100 ^ 2 + 5 :=
  by exact ⟨5, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 101 * (p + 1) ∧ p + 101 ≤ 101 ^ 2 + 5 :=
  by exact ⟨41, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 102 * (p + 1) ∧ p + 102 ≤ 102 ^ 2 + 5 :=
  by exact ⟨269, 27539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 103 * (p + 1) ∧ p + 103 ≤ 103 ^ 2 + 5 :=
  by exact ⟨5, 617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 104 * (p + 1) ∧ p + 104 ≤ 104 ^ 2 + 5 :=
  by exact ⟨17, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 105 * (p + 1) ∧ p + 105 ≤ 105 ^ 2 + 5 :=
  by exact ⟨3, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 106 * (p + 1) ∧ p + 106 ≤ 106 ^ 2 + 5 :=
  by exact ⟨59, 6359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 107 * (p + 1) ∧ p + 107 ≤ 107 ^ 2 + 5 :=
  by exact ⟨5, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 108 * (p + 1) ∧ p + 108 ≤ 108 ^ 2 + 5 :=
  by exact ⟨3, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 109 * (p + 1) ∧ p + 109 ≤ 109 ^ 2 + 5 :=
  by exact ⟨101, 11117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 110 * (p + 1) ∧ p + 110 ≤ 110 ^ 2 + 5 :=
  by exact ⟨5, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 111 * (p + 1) ∧ p + 111 ≤ 111 ^ 2 + 5 :=
  by exact ⟨17, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 112 * (p + 1) ∧ p + 112 ≤ 112 ^ 2 + 5 :=
  by exact ⟨29, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 113 * (p + 1) ∧ p + 113 ≤ 113 ^ 2 + 5 :=
  by exact ⟨29, 3389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 114 * (p + 1) ∧ p + 114 ≤ 114 ^ 2 + 5 :=
  by exact ⟨41, 4787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 115 * (p + 1) ∧ p + 115 ≤ 115 ^ 2 + 5 :=
  by exact ⟨821, 94529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 116 * (p + 1) ∧ p + 116 ≤ 116 ^ 2 + 5 :=
  by exact ⟨17, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 117 * (p + 1) ∧ p + 117 ≤ 117 ^ 2 + 5 :=
  by exact ⟨179, 21059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 118 * (p + 1) ∧ p + 118 ≤ 118 ^ 2 + 5 :=
  by exact ⟨29, 3539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 119 * (p + 1) ∧ p + 119 ≤ 119 ^ 2 + 5 :=
  by exact ⟨11, 1427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 120 * (p + 1) ∧ p + 120 ≤ 120 ^ 2 + 5 :=
  by exact ⟨101, 12239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 121 * (p + 1) ∧ p + 121 ≤ 121 ^ 2 + 5 :=
  by exact ⟨11, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 122 * (p + 1) ∧ p + 122 ≤ 122 ^ 2 + 5 :=
  by exact ⟨269, 32939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 123 * (p + 1) ∧ p + 123 ≤ 123 ^ 2 + 5 :=
  by exact ⟨1949, 239849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 124 * (p + 1) ∧ p + 124 ≤ 124 ^ 2 + 5 :=
  by exact ⟨11, 1487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 125 * (p + 1) ∧ p + 125 ≤ 125 ^ 2 + 5 :=
  by exact ⟨71, 8999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 126 * (p + 1) ∧ p + 126 ≤ 126 ^ 2 + 5 :=
  by exact ⟨17, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 127 * (p + 1) ∧ p + 127 ≤ 127 ^ 2 + 5 :=
  by exact ⟨179, 22859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 128 * (p + 1) ∧ p + 128 ≤ 128 ^ 2 + 5 :=
  by exact ⟨179, 23039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 129 * (p + 1) ∧ p + 129 ≤ 129 ^ 2 + 5 :=
  by exact ⟨41, 5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 130 * (p + 1) ∧ p + 130 ≤ 130 ^ 2 + 5 :=
  by exact ⟨17, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 131 * (p + 1) ∧ p + 131 ≤ 131 ^ 2 + 5 :=
  by exact ⟨29, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 132 * (p + 1) ∧ p + 132 ≤ 132 ^ 2 + 5 :=
  by exact ⟨419, 55439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 133 * (p + 1) ∧ p + 133 ≤ 133 ^ 2 + 5 :=
  by exact ⟨1619, 215459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 134 * (p + 1) ∧ p + 134 ≤ 134 ^ 2 + 5 :=
  by exact ⟨11, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 135 * (p + 1) ∧ p + 135 ≤ 135 ^ 2 + 5 :=
  by exact ⟨5, 809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 136 * (p + 1) ∧ p + 136 ≤ 136 ^ 2 + 5 :=
  by exact ⟨191, 26111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 137 * (p + 1) ∧ p + 137 ≤ 137 ^ 2 + 5 :=
  by exact ⟨5, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 138 * (p + 1) ∧ p + 138 ≤ 138 ^ 2 + 5 :=
  by exact ⟨5, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 139 * (p + 1) ∧ p + 139 ≤ 139 ^ 2 + 5 :=
  by exact ⟨11, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 140 * (p + 1) ∧ p + 140 ≤ 140 ^ 2 + 5 :=
  by exact ⟨41, 5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 141 * (p + 1) ∧ p + 141 ≤ 141 ^ 2 + 5 :=
  by exact ⟨29, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 142 * (p + 1) ∧ p + 142 ≤ 142 ^ 2 + 5 :=
  by exact ⟨29, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 143 * (p + 1) ∧ p + 143 ≤ 143 ^ 2 + 5 :=
  by exact ⟨5, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 144 * (p + 1) ∧ p + 144 ≤ 144 ^ 2 + 5 :=
  by exact ⟨17, 2591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 145 * (p + 1) ∧ p + 145 ≤ 145 ^ 2 + 5 :=
  by exact ⟨41, 6089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 146 * (p + 1) ∧ p + 146 ≤ 146 ^ 2 + 5 :=
  by exact ⟨41, 6131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 147 * (p + 1) ∧ p + 147 ≤ 147 ^ 2 + 5 :=
  by exact ⟨5, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 148 * (p + 1) ∧ p + 148 ≤ 148 ^ 2 + 5 :=
  by exact ⟨599, 88799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 149 * (p + 1) ∧ p + 149 ≤ 149 ^ 2 + 5 :=
  by exact ⟨11, 1787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = 150 * (p + 1) ∧ p + 150 ≤ 150 ^ 2 + 5 :=
  by exact ⟨3, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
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
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_21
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
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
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
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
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
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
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
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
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
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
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
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) :
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5 := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_150 n h141 hN

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a258811_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a258811_R1_H1_R1
