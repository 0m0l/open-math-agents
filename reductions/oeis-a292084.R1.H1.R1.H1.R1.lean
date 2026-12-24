import OMAReductions.R_oeis_a292084_R1_H1_R1
import Mathlib

/-
  Explicit witnesses for even n with 2 ≤ n ≤ 300 of H1 of oeis-a292084.R1.H1.R1.
  The leftover is the same statement for even n > 300.
-/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1

private theorem exists_2 (hm : 2 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 2 - 1) * q :=
  ⟨7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hm : 3 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 3 - 1) * q :=
  by omega
private theorem exists_4 (hm : 4 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 4 - 1) * q :=
  ⟨17, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hm : 5 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 5 - 1) * q :=
  by omega
private theorem exists_6 (hm : 6 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 6 - 1) * q :=
  ⟨71, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hm : 7 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 7 - 1) * q :=
  by omega
private theorem exists_8 (hm : 8 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 8 - 1) * q :=
  ⟨37, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hm : 9 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 9 - 1) * q :=
  by omega
private theorem exists_10 (hm : 10 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 10 - 1) * q :=
  ⟨47, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hm : 11 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 11 - 1) * q :=
  by omega
private theorem exists_12 (hm : 12 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 12 - 1) * q :=
  ⟨149, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hm : 13 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 13 - 1) * q :=
  by omega
private theorem exists_14 (hm : 14 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 14 - 1) * q :=
  ⟨67, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hm : 15 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 15 - 1) * q :=
  by omega
private theorem exists_16 (hm : 16 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 16 - 1) * q :=
  ⟨263, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hm : 17 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 17 - 1) * q :=
  by omega
private theorem exists_18 (hm : 18 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 18 - 1) * q :=
  ⟨227, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hm : 19 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 19 - 1) * q :=
  by omega
private theorem exists_20 (hm : 20 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 20 - 1) * q :=
  ⟨97, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hm : 21 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 21 - 1) * q :=
  by omega
private theorem exists_22 (hm : 22 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 22 - 1) * q :=
  ⟨107, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hm : 23 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 23 - 1) * q :=
  by omega
private theorem exists_24 (hm : 24 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 24 - 1) * q :=
  ⟨1433, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hm : 25 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 25 - 1) * q :=
  by omega
private theorem exists_26 (hm : 26 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 26 - 1) * q :=
  ⟨127, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hm : 27 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 27 - 1) * q :=
  by omega
private theorem exists_28 (hm : 28 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 28 - 1) * q :=
  ⟨137, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hm : 29 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 29 - 1) * q :=
  by omega
private theorem exists_30 (hm : 30 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 30 - 1) * q :=
  ⟨383, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hm : 31 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 31 - 1) * q :=
  by omega
private theorem exists_32 (hm : 32 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 32 - 1) * q :=
  ⟨157, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hm : 33 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 33 - 1) * q :=
  by omega
private theorem exists_34 (hm : 34 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 34 - 1) * q :=
  ⟨167, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hm : 35 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 35 - 1) * q :=
  by omega
private theorem exists_36 (hm : 36 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 36 - 1) * q :=
  ⟨461, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hm : 37 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 37 - 1) * q :=
  by omega
private theorem exists_38 (hm : 38 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 38 - 1) * q :=
  ⟨487, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hm : 39 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 39 - 1) * q :=
  by omega
private theorem exists_40 (hm : 40 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 40 - 1) * q :=
  ⟨197, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hm : 41 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 41 - 1) * q :=
  by omega
private theorem exists_42 (hm : 42 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 42 - 1) * q :=
  ⟨2531, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hm : 43 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 43 - 1) * q :=
  by omega
private theorem exists_44 (hm : 44 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 44 - 1) * q :=
  ⟨739, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hm : 45 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 45 - 1) * q :=
  by omega
private theorem exists_46 (hm : 46 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 46 - 1) * q :=
  ⟨227, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hm : 47 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 47 - 1) * q :=
  by omega
private theorem exists_48 (hm : 48 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 48 - 1) * q :=
  ⟨617, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hm : 49 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 49 - 1) * q :=
  by omega
private theorem exists_50 (hm : 50 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 50 - 1) * q :=
  ⟨643, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hm : 51 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 51 - 1) * q :=
  by omega
private theorem exists_52 (hm : 52 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 52 - 1) * q :=
  ⟨257, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hm : 53 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 53 - 1) * q :=
  by omega
private theorem exists_54 (hm : 54 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 54 - 1) * q :=
  ⟨1979, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hm : 55 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 55 - 1) * q :=
  by omega
private theorem exists_56 (hm : 56 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 56 - 1) * q :=
  ⟨277, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hm : 57 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 57 - 1) * q :=
  by omega
private theorem exists_58 (hm : 58 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 58 - 1) * q :=
  ⟨977, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hm : 59 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 59 - 1) * q :=
  by omega
private theorem exists_60 (hm : 60 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 60 - 1) * q :=
  ⟨773, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hm : 61 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 61 - 1) * q :=
  by omega
private theorem exists_62 (hm : 62 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 62 - 1) * q :=
  ⟨307, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hm : 63 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 63 - 1) * q :=
  by omega
private theorem exists_64 (hm : 64 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 64 - 1) * q :=
  ⟨317, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hm : 65 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 65 - 1) * q :=
  by omega
private theorem exists_66 (hm : 66 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 66 - 1) * q :=
  ⟨2423, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hm : 67 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 67 - 1) * q :=
  by omega
private theorem exists_68 (hm : 68 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 68 - 1) * q :=
  ⟨337, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hm : 69 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 69 - 1) * q :=
  by omega
private theorem exists_70 (hm : 70 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 70 - 1) * q :=
  ⟨347, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hm : 71 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 71 - 1) * q :=
  by omega
private theorem exists_72 (hm : 72 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 72 - 1) * q :=
  ⟨929, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hm : 73 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 73 - 1) * q :=
  by omega
private theorem exists_74 (hm : 74 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 74 - 1) * q :=
  ⟨367, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hm : 75 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 75 - 1) * q :=
  by omega
private theorem exists_76 (hm : 76 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 76 - 1) * q :=
  ⟨1283, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hm : 77 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 77 - 1) * q :=
  by omega
private theorem exists_78 (hm : 78 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 78 - 1) * q :=
  ⟨5657, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hm : 79 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 79 - 1) * q :=
  by omega
private theorem exists_80 (hm : 80 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 80 - 1) * q :=
  ⟨397, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hm : 81 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 81 - 1) * q :=
  by omega
private theorem exists_82 (hm : 82 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 82 - 1) * q :=
  ⟨7253, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hm : 83 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 83 - 1) * q :=
  by omega
private theorem exists_84 (hm : 84 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 84 - 1) * q :=
  ⟨3089, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hm : 85 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 85 - 1) * q :=
  by omega
private theorem exists_86 (hm : 86 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 86 - 1) * q :=
  ⟨1453, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hm : 87 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 87 - 1) * q :=
  by omega
private theorem exists_88 (hm : 88 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 88 - 1) * q :=
  ⟨1487, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hm : 89 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 89 - 1) * q :=
  by omega
private theorem exists_90 (hm : 90 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 90 - 1) * q :=
  ⟨1163, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hm : 91 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 91 - 1) * q :=
  by omega
private theorem exists_92 (hm : 92 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 92 - 1) * q :=
  ⟨457, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hm : 93 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 93 - 1) * q :=
  by omega
private theorem exists_94 (hm : 94 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 94 - 1) * q :=
  ⟨467, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hm : 95 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 95 - 1) * q :=
  by omega
private theorem exists_96 (hm : 96 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 96 - 1) * q :=
  ⟨3533, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hm : 97 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 97 - 1) * q :=
  by omega
private theorem exists_98 (hm : 98 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 98 - 1) * q :=
  ⟨487, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hm : 99 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 99 - 1) * q :=
  by omega
private theorem exists_100 (hm : 100 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 100 - 1) * q :=
  ⟨4079, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hm : 101 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 101 - 1) * q :=
  by omega
private theorem exists_102 (hm : 102 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 102 - 1) * q :=
  ⟨1319, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hm : 103 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 103 - 1) * q :=
  by omega
private theorem exists_104 (hm : 104 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 104 - 1) * q :=
  ⟨1759, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hm : 105 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 105 - 1) * q :=
  by omega
private theorem exists_106 (hm : 106 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 106 - 1) * q :=
  ⟨5591, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hm : 107 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 107 - 1) * q :=
  by omega
private theorem exists_108 (hm : 108 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 108 - 1) * q :=
  ⟨10427, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hm : 109 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 109 - 1) * q :=
  by omega
private theorem exists_110 (hm : 110 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 110 - 1) * q :=
  ⟨547, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hm : 111 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 111 - 1) * q :=
  by omega
private theorem exists_112 (hm : 112 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 112 - 1) * q :=
  ⟨557, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hm : 113 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 113 - 1) * q :=
  by omega
private theorem exists_114 (hm : 114 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 114 - 1) * q :=
  ⟨20543, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hm : 115 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 115 - 1) * q :=
  by omega
private theorem exists_116 (hm : 116 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 116 - 1) * q :=
  ⟨577, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hm : 117 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 117 - 1) * q :=
  by omega
private theorem exists_118 (hm : 118 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 118 - 1) * q :=
  ⟨587, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hm : 119 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 119 - 1) * q :=
  by omega
private theorem exists_120 (hm : 120 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 120 - 1) * q :=
  ⟨1553, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hm : 121 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 121 - 1) * q :=
  by omega
private theorem exists_122 (hm : 122 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 122 - 1) * q :=
  ⟨607, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hm : 123 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 123 - 1) * q :=
  by omega
private theorem exists_124 (hm : 124 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 124 - 1) * q :=
  ⟨617, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hm : 125 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 125 - 1) * q :=
  by omega
private theorem exists_126 (hm : 126 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 126 - 1) * q :=
  ⟨4643, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hm : 127 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 127 - 1) * q :=
  by omega
private theorem exists_128 (hm : 128 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 128 - 1) * q :=
  ⟨1657, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hm : 129 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 129 - 1) * q :=
  by omega
private theorem exists_130 (hm : 130 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 130 - 1) * q :=
  ⟨647, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hm : 131 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 131 - 1) * q :=
  by omega
private theorem exists_132 (hm : 132 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 132 - 1) * q :=
  ⟨1709, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hm : 133 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 133 - 1) * q :=
  by omega
private theorem exists_134 (hm : 134 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 134 - 1) * q :=
  ⟨2269, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hm : 135 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 135 - 1) * q :=
  by omega
private theorem exists_136 (hm : 136 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 136 - 1) * q :=
  ⟨677, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hm : 137 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 137 - 1) * q :=
  by omega
private theorem exists_138 (hm : 138 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 138 - 1) * q :=
  ⟨1787, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hm : 139 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 139 - 1) * q :=
  by omega
private theorem exists_140 (hm : 140 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 140 - 1) * q :=
  ⟨2371, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hm : 141 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 141 - 1) * q :=
  by omega
private theorem exists_142 (hm : 142 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 142 - 1) * q :=
  ⟨5801, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hm : 143 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 143 - 1) * q :=
  by omega
private theorem exists_144 (hm : 144 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 144 - 1) * q :=
  ⟨5309, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hm : 145 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 145 - 1) * q :=
  by omega
private theorem exists_146 (hm : 146 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 146 - 1) * q :=
  ⟨727, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hm : 147 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 147 - 1) * q :=
  by omega
private theorem exists_148 (hm : 148 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 148 - 1) * q :=
  ⟨6047, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hm : 149 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 149 - 1) * q :=
  by omega
private theorem exists_150 (hm : 150 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 150 - 1) * q :=
  ⟨5531, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (hm : 151 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 151 - 1) * q :=
  by omega
private theorem exists_152 (hm : 152 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 152 - 1) * q :=
  ⟨757, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hm : 153 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 153 - 1) * q :=
  by omega
private theorem exists_154 (hm : 154 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 154 - 1) * q :=
  ⟨2609, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hm : 155 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 155 - 1) * q :=
  by omega
private theorem exists_156 (hm : 156 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 156 - 1) * q :=
  ⟨11351, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hm : 157 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 157 - 1) * q :=
  by omega
private theorem exists_158 (hm : 158 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 158 - 1) * q :=
  ⟨787, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hm : 159 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 159 - 1) * q :=
  by omega
private theorem exists_160 (hm : 160 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 160 - 1) * q :=
  ⟨797, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (hm : 161 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 161 - 1) * q :=
  by omega
private theorem exists_162 (hm : 162 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 162 - 1) * q :=
  ⟨2099, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hm : 163 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 163 - 1) * q :=
  by omega
private theorem exists_164 (hm : 164 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 164 - 1) * q :=
  ⟨6703, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hm : 165 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 165 - 1) * q :=
  by omega
private theorem exists_166 (hm : 166 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 166 - 1) * q :=
  ⟨827, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hm : 167 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 167 - 1) * q :=
  by omega
private theorem exists_168 (hm : 168 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 168 - 1) * q :=
  ⟨6197, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (hm : 169 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 169 - 1) * q :=
  by omega
private theorem exists_170 (hm : 170 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 170 - 1) * q :=
  ⟨2203, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hm : 171 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 171 - 1) * q :=
  by omega
private theorem exists_172 (hm : 172 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 172 - 1) * q :=
  ⟨857, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hm : 173 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 173 - 1) * q :=
  by omega
private theorem exists_174 (hm : 174 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 174 - 1) * q :=
  ⟨16829, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hm : 175 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 175 - 1) * q :=
  by omega
private theorem exists_176 (hm : 176 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 176 - 1) * q :=
  ⟨877, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hm : 177 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 177 - 1) * q :=
  by omega
private theorem exists_178 (hm : 178 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 178 - 1) * q :=
  ⟨887, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hm : 179 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 179 - 1) * q :=
  by omega
private theorem exists_180 (hm : 180 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 180 - 1) * q :=
  ⟨2333, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (hm : 181 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 181 - 1) * q :=
  by omega
private theorem exists_182 (hm : 182 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 182 - 1) * q :=
  ⟨907, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hm : 183 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 183 - 1) * q :=
  by omega
private theorem exists_184 (hm : 184 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 184 - 1) * q :=
  ⟨3119, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hm : 185 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 185 - 1) * q :=
  by omega
private theorem exists_186 (hm : 186 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 186 - 1) * q :=
  ⟨2411, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (hm : 187 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 187 - 1) * q :=
  by omega
private theorem exists_188 (hm : 188 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 188 - 1) * q :=
  ⟨937, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hm : 189 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 189 - 1) * q :=
  by omega
private theorem exists_190 (hm : 190 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 190 - 1) * q :=
  ⟨947, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hm : 191 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 191 - 1) * q :=
  by omega
private theorem exists_192 (hm : 192 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 192 - 1) * q :=
  ⟨11681, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (hm : 193 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 193 - 1) * q :=
  by omega
private theorem exists_194 (hm : 194 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 194 - 1) * q :=
  ⟨967, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hm : 195 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 195 - 1) * q :=
  by omega
private theorem exists_196 (hm : 196 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 196 - 1) * q :=
  ⟨977, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (hm : 197 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 197 - 1) * q :=
  by omega
private theorem exists_198 (hm : 198 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 198 - 1) * q :=
  ⟨7307, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (hm : 199 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 199 - 1) * q :=
  by omega
private theorem exists_200 (hm : 200 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 200 - 1) * q :=
  ⟨997, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (hm : 201 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 201 - 1) * q :=
  by omega
private theorem exists_202 (hm : 202 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 202 - 1) * q :=
  ⟨5843, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hm : 203 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 203 - 1) * q :=
  by omega
private theorem exists_204 (hm : 204 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 204 - 1) * q :=
  ⟨7529, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hm : 205 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 205 - 1) * q :=
  by omega
private theorem exists_206 (hm : 206 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 206 - 1) * q :=
  ⟨2671, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hm : 207 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 207 - 1) * q :=
  by omega
private theorem exists_208 (hm : 208 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 208 - 1) * q :=
  ⟨3527, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (hm : 209 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 209 - 1) * q :=
  by omega
private theorem exists_210 (hm : 210 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 210 - 1) * q :=
  ⟨40433, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (hm : 211 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 211 - 1) * q :=
  by omega
private theorem exists_212 (hm : 212 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 212 - 1) * q :=
  ⟨2749, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (hm : 213 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 213 - 1) * q :=
  by omega
private theorem exists_214 (hm : 214 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 214 - 1) * q :=
  ⟨8753, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hm : 215 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 215 - 1) * q :=
  by omega
private theorem exists_216 (hm : 216 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 216 - 1) * q :=
  ⟨2801, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (hm : 217 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 217 - 1) * q :=
  by omega
private theorem exists_218 (hm : 218 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 218 - 1) * q :=
  ⟨1087, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hm : 219 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 219 - 1) * q :=
  by omega
private theorem exists_220 (hm : 220 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 220 - 1) * q :=
  ⟨1097, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (hm : 221 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 221 - 1) * q :=
  by omega
private theorem exists_222 (hm : 222 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 222 - 1) * q :=
  ⟨2879, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hm : 223 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 223 - 1) * q :=
  by omega
private theorem exists_224 (hm : 224 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 224 - 1) * q :=
  ⟨1117, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (hm : 225 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 225 - 1) * q :=
  by omega
private theorem exists_226 (hm : 226 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 226 - 1) * q :=
  ⟨3833, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hm : 227 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 227 - 1) * q :=
  by omega
private theorem exists_228 (hm : 228 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 228 - 1) * q :=
  ⟨2957, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hm : 229 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 229 - 1) * q :=
  by omega
private theorem exists_230 (hm : 230 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 230 - 1) * q :=
  ⟨12163, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hm : 231 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 231 - 1) * q :=
  by omega
private theorem exists_232 (hm : 232 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 232 - 1) * q :=
  ⟨9491, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (hm : 233 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 233 - 1) * q :=
  by omega
private theorem exists_234 (hm : 234 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 234 - 1) * q :=
  ⟨14243, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hm : 235 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 235 - 1) * q :=
  by omega
private theorem exists_236 (hm : 236 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 236 - 1) * q :=
  ⟨3061, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (hm : 237 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 237 - 1) * q :=
  by omega
private theorem exists_238 (hm : 238 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 238 - 1) * q :=
  ⟨1187, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hm : 239 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 239 - 1) * q :=
  by omega
private theorem exists_240 (hm : 240 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 240 - 1) * q :=
  ⟨8861, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (hm : 241 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 241 - 1) * q :=
  by omega
private theorem exists_242 (hm : 242 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 242 - 1) * q :=
  ⟨9901, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (hm : 243 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 243 - 1) * q :=
  by omega
private theorem exists_244 (hm : 244 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 244 - 1) * q :=
  ⟨1217, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (hm : 245 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 245 - 1) * q :=
  by omega
private theorem exists_246 (hm : 246 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 246 - 1) * q :=
  ⟨3191, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (hm : 247 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 247 - 1) * q :=
  by omega
private theorem exists_248 (hm : 248 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 248 - 1) * q :=
  ⟨1237, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hm : 249 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 249 - 1) * q :=
  by omega
private theorem exists_250 (hm : 250 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 250 - 1) * q :=
  ⟨4241, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hm : 251 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 251 - 1) * q :=
  by omega
private theorem exists_252 (hm : 252 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 252 - 1) * q :=
  ⟨48539, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (hm : 253 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 253 - 1) * q :=
  by omega
private theorem exists_254 (hm : 254 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 254 - 1) * q :=
  ⟨7351, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hm : 255 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 255 - 1) * q :=
  by omega
private theorem exists_256 (hm : 256 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 256 - 1) * q :=
  ⟨1277, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (hm : 257 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 257 - 1) * q :=
  by omega
private theorem exists_258 (hm : 258 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 258 - 1) * q :=
  ⟨3347, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hm : 259 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 259 - 1) * q :=
  by omega
private theorem exists_260 (hm : 260 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 260 - 1) * q :=
  ⟨1297, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hm : 261 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 261 - 1) * q :=
  by omega
private theorem exists_262 (hm : 262 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 262 - 1) * q :=
  ⟨1307, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (hm : 263 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 263 - 1) * q :=
  by omega
private theorem exists_264 (hm : 264 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 264 - 1) * q :=
  ⟨9749, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (hm : 265 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 265 - 1) * q :=
  by omega
private theorem exists_266 (hm : 266 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 266 - 1) * q :=
  ⟨1327, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hm : 267 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 267 - 1) * q :=
  by omega
private theorem exists_268 (hm : 268 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 268 - 1) * q :=
  ⟨4547, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hm : 269 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 269 - 1) * q :=
  by omega
private theorem exists_270 (hm : 270 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 270 - 1) * q :=
  ⟨26141, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (hm : 271 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 271 - 1) * q :=
  by omega
private theorem exists_272 (hm : 272 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 272 - 1) * q :=
  ⟨3529, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (hm : 273 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 273 - 1) * q :=
  by omega
private theorem exists_274 (hm : 274 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 274 - 1) * q :=
  ⟨1367, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hm : 275 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 275 - 1) * q :=
  by omega
private theorem exists_276 (hm : 276 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 276 - 1) * q :=
  ⟨3581, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (hm : 277 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 277 - 1) * q :=
  by omega
private theorem exists_278 (hm : 278 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 278 - 1) * q :=
  ⟨3607, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hm : 279 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 279 - 1) * q :=
  by omega
private theorem exists_280 (hm : 280 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 280 - 1) * q :=
  ⟨4751, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (hm : 281 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 281 - 1) * q :=
  by omega
private theorem exists_282 (hm : 282 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 282 - 1) * q :=
  ⟨3659, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (hm : 283 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 283 - 1) * q :=
  by omega
private theorem exists_284 (hm : 284 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 284 - 1) * q :=
  ⟨8221, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hm : 285 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 285 - 1) * q :=
  by omega
private theorem exists_286 (hm : 286 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 286 - 1) * q :=
  ⟨1427, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hm : 287 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 287 - 1) * q :=
  by omega
private theorem exists_288 (hm : 288 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 288 - 1) * q :=
  ⟨31337, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (hm : 289 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 289 - 1) * q :=
  by omega
private theorem exists_290 (hm : 290 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 290 - 1) * q :=
  ⟨1447, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (hm : 291 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 291 - 1) * q :=
  by omega
private theorem exists_292 (hm : 292 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 292 - 1) * q :=
  ⟨25943, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (hm : 293 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 293 - 1) * q :=
  by omega
private theorem exists_294 (hm : 294 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 294 - 1) * q :=
  ⟨10859, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (hm : 295 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 295 - 1) * q :=
  by omega
private theorem exists_296 (hm : 296 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 296 - 1) * q :=
  ⟨5023, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (hm : 297 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 297 - 1) * q :=
  by omega
private theorem exists_298 (hm : 298 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 298 - 1) * q :=
  ⟨1487, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hm : 299 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 299 - 1) * q :=
  by omega
private theorem exists_300 (hm : 300 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 300 - 1) * q :=
  ⟨18269, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_2 hm
  · exact exists_3 hm
  · exact exists_4 hm
  · exact exists_5 hm
  · exact exists_6 hm
  · exact exists_7 hm
  · exact exists_8 hm
  · exact exists_9 hm
  · exact exists_10 hm
  · exact exists_11 hm
  · exact exists_12 hm
  · exact exists_13 hm
  · exact exists_14 hm
  · exact exists_15 hm
  · exact exists_16 hm
  · exact exists_17 hm
  · exact exists_18 hm
  · exact exists_19 hm
  · exact exists_20 hm
  · exact exists_21 hm
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_22 hm
  · exact exists_23 hm
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
  · exact exists_27 hm
  · exact exists_28 hm
  · exact exists_29 hm
  · exact exists_30 hm
  · exact exists_31 hm
  · exact exists_32 hm
  · exact exists_33 hm
  · exact exists_34 hm
  · exact exists_35 hm
  · exact exists_36 hm
  · exact exists_37 hm
  · exact exists_38 hm
  · exact exists_39 hm
  · exact exists_40 hm
  · exact exists_41 hm
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_42 hm
  · exact exists_43 hm
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
  · exact exists_47 hm
  · exact exists_48 hm
  · exact exists_49 hm
  · exact exists_50 hm
  · exact exists_51 hm
  · exact exists_52 hm
  · exact exists_53 hm
  · exact exists_54 hm
  · exact exists_55 hm
  · exact exists_56 hm
  · exact exists_57 hm
  · exact exists_58 hm
  · exact exists_59 hm
  · exact exists_60 hm
  · exact exists_61 hm
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_62 hm
  · exact exists_63 hm
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
  · exact exists_69 hm
  · exact exists_70 hm
  · exact exists_71 hm
  · exact exists_72 hm
  · exact exists_73 hm
  · exact exists_74 hm
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
  · exact exists_80 hm
  · exact exists_81 hm
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_82 hm
  · exact exists_83 hm
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
  · exact exists_89 hm
  · exact exists_90 hm
  · exact exists_91 hm
  · exact exists_92 hm
  · exact exists_93 hm
  · exact exists_94 hm
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
  · exact exists_100 hm
  · exact exists_101 hm
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_102 hm
  · exact exists_103 hm
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
  · exact exists_121 hm
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_122 hm
  · exact exists_123 hm
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
  · exact exists_141 hm
private theorem exists_block_142_161 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 161) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_142 hm
  · exact exists_143 hm
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
  · exact exists_160 hm
  · exact exists_161 hm
private theorem exists_block_162_181 (n : ℕ) (hlo : 162 ≤ n) (hhi : n ≤ 181) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
  · exact exists_167 hm
  · exact exists_168 hm
  · exact exists_169 hm
  · exact exists_170 hm
  · exact exists_171 hm
  · exact exists_172 hm
  · exact exists_173 hm
  · exact exists_174 hm
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
  · exact exists_180 hm
  · exact exists_181 hm
private theorem exists_block_182_201 (n : ℕ) (hlo : 182 ≤ n) (hhi : n ≤ 201) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_182 hm
  · exact exists_183 hm
  · exact exists_184 hm
  · exact exists_185 hm
  · exact exists_186 hm
  · exact exists_187 hm
  · exact exists_188 hm
  · exact exists_189 hm
  · exact exists_190 hm
  · exact exists_191 hm
  · exact exists_192 hm
  · exact exists_193 hm
  · exact exists_194 hm
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
  · exact exists_200 hm
  · exact exists_201 hm
private theorem exists_block_202_221 (n : ℕ) (hlo : 202 ≤ n) (hhi : n ≤ 221) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_202 hm
  · exact exists_203 hm
  · exact exists_204 hm
  · exact exists_205 hm
  · exact exists_206 hm
  · exact exists_207 hm
  · exact exists_208 hm
  · exact exists_209 hm
  · exact exists_210 hm
  · exact exists_211 hm
  · exact exists_212 hm
  · exact exists_213 hm
  · exact exists_214 hm
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
  · exact exists_220 hm
  · exact exists_221 hm
private theorem exists_block_222_241 (n : ℕ) (hlo : 222 ≤ n) (hhi : n ≤ 241) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_222 hm
  · exact exists_223 hm
  · exact exists_224 hm
  · exact exists_225 hm
  · exact exists_226 hm
  · exact exists_227 hm
  · exact exists_228 hm
  · exact exists_229 hm
  · exact exists_230 hm
  · exact exists_231 hm
  · exact exists_232 hm
  · exact exists_233 hm
  · exact exists_234 hm
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
  · exact exists_240 hm
  · exact exists_241 hm
private theorem exists_block_242_261 (n : ℕ) (hlo : 242 ≤ n) (hhi : n ≤ 261) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_242 hm
  · exact exists_243 hm
  · exact exists_244 hm
  · exact exists_245 hm
  · exact exists_246 hm
  · exact exists_247 hm
  · exact exists_248 hm
  · exact exists_249 hm
  · exact exists_250 hm
  · exact exists_251 hm
  · exact exists_252 hm
  · exact exists_253 hm
  · exact exists_254 hm
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
  · exact exists_260 hm
  · exact exists_261 hm
private theorem exists_block_262_281 (n : ℕ) (hlo : 262 ≤ n) (hhi : n ≤ 281) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_262 hm
  · exact exists_263 hm
  · exact exists_264 hm
  · exact exists_265 hm
  · exact exists_266 hm
  · exact exists_267 hm
  · exact exists_268 hm
  · exact exists_269 hm
  · exact exists_270 hm
  · exact exists_271 hm
  · exact exists_272 hm
  · exact exists_273 hm
  · exact exists_274 hm
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
  · exact exists_280 hm
  · exact exists_281 hm
private theorem exists_block_282_300 (n : ℕ) (hlo : 282 ≤ n) (hhi : n ≤ 300) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_282 hm
  · exact exists_283 hm
  · exact exists_284 hm
  · exact exists_285 hm
  · exact exists_286 hm
  · exact exists_287 hm
  · exact exists_288 hm
  · exact exists_289 hm
  · exact exists_290 hm
  · exact exists_291 hm
  · exact exists_292 hm
  · exact exists_293 hm
  · exact exists_294 hm
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
  · exact exists_300 hm

private theorem exists_of_range (n : ℕ) (hlo : 2 ≤ n) (hN : n ≤ 300) (hm : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n hlo (Nat.lt_succ_iff.mp h22) hm
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) hm
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) hm
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) hm
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) hm
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) hm
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) hm
  rcases Nat.lt_or_ge n 162 with h162 | h162
  · exact exists_block_142_161 n h142 (Nat.lt_succ_iff.mp h162) hm
  rcases Nat.lt_or_ge n 182 with h182 | h182
  · exact exists_block_162_181 n h162 (Nat.lt_succ_iff.mp h182) hm
  rcases Nat.lt_or_ge n 202 with h202 | h202
  · exact exists_block_182_201 n h182 (Nat.lt_succ_iff.mp h202) hm
  rcases Nat.lt_or_ge n 222 with h222 | h222
  · exact exists_block_202_221 n h202 (Nat.lt_succ_iff.mp h222) hm
  rcases Nat.lt_or_ge n 242 with h242 | h242
  · exact exists_block_222_241 n h222 (Nat.lt_succ_iff.mp h242) hm
  rcases Nat.lt_or_ge n 262 with h262 | h262
  · exact exists_block_242_261 n h242 (Nat.lt_succ_iff.mp h262) hm
  rcases Nat.lt_or_ge n 282 with h282 | h282
  · exact exists_block_262_281 n h262 (Nat.lt_succ_iff.mp h282) hm
  exact exists_block_282_300 n h282 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi hm
  exact exists_of_range n (by omega) hhi hm

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hm
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hm
  · exact h1 n hlo h hm

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1
