import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2
import Mathlib

/-
  Every t with 8 ≤ t ≤ 200 satisfies binary Goldbach for 2 * t.
  The leftover is every t > 200.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1

private theorem exists_8 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 8 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 9 :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 10 :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 11 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 12 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 13 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 14 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 15 :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 16 :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 17 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 18 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 19 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 20 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 21 :=
  ⟨5, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 22 :=
  ⟨3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 23 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 24 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 25 :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 26 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 27 :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 28 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 29 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 30 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 31 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 32 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 33 :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 34 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 35 :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 36 :=
  ⟨5, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 37 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 38 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 39 :=
  ⟨5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 40 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 41 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 42 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 43 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 44 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 45 :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 46 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 47 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 48 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 49 :=
  ⟨19, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 50 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 51 :=
  ⟨5, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 52 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 53 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 54 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 55 :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 56 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 57 :=
  ⟨5, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 58 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 59 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 60 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 61 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 62 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 63 :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 64 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 65 :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 66 :=
  ⟨5, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 67 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 68 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 69 :=
  ⟨7, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 70 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 71 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 72 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 73 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 74 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 75 :=
  ⟨11, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 76 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 77 :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 78 :=
  ⟨5, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 79 :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 80 :=
  ⟨3, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 81 :=
  ⟨5, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 82 :=
  ⟨7, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 83 :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 84 :=
  ⟨5, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 85 :=
  ⟨3, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 86 :=
  ⟨5, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 87 :=
  ⟨7, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 88 :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 89 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 90 :=
  ⟨7, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 91 :=
  ⟨3, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 92 :=
  ⟨3, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 93 :=
  ⟨5, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 94 :=
  ⟨7, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 95 :=
  ⟨11, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 96 :=
  ⟨11, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 97 :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 98 :=
  ⟨3, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 99 :=
  ⟨5, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 100 :=
  ⟨3, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 101 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 102 :=
  ⟨5, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 103 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 104 :=
  ⟨11, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 105 :=
  ⟨11, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 106 :=
  ⟨13, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 107 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 108 :=
  ⟨5, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 109 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 110 :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 111 :=
  ⟨11, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 112 :=
  ⟨13, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 113 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 114 :=
  ⟨5, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 115 :=
  ⟨3, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 116 :=
  ⟨3, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 117 :=
  ⟨5, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 118 :=
  ⟨3, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 119 :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 120 :=
  ⟨7, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 121 :=
  ⟨3, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 122 :=
  ⟨3, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 123 :=
  ⟨5, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 124 :=
  ⟨7, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 125 :=
  ⟨11, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 126 :=
  ⟨11, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 127 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 128 :=
  ⟨5, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 129 :=
  ⟨7, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 130 :=
  ⟨3, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 132 :=
  ⟨7, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 133 :=
  ⟨3, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 134 :=
  ⟨5, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 135 :=
  ⟨7, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 136 :=
  ⟨3, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 137 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 138 :=
  ⟨5, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 139 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 140 :=
  ⟨3, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 141 :=
  ⟨5, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 142 :=
  ⟨3, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 143 :=
  ⟨3, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 144 :=
  ⟨5, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 145 :=
  ⟨7, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 146 :=
  ⟨11, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 147 :=
  ⟨11, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 148 :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 150 :=
  ⟨7, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 151 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 152 :=
  ⟨11, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 153 :=
  ⟨13, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 154 :=
  ⟨31, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 155 :=
  ⟨3, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 156 :=
  ⟨5, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 157 :=
  ⟨3, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 158 :=
  ⟨3, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 159 :=
  ⟨5, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 160 :=
  ⟨3, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 161 :=
  ⟨5, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 162 :=
  ⟨7, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 163 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 164 :=
  ⟨11, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 165 :=
  ⟨13, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 166 :=
  ⟨19, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 167 :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 168 :=
  ⟨5, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 169 :=
  ⟨7, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 170 :=
  ⟨3, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 171 :=
  ⟨5, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 172 :=
  ⟨7, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 173 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 174 :=
  ⟨11, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 175 :=
  ⟨3, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 176 :=
  ⟨3, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 177 :=
  ⟨5, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 178 :=
  ⟨3, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 179 :=
  ⟨5, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 180 :=
  ⟨7, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 181 :=
  ⟨3, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 182 :=
  ⟨5, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 183 :=
  ⟨7, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 184 :=
  ⟨19, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 185 :=
  ⟨3, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 186 :=
  ⟨5, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 187 :=
  ⟨7, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 188 :=
  ⟨3, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 189 :=
  ⟨5, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 190 :=
  ⟨7, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 191 :=
  ⟨3, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 192 :=
  ⟨5, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 193 :=
  ⟨3, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 194 :=
  ⟨5, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 195 :=
  ⟨7, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 196 :=
  ⟨3, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 197 :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 198 :=
  ⟨7, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 199 :=
  ⟨19, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 200 :=
  ⟨3, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_8_27 (t : ℕ) (hlo : 8 ≤ t) (hhi : t ≤ 27) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_27
private theorem exists_block_28_47 (t : ℕ) (hlo : 28 ≤ t) (hhi : t ≤ 47) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_47
private theorem exists_block_48_67 (t : ℕ) (hlo : 48 ≤ t) (hhi : t ≤ 67) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_67
private theorem exists_block_68_87 (t : ℕ) (hlo : 68 ≤ t) (hhi : t ≤ 87) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_87
private theorem exists_block_88_107 (t : ℕ) (hlo : 88 ≤ t) (hhi : t ≤ 107) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_107
private theorem exists_block_108_127 (t : ℕ) (hlo : 108 ≤ t) (hhi : t ≤ 127) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_127
private theorem exists_block_128_147 (t : ℕ) (hlo : 128 ≤ t) (hhi : t ≤ 147) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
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
  · exact exists_147
private theorem exists_block_148_167 (t : ℕ) (hlo : 148 ≤ t) (hhi : t ≤ 167) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
private theorem exists_block_168_187 (t : ℕ) (hlo : 168 ≤ t) (hhi : t ≤ 187) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
private theorem exists_block_188_200 (t : ℕ) (hlo : 188 ≤ t) (hhi : t ≤ 200) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200

private theorem exists_of_range (t : ℕ) (hn : 7 < t) (hN : t ≤ 200) :
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  rcases Nat.lt_or_ge t 28 with h28 | h28
  · exact exists_block_8_27 t (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h28)
  rcases Nat.lt_or_ge t 48 with h48 | h48
  · exact exists_block_28_47 t h28 (Nat.lt_succ_iff.mp h48)
  rcases Nat.lt_or_ge t 68 with h68 | h68
  · exact exists_block_48_67 t h48 (Nat.lt_succ_iff.mp h68)
  rcases Nat.lt_or_ge t 88 with h88 | h88
  · exact exists_block_68_87 t h68 (Nat.lt_succ_iff.mp h88)
  rcases Nat.lt_or_ge t 108 with h108 | h108
  · exact exists_block_88_107 t h88 (Nat.lt_succ_iff.mp h108)
  rcases Nat.lt_or_ge t 128 with h128 | h128
  · exact exists_block_108_127 t h108 (Nat.lt_succ_iff.mp h128)
  rcases Nat.lt_or_ge t 148 with h148 | h148
  · exact exists_block_128_147 t h128 (Nat.lt_succ_iff.mp h148)
  rcases Nat.lt_or_ge t 168 with h168 | h168
  · exact exists_block_148_167 t h148 (Nat.lt_succ_iff.mp h168)
  rcases Nat.lt_or_ge t 188 with h188 | h188
  · exact exists_block_168_187 t h168 (Nat.lt_succ_iff.mp h188)
  exact exists_block_188_200 t h188 hN

def H1 : Prop :=
  ∀ t : ℕ, 8 ≤ t → t ≤ 200 → ¬ t.Prime → ¬ (2 * t - 3).Prime → ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

def H2 : Prop :=
  ∀ t : ℕ, 200 < t → ¬ t.Prime → ¬ (2 * t - 3).Prime → ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

theorem H1_holds : H1 := by
  intro t ht hN _ _
  exact exists_of_range t (by omega) hN

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R2.H1 := by
  intro h1 h2 t ht hnp1 hnp2
  rcases Nat.lt_or_ge 200 t with h | h
  · exact h2 t h hnp1 hnp2
  · exact h1 t ht h hnp1 hnp2

end OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1
