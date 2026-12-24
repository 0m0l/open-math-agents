import OMAReductions.R_OeisA234642_conjecture_R3
import Mathlib

/-
  Explicit witnesses for 15 ≤ m ≤ 415 (m ≡ 3 mod 4) of H2 of OeisA234642.conjecture.R3.
  The leftover is the same statement for m > 415.
-/

namespace OMA.R_OeisA234642_conjecture_R3_H2_R1

private theorem exists_15 (hm : 15 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 15 :=
  ⟨5, 11, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hm : 16 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 16 :=
  by omega
private theorem exists_17 (hm : 17 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 17 :=
  by omega
private theorem exists_18 (hm : 18 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 18 :=
  by omega
private theorem exists_19 (hm : 19 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 19 :=
  ⟨7, 13, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hm : 20 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 20 :=
  by omega
private theorem exists_21 (hm : 21 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 21 :=
  by omega
private theorem exists_22 (hm : 22 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 22 :=
  by omega
private theorem exists_23 (hm : 23 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 23 :=
  ⟨5, 19, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hm : 24 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 24 :=
  by omega
private theorem exists_25 (hm : 25 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 25 :=
  by omega
private theorem exists_26 (hm : 26 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 26 :=
  by omega
private theorem exists_27 (hm : 27 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 27 :=
  ⟨5, 23, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hm : 28 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 28 :=
  by omega
private theorem exists_29 (hm : 29 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 29 :=
  by omega
private theorem exists_30 (hm : 30 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 30 :=
  by omega
private theorem exists_31 (hm : 31 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 31 :=
  ⟨13, 19, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hm : 32 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 32 :=
  by omega
private theorem exists_33 (hm : 33 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 33 :=
  by omega
private theorem exists_34 (hm : 34 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 34 :=
  by omega
private theorem exists_35 (hm : 35 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 35 :=
  ⟨5, 31, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hm : 36 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 36 :=
  by omega
private theorem exists_37 (hm : 37 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 37 :=
  by omega
private theorem exists_38 (hm : 38 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 38 :=
  by omega
private theorem exists_39 (hm : 39 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 39 :=
  ⟨11, 29, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hm : 40 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 40 :=
  by omega
private theorem exists_41 (hm : 41 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 41 :=
  by omega
private theorem exists_42 (hm : 42 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 42 :=
  by omega
private theorem exists_43 (hm : 43 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 43 :=
  ⟨7, 37, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hm : 44 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 44 :=
  by omega
private theorem exists_45 (hm : 45 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 45 :=
  by omega
private theorem exists_46 (hm : 46 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 46 :=
  by omega
private theorem exists_47 (hm : 47 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 47 :=
  ⟨5, 43, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hm : 48 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 48 :=
  by omega
private theorem exists_49 (hm : 49 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 49 :=
  by omega
private theorem exists_50 (hm : 50 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 50 :=
  by omega
private theorem exists_51 (hm : 51 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 51 :=
  ⟨5, 47, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hm : 52 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 52 :=
  by omega
private theorem exists_53 (hm : 53 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 53 :=
  by omega
private theorem exists_54 (hm : 54 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 54 :=
  by omega
private theorem exists_55 (hm : 55 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 55 :=
  ⟨13, 43, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hm : 56 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 56 :=
  by omega
private theorem exists_57 (hm : 57 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 57 :=
  by omega
private theorem exists_58 (hm : 58 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 58 :=
  by omega
private theorem exists_59 (hm : 59 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 59 :=
  ⟨7, 53, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hm : 60 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 60 :=
  by omega
private theorem exists_61 (hm : 61 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 61 :=
  by omega
private theorem exists_62 (hm : 62 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 62 :=
  by omega
private theorem exists_63 (hm : 63 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 63 :=
  ⟨5, 59, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hm : 64 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 64 :=
  by omega
private theorem exists_65 (hm : 65 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 65 :=
  by omega
private theorem exists_66 (hm : 66 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 66 :=
  by omega
private theorem exists_67 (hm : 67 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 67 :=
  ⟨7, 61, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hm : 68 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 68 :=
  by omega
private theorem exists_69 (hm : 69 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 69 :=
  by omega
private theorem exists_70 (hm : 70 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 70 :=
  by omega
private theorem exists_71 (hm : 71 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 71 :=
  ⟨5, 67, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hm : 72 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 72 :=
  by omega
private theorem exists_73 (hm : 73 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 73 :=
  by omega
private theorem exists_74 (hm : 74 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 74 :=
  by omega
private theorem exists_75 (hm : 75 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 75 :=
  ⟨5, 71, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hm : 76 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 76 :=
  by omega
private theorem exists_77 (hm : 77 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 77 :=
  by omega
private theorem exists_78 (hm : 78 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 78 :=
  by omega
private theorem exists_79 (hm : 79 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 79 :=
  ⟨7, 73, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hm : 80 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 80 :=
  by omega
private theorem exists_81 (hm : 81 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 81 :=
  by omega
private theorem exists_82 (hm : 82 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 82 :=
  by omega
private theorem exists_83 (hm : 83 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 83 :=
  ⟨5, 79, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hm : 84 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 84 :=
  by omega
private theorem exists_85 (hm : 85 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 85 :=
  by omega
private theorem exists_86 (hm : 86 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 86 :=
  by omega
private theorem exists_87 (hm : 87 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 87 :=
  ⟨5, 83, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hm : 88 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 88 :=
  by omega
private theorem exists_89 (hm : 89 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 89 :=
  by omega
private theorem exists_90 (hm : 90 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 90 :=
  by omega
private theorem exists_91 (hm : 91 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 91 :=
  ⟨13, 79, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hm : 92 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 92 :=
  by omega
private theorem exists_93 (hm : 93 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 93 :=
  by omega
private theorem exists_94 (hm : 94 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 94 :=
  by omega
private theorem exists_95 (hm : 95 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 95 :=
  ⟨7, 89, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hm : 96 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 96 :=
  by omega
private theorem exists_97 (hm : 97 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 97 :=
  by omega
private theorem exists_98 (hm : 98 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 98 :=
  by omega
private theorem exists_99 (hm : 99 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 99 :=
  ⟨11, 89, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hm : 100 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 100 :=
  by omega
private theorem exists_101 (hm : 101 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 101 :=
  by omega
private theorem exists_102 (hm : 102 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 102 :=
  by omega
private theorem exists_103 (hm : 103 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 103 :=
  ⟨7, 97, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hm : 104 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 104 :=
  by omega
private theorem exists_105 (hm : 105 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 105 :=
  by omega
private theorem exists_106 (hm : 106 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 106 :=
  by omega
private theorem exists_107 (hm : 107 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 107 :=
  ⟨5, 103, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hm : 108 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 108 :=
  by omega
private theorem exists_109 (hm : 109 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 109 :=
  by omega
private theorem exists_110 (hm : 110 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 110 :=
  by omega
private theorem exists_111 (hm : 111 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 111 :=
  ⟨5, 107, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hm : 112 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 112 :=
  by omega
private theorem exists_113 (hm : 113 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 113 :=
  by omega
private theorem exists_114 (hm : 114 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 114 :=
  by omega
private theorem exists_115 (hm : 115 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 115 :=
  ⟨7, 109, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hm : 116 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 116 :=
  by omega
private theorem exists_117 (hm : 117 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 117 :=
  by omega
private theorem exists_118 (hm : 118 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 118 :=
  by omega
private theorem exists_119 (hm : 119 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 119 :=
  ⟨7, 113, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 120 :=
  by omega
private theorem exists_121 (hm : 121 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 121 :=
  by omega
private theorem exists_122 (hm : 122 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 122 :=
  by omega
private theorem exists_123 (hm : 123 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 123 :=
  ⟨11, 113, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hm : 124 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 124 :=
  by omega
private theorem exists_125 (hm : 125 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 125 :=
  by omega
private theorem exists_126 (hm : 126 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 126 :=
  by omega
private theorem exists_127 (hm : 127 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 127 :=
  ⟨19, 109, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hm : 128 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 128 :=
  by omega
private theorem exists_129 (hm : 129 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 129 :=
  by omega
private theorem exists_130 (hm : 130 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 130 :=
  by omega
private theorem exists_131 (hm : 131 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 131 :=
  ⟨5, 127, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hm : 132 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 132 :=
  by omega
private theorem exists_133 (hm : 133 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 133 :=
  by omega
private theorem exists_134 (hm : 134 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 134 :=
  by omega
private theorem exists_135 (hm : 135 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 135 :=
  ⟨5, 131, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hm : 136 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 136 :=
  by omega
private theorem exists_137 (hm : 137 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 137 :=
  by omega
private theorem exists_138 (hm : 138 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 138 :=
  by omega
private theorem exists_139 (hm : 139 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 139 :=
  ⟨13, 127, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hm : 140 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 140 :=
  by omega
private theorem exists_141 (hm : 141 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 141 :=
  by omega
private theorem exists_142 (hm : 142 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 142 :=
  by omega
private theorem exists_143 (hm : 143 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 143 :=
  ⟨5, 139, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hm : 144 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 144 :=
  by omega
private theorem exists_145 (hm : 145 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 145 :=
  by omega
private theorem exists_146 (hm : 146 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 146 :=
  by omega
private theorem exists_147 (hm : 147 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 147 :=
  ⟨11, 137, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hm : 148 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 148 :=
  by omega
private theorem exists_149 (hm : 149 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 149 :=
  by omega
private theorem exists_150 (hm : 150 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 150 :=
  by omega
private theorem exists_151 (hm : 151 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 151 :=
  ⟨13, 139, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hm : 152 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 152 :=
  by omega
private theorem exists_153 (hm : 153 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 153 :=
  by omega
private theorem exists_154 (hm : 154 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 154 :=
  by omega
private theorem exists_155 (hm : 155 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 155 :=
  ⟨5, 151, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hm : 156 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 156 :=
  by omega
private theorem exists_157 (hm : 157 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 157 :=
  by omega
private theorem exists_158 (hm : 158 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 158 :=
  by omega
private theorem exists_159 (hm : 159 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 159 :=
  ⟨11, 149, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hm : 160 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 160 :=
  by omega
private theorem exists_161 (hm : 161 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 161 :=
  by omega
private theorem exists_162 (hm : 162 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 162 :=
  by omega
private theorem exists_163 (hm : 163 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 163 :=
  ⟨7, 157, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hm : 164 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 164 :=
  by omega
private theorem exists_165 (hm : 165 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 165 :=
  by omega
private theorem exists_166 (hm : 166 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 166 :=
  by omega
private theorem exists_167 (hm : 167 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 167 :=
  ⟨5, 163, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hm : 168 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 168 :=
  by omega
private theorem exists_169 (hm : 169 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 169 :=
  by omega
private theorem exists_170 (hm : 170 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 170 :=
  by omega
private theorem exists_171 (hm : 171 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 171 :=
  ⟨5, 167, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hm : 172 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 172 :=
  by omega
private theorem exists_173 (hm : 173 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 173 :=
  by omega
private theorem exists_174 (hm : 174 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 174 :=
  by omega
private theorem exists_175 (hm : 175 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 175 :=
  ⟨13, 163, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hm : 176 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 176 :=
  by omega
private theorem exists_177 (hm : 177 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 177 :=
  by omega
private theorem exists_178 (hm : 178 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 178 :=
  by omega
private theorem exists_179 (hm : 179 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 179 :=
  ⟨7, 173, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hm : 180 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 180 :=
  by omega
private theorem exists_181 (hm : 181 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 181 :=
  by omega
private theorem exists_182 (hm : 182 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 182 :=
  by omega
private theorem exists_183 (hm : 183 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 183 :=
  ⟨5, 179, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hm : 184 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 184 :=
  by omega
private theorem exists_185 (hm : 185 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 185 :=
  by omega
private theorem exists_186 (hm : 186 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 186 :=
  by omega
private theorem exists_187 (hm : 187 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 187 :=
  ⟨7, 181, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (hm : 188 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 188 :=
  by omega
private theorem exists_189 (hm : 189 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 189 :=
  by omega
private theorem exists_190 (hm : 190 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 190 :=
  by omega
private theorem exists_191 (hm : 191 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 191 :=
  ⟨11, 181, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hm : 192 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 192 :=
  by omega
private theorem exists_193 (hm : 193 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 193 :=
  by omega
private theorem exists_194 (hm : 194 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 194 :=
  by omega
private theorem exists_195 (hm : 195 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 195 :=
  ⟨5, 191, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (hm : 196 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 196 :=
  by omega
private theorem exists_197 (hm : 197 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 197 :=
  by omega
private theorem exists_198 (hm : 198 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 198 :=
  by omega
private theorem exists_199 (hm : 199 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 199 :=
  ⟨7, 193, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hm : 200 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 200 :=
  by omega
private theorem exists_201 (hm : 201 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 201 :=
  by omega
private theorem exists_202 (hm : 202 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 202 :=
  by omega
private theorem exists_203 (hm : 203 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 203 :=
  ⟨5, 199, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (hm : 204 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 204 :=
  by omega
private theorem exists_205 (hm : 205 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 205 :=
  by omega
private theorem exists_206 (hm : 206 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 206 :=
  by omega
private theorem exists_207 (hm : 207 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 207 :=
  ⟨11, 197, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (hm : 208 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 208 :=
  by omega
private theorem exists_209 (hm : 209 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 209 :=
  by omega
private theorem exists_210 (hm : 210 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 210 :=
  by omega
private theorem exists_211 (hm : 211 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 211 :=
  ⟨13, 199, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hm : 212 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 212 :=
  by omega
private theorem exists_213 (hm : 213 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 213 :=
  by omega
private theorem exists_214 (hm : 214 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 214 :=
  by omega
private theorem exists_215 (hm : 215 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 215 :=
  ⟨5, 211, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hm : 216 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 216 :=
  by omega
private theorem exists_217 (hm : 217 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 217 :=
  by omega
private theorem exists_218 (hm : 218 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 218 :=
  by omega
private theorem exists_219 (hm : 219 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 219 :=
  ⟨23, 197, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hm : 220 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 220 :=
  by omega
private theorem exists_221 (hm : 221 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 221 :=
  by omega
private theorem exists_222 (hm : 222 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 222 :=
  by omega
private theorem exists_223 (hm : 223 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 223 :=
  ⟨13, 211, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hm : 224 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 224 :=
  by omega
private theorem exists_225 (hm : 225 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 225 :=
  by omega
private theorem exists_226 (hm : 226 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 226 :=
  by omega
private theorem exists_227 (hm : 227 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 227 :=
  ⟨5, 223, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hm : 228 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 228 :=
  by omega
private theorem exists_229 (hm : 229 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 229 :=
  by omega
private theorem exists_230 (hm : 230 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 230 :=
  by omega
private theorem exists_231 (hm : 231 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 231 :=
  ⟨5, 227, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hm : 232 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 232 :=
  by omega
private theorem exists_233 (hm : 233 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 233 :=
  by omega
private theorem exists_234 (hm : 234 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 234 :=
  by omega
private theorem exists_235 (hm : 235 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 235 :=
  ⟨7, 229, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hm : 236 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 236 :=
  by omega
private theorem exists_237 (hm : 237 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 237 :=
  by omega
private theorem exists_238 (hm : 238 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 238 :=
  by omega
private theorem exists_239 (hm : 239 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 239 :=
  ⟨7, 233, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hm : 240 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 240 :=
  by omega
private theorem exists_241 (hm : 241 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 241 :=
  by omega
private theorem exists_242 (hm : 242 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 242 :=
  by omega
private theorem exists_243 (hm : 243 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 243 :=
  ⟨5, 239, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (hm : 244 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 244 :=
  by omega
private theorem exists_245 (hm : 245 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 245 :=
  by omega
private theorem exists_246 (hm : 246 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 246 :=
  by omega
private theorem exists_247 (hm : 247 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 247 :=
  ⟨7, 241, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (hm : 248 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 248 :=
  by omega
private theorem exists_249 (hm : 249 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 249 :=
  by omega
private theorem exists_250 (hm : 250 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 250 :=
  by omega
private theorem exists_251 (hm : 251 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 251 :=
  ⟨11, 241, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hm : 252 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 252 :=
  by omega
private theorem exists_253 (hm : 253 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 253 :=
  by omega
private theorem exists_254 (hm : 254 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 254 :=
  by omega
private theorem exists_255 (hm : 255 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 255 :=
  ⟨5, 251, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (hm : 256 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 256 :=
  by omega
private theorem exists_257 (hm : 257 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 257 :=
  by omega
private theorem exists_258 (hm : 258 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 258 :=
  by omega
private theorem exists_259 (hm : 259 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 259 :=
  ⟨19, 241, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hm : 260 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 260 :=
  by omega
private theorem exists_261 (hm : 261 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 261 :=
  by omega
private theorem exists_262 (hm : 262 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 262 :=
  by omega
private theorem exists_263 (hm : 263 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 263 :=
  ⟨7, 257, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hm : 264 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 264 :=
  by omega
private theorem exists_265 (hm : 265 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 265 :=
  by omega
private theorem exists_266 (hm : 266 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 266 :=
  by omega
private theorem exists_267 (hm : 267 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 267 :=
  ⟨5, 263, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (hm : 268 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 268 :=
  by omega
private theorem exists_269 (hm : 269 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 269 :=
  by omega
private theorem exists_270 (hm : 270 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 270 :=
  by omega
private theorem exists_271 (hm : 271 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 271 :=
  ⟨31, 241, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hm : 272 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 272 :=
  by omega
private theorem exists_273 (hm : 273 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 273 :=
  by omega
private theorem exists_274 (hm : 274 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 274 :=
  by omega
private theorem exists_275 (hm : 275 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 275 :=
  ⟨5, 271, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (hm : 276 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 276 :=
  by omega
private theorem exists_277 (hm : 277 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 277 :=
  by omega
private theorem exists_278 (hm : 278 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 278 :=
  by omega
private theorem exists_279 (hm : 279 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 279 :=
  ⟨11, 269, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hm : 280 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 280 :=
  by omega
private theorem exists_281 (hm : 281 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 281 :=
  by omega
private theorem exists_282 (hm : 282 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 282 :=
  by omega
private theorem exists_283 (hm : 283 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 283 :=
  ⟨7, 277, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hm : 284 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 284 :=
  by omega
private theorem exists_285 (hm : 285 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 285 :=
  by omega
private theorem exists_286 (hm : 286 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 286 :=
  by omega
private theorem exists_287 (hm : 287 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 287 :=
  ⟨5, 283, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hm : 288 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 288 :=
  by omega
private theorem exists_289 (hm : 289 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 289 :=
  by omega
private theorem exists_290 (hm : 290 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 290 :=
  by omega
private theorem exists_291 (hm : 291 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 291 :=
  ⟨11, 281, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (hm : 292 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 292 :=
  by omega
private theorem exists_293 (hm : 293 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 293 :=
  by omega
private theorem exists_294 (hm : 294 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 294 :=
  by omega
private theorem exists_295 (hm : 295 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 295 :=
  ⟨13, 283, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (hm : 296 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 296 :=
  by omega
private theorem exists_297 (hm : 297 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 297 :=
  by omega
private theorem exists_298 (hm : 298 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 298 :=
  by omega
private theorem exists_299 (hm : 299 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 299 :=
  ⟨7, 293, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hm : 300 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 300 :=
  by omega
private theorem exists_301 (hm : 301 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 301 :=
  by omega
private theorem exists_302 (hm : 302 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 302 :=
  by omega
private theorem exists_303 (hm : 303 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 303 :=
  ⟨11, 293, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (hm : 304 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 304 :=
  by omega
private theorem exists_305 (hm : 305 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 305 :=
  by omega
private theorem exists_306 (hm : 306 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 306 :=
  by omega
private theorem exists_307 (hm : 307 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 307 :=
  ⟨31, 277, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hm : 308 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 308 :=
  by omega
private theorem exists_309 (hm : 309 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 309 :=
  by omega
private theorem exists_310 (hm : 310 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 310 :=
  by omega
private theorem exists_311 (hm : 311 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 311 :=
  ⟨5, 307, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hm : 312 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 312 :=
  by omega
private theorem exists_313 (hm : 313 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 313 :=
  by omega
private theorem exists_314 (hm : 314 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 314 :=
  by omega
private theorem exists_315 (hm : 315 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 315 :=
  ⟨5, 311, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (hm : 316 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 316 :=
  by omega
private theorem exists_317 (hm : 317 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 317 :=
  by omega
private theorem exists_318 (hm : 318 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 318 :=
  by omega
private theorem exists_319 (hm : 319 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 319 :=
  ⟨7, 313, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (hm : 320 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 320 :=
  by omega
private theorem exists_321 (hm : 321 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 321 :=
  by omega
private theorem exists_322 (hm : 322 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 322 :=
  by omega
private theorem exists_323 (hm : 323 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 323 :=
  ⟨7, 317, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hm : 324 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 324 :=
  by omega
private theorem exists_325 (hm : 325 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 325 :=
  by omega
private theorem exists_326 (hm : 326 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 326 :=
  by omega
private theorem exists_327 (hm : 327 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 327 :=
  ⟨11, 317, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (hm : 328 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 328 :=
  by omega
private theorem exists_329 (hm : 329 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 329 :=
  by omega
private theorem exists_330 (hm : 330 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 330 :=
  by omega
private theorem exists_331 (hm : 331 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 331 :=
  ⟨19, 313, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hm : 332 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 332 :=
  by omega
private theorem exists_333 (hm : 333 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 333 :=
  by omega
private theorem exists_334 (hm : 334 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 334 :=
  by omega
private theorem exists_335 (hm : 335 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 335 :=
  ⟨5, 331, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hm : 336 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 336 :=
  by omega
private theorem exists_337 (hm : 337 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 337 :=
  by omega
private theorem exists_338 (hm : 338 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 338 :=
  by omega
private theorem exists_339 (hm : 339 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 339 :=
  ⟨23, 317, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hm : 340 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 340 :=
  by omega
private theorem exists_341 (hm : 341 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 341 :=
  by omega
private theorem exists_342 (hm : 342 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 342 :=
  by omega
private theorem exists_343 (hm : 343 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 343 :=
  ⟨7, 337, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hm : 344 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 344 :=
  by omega
private theorem exists_345 (hm : 345 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 345 :=
  by omega
private theorem exists_346 (hm : 346 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 346 :=
  by omega
private theorem exists_347 (hm : 347 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 347 :=
  ⟨11, 337, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hm : 348 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 348 :=
  by omega
private theorem exists_349 (hm : 349 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 349 :=
  by omega
private theorem exists_350 (hm : 350 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 350 :=
  by omega
private theorem exists_351 (hm : 351 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 351 :=
  ⟨5, 347, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (hm : 352 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 352 :=
  by omega
private theorem exists_353 (hm : 353 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 353 :=
  by omega
private theorem exists_354 (hm : 354 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 354 :=
  by omega
private theorem exists_355 (hm : 355 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 355 :=
  ⟨7, 349, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hm : 356 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 356 :=
  by omega
private theorem exists_357 (hm : 357 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 357 :=
  by omega
private theorem exists_358 (hm : 358 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 358 :=
  by omega
private theorem exists_359 (hm : 359 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 359 :=
  ⟨7, 353, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hm : 360 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 360 :=
  by omega
private theorem exists_361 (hm : 361 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 361 :=
  by omega
private theorem exists_362 (hm : 362 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 362 :=
  by omega
private theorem exists_363 (hm : 363 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 363 :=
  ⟨5, 359, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hm : 364 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 364 :=
  by omega
private theorem exists_365 (hm : 365 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 365 :=
  by omega
private theorem exists_366 (hm : 366 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 366 :=
  by omega
private theorem exists_367 (hm : 367 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 367 :=
  ⟨19, 349, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hm : 368 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 368 :=
  by omega
private theorem exists_369 (hm : 369 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 369 :=
  by omega
private theorem exists_370 (hm : 370 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 370 :=
  by omega
private theorem exists_371 (hm : 371 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 371 :=
  ⟨5, 367, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hm : 372 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 372 :=
  by omega
private theorem exists_373 (hm : 373 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 373 :=
  by omega
private theorem exists_374 (hm : 374 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 374 :=
  by omega
private theorem exists_375 (hm : 375 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 375 :=
  ⟨17, 359, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hm : 376 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 376 :=
  by omega
private theorem exists_377 (hm : 377 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 377 :=
  by omega
private theorem exists_378 (hm : 378 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 378 :=
  by omega
private theorem exists_379 (hm : 379 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 379 :=
  ⟨7, 373, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hm : 380 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 380 :=
  by omega
private theorem exists_381 (hm : 381 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 381 :=
  by omega
private theorem exists_382 (hm : 382 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 382 :=
  by omega
private theorem exists_383 (hm : 383 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 383 :=
  ⟨5, 379, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hm : 384 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 384 :=
  by omega
private theorem exists_385 (hm : 385 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 385 :=
  by omega
private theorem exists_386 (hm : 386 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 386 :=
  by omega
private theorem exists_387 (hm : 387 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 387 :=
  ⟨5, 383, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hm : 388 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 388 :=
  by omega
private theorem exists_389 (hm : 389 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 389 :=
  by omega
private theorem exists_390 (hm : 390 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 390 :=
  by omega
private theorem exists_391 (hm : 391 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 391 :=
  ⟨13, 379, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hm : 392 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 392 :=
  by omega
private theorem exists_393 (hm : 393 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 393 :=
  by omega
private theorem exists_394 (hm : 394 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 394 :=
  by omega
private theorem exists_395 (hm : 395 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 395 :=
  ⟨7, 389, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hm : 396 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 396 :=
  by omega
private theorem exists_397 (hm : 397 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 397 :=
  by omega
private theorem exists_398 (hm : 398 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 398 :=
  by omega
private theorem exists_399 (hm : 399 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 399 :=
  ⟨11, 389, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hm : 400 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 400 :=
  by omega
private theorem exists_401 (hm : 401 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 401 :=
  by omega
private theorem exists_402 (hm : 402 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 402 :=
  by omega
private theorem exists_403 (hm : 403 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 403 :=
  ⟨7, 397, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hm : 404 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 404 :=
  by omega
private theorem exists_405 (hm : 405 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 405 :=
  by omega
private theorem exists_406 (hm : 406 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 406 :=
  by omega
private theorem exists_407 (hm : 407 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 407 :=
  ⟨7, 401, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hm : 408 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 408 :=
  by omega
private theorem exists_409 (hm : 409 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 409 :=
  by omega
private theorem exists_410 (hm : 410 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 410 :=
  by omega
private theorem exists_411 (hm : 411 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 411 :=
  ⟨11, 401, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (hm : 412 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 412 :=
  by omega
private theorem exists_413 (hm : 413 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 413 :=
  by omega
private theorem exists_414 (hm : 414 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 414 :=
  by omega
private theorem exists_415 (hm : 415 % 4 = 3) : ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = 415 :=
  ⟨7, 409, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_15_34 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 34) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_15 hm
  · exact exists_16 hm
  · exact exists_17 hm
  · exact exists_18 hm
  · exact exists_19 hm
  · exact exists_20 hm
  · exact exists_21 hm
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
private theorem exists_block_35_54 (m : ℕ) (hlo : 35 ≤ m) (hhi : m ≤ 54) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_35 hm
  · exact exists_36 hm
  · exact exists_37 hm
  · exact exists_38 hm
  · exact exists_39 hm
  · exact exists_40 hm
  · exact exists_41 hm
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
private theorem exists_block_55_74 (m : ℕ) (hlo : 55 ≤ m) (hhi : m ≤ 74) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_55 hm
  · exact exists_56 hm
  · exact exists_57 hm
  · exact exists_58 hm
  · exact exists_59 hm
  · exact exists_60 hm
  · exact exists_61 hm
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
private theorem exists_block_75_94 (m : ℕ) (hlo : 75 ≤ m) (hhi : m ≤ 94) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
  · exact exists_80 hm
  · exact exists_81 hm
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
private theorem exists_block_95_114 (m : ℕ) (hlo : 95 ≤ m) (hhi : m ≤ 114) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
  · exact exists_100 hm
  · exact exists_101 hm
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
private theorem exists_block_115_134 (m : ℕ) (hlo : 115 ≤ m) (hhi : m ≤ 134) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
  · exact exists_121 hm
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
private theorem exists_block_135_154 (m : ℕ) (hlo : 135 ≤ m) (hhi : m ≤ 154) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
  · exact exists_141 hm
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
private theorem exists_block_155_174 (m : ℕ) (hlo : 155 ≤ m) (hhi : m ≤ 174) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
  · exact exists_160 hm
  · exact exists_161 hm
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
private theorem exists_block_175_194 (m : ℕ) (hlo : 175 ≤ m) (hhi : m ≤ 194) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
  · exact exists_180 hm
  · exact exists_181 hm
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
private theorem exists_block_195_214 (m : ℕ) (hlo : 195 ≤ m) (hhi : m ≤ 214) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
  · exact exists_200 hm
  · exact exists_201 hm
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
private theorem exists_block_215_234 (m : ℕ) (hlo : 215 ≤ m) (hhi : m ≤ 234) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
  · exact exists_220 hm
  · exact exists_221 hm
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
private theorem exists_block_235_254 (m : ℕ) (hlo : 235 ≤ m) (hhi : m ≤ 254) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
  · exact exists_240 hm
  · exact exists_241 hm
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
private theorem exists_block_255_274 (m : ℕ) (hlo : 255 ≤ m) (hhi : m ≤ 274) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
  · exact exists_260 hm
  · exact exists_261 hm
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
private theorem exists_block_275_294 (m : ℕ) (hlo : 275 ≤ m) (hhi : m ≤ 294) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
  · exact exists_280 hm
  · exact exists_281 hm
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
private theorem exists_block_295_314 (m : ℕ) (hlo : 295 ≤ m) (hhi : m ≤ 314) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
  · exact exists_300 hm
  · exact exists_301 hm
  · exact exists_302 hm
  · exact exists_303 hm
  · exact exists_304 hm
  · exact exists_305 hm
  · exact exists_306 hm
  · exact exists_307 hm
  · exact exists_308 hm
  · exact exists_309 hm
  · exact exists_310 hm
  · exact exists_311 hm
  · exact exists_312 hm
  · exact exists_313 hm
  · exact exists_314 hm
private theorem exists_block_315_334 (m : ℕ) (hlo : 315 ≤ m) (hhi : m ≤ 334) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_315 hm
  · exact exists_316 hm
  · exact exists_317 hm
  · exact exists_318 hm
  · exact exists_319 hm
  · exact exists_320 hm
  · exact exists_321 hm
  · exact exists_322 hm
  · exact exists_323 hm
  · exact exists_324 hm
  · exact exists_325 hm
  · exact exists_326 hm
  · exact exists_327 hm
  · exact exists_328 hm
  · exact exists_329 hm
  · exact exists_330 hm
  · exact exists_331 hm
  · exact exists_332 hm
  · exact exists_333 hm
  · exact exists_334 hm
private theorem exists_block_335_354 (m : ℕ) (hlo : 335 ≤ m) (hhi : m ≤ 354) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_335 hm
  · exact exists_336 hm
  · exact exists_337 hm
  · exact exists_338 hm
  · exact exists_339 hm
  · exact exists_340 hm
  · exact exists_341 hm
  · exact exists_342 hm
  · exact exists_343 hm
  · exact exists_344 hm
  · exact exists_345 hm
  · exact exists_346 hm
  · exact exists_347 hm
  · exact exists_348 hm
  · exact exists_349 hm
  · exact exists_350 hm
  · exact exists_351 hm
  · exact exists_352 hm
  · exact exists_353 hm
  · exact exists_354 hm
private theorem exists_block_355_374 (m : ℕ) (hlo : 355 ≤ m) (hhi : m ≤ 374) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_355 hm
  · exact exists_356 hm
  · exact exists_357 hm
  · exact exists_358 hm
  · exact exists_359 hm
  · exact exists_360 hm
  · exact exists_361 hm
  · exact exists_362 hm
  · exact exists_363 hm
  · exact exists_364 hm
  · exact exists_365 hm
  · exact exists_366 hm
  · exact exists_367 hm
  · exact exists_368 hm
  · exact exists_369 hm
  · exact exists_370 hm
  · exact exists_371 hm
  · exact exists_372 hm
  · exact exists_373 hm
  · exact exists_374 hm
private theorem exists_block_375_394 (m : ℕ) (hlo : 375 ≤ m) (hhi : m ≤ 394) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_375 hm
  · exact exists_376 hm
  · exact exists_377 hm
  · exact exists_378 hm
  · exact exists_379 hm
  · exact exists_380 hm
  · exact exists_381 hm
  · exact exists_382 hm
  · exact exists_383 hm
  · exact exists_384 hm
  · exact exists_385 hm
  · exact exists_386 hm
  · exact exists_387 hm
  · exact exists_388 hm
  · exact exists_389 hm
  · exact exists_390 hm
  · exact exists_391 hm
  · exact exists_392 hm
  · exact exists_393 hm
  · exact exists_394 hm
private theorem exists_block_395_414 (m : ℕ) (hlo : 395 ≤ m) (hhi : m ≤ 414) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_395 hm
  · exact exists_396 hm
  · exact exists_397 hm
  · exact exists_398 hm
  · exact exists_399 hm
  · exact exists_400 hm
  · exact exists_401 hm
  · exact exists_402 hm
  · exact exists_403 hm
  · exact exists_404 hm
  · exact exists_405 hm
  · exact exists_406 hm
  · exact exists_407 hm
  · exact exists_408 hm
  · exact exists_409 hm
  · exact exists_410 hm
  · exact exists_411 hm
  · exact exists_412 hm
  · exact exists_413 hm
  · exact exists_414 hm
private theorem exists_block_415_415 (m : ℕ) (hlo : 415 ≤ m) (hhi : m ≤ 415) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  interval_cases m
  · exact exists_415 hm

private theorem exists_of_range (m : ℕ) (hlo : 15 ≤ m) (hN : m ≤ 415) (hm : m % 4 = 3) :
    ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m := by
  rcases Nat.lt_or_ge m 35 with h35 | h35
  · exact exists_block_15_34 m hlo (Nat.lt_succ_iff.mp h35) hm
  rcases Nat.lt_or_ge m 55 with h55 | h55
  · exact exists_block_35_54 m h35 (Nat.lt_succ_iff.mp h55) hm
  rcases Nat.lt_or_ge m 75 with h75 | h75
  · exact exists_block_55_74 m h55 (Nat.lt_succ_iff.mp h75) hm
  rcases Nat.lt_or_ge m 95 with h95 | h95
  · exact exists_block_75_94 m h75 (Nat.lt_succ_iff.mp h95) hm
  rcases Nat.lt_or_ge m 115 with h115 | h115
  · exact exists_block_95_114 m h95 (Nat.lt_succ_iff.mp h115) hm
  rcases Nat.lt_or_ge m 135 with h135 | h135
  · exact exists_block_115_134 m h115 (Nat.lt_succ_iff.mp h135) hm
  rcases Nat.lt_or_ge m 155 with h155 | h155
  · exact exists_block_135_154 m h135 (Nat.lt_succ_iff.mp h155) hm
  rcases Nat.lt_or_ge m 175 with h175 | h175
  · exact exists_block_155_174 m h155 (Nat.lt_succ_iff.mp h175) hm
  rcases Nat.lt_or_ge m 195 with h195 | h195
  · exact exists_block_175_194 m h175 (Nat.lt_succ_iff.mp h195) hm
  rcases Nat.lt_or_ge m 215 with h215 | h215
  · exact exists_block_195_214 m h195 (Nat.lt_succ_iff.mp h215) hm
  rcases Nat.lt_or_ge m 235 with h235 | h235
  · exact exists_block_215_234 m h215 (Nat.lt_succ_iff.mp h235) hm
  rcases Nat.lt_or_ge m 255 with h255 | h255
  · exact exists_block_235_254 m h235 (Nat.lt_succ_iff.mp h255) hm
  rcases Nat.lt_or_ge m 275 with h275 | h275
  · exact exists_block_255_274 m h255 (Nat.lt_succ_iff.mp h275) hm
  rcases Nat.lt_or_ge m 295 with h295 | h295
  · exact exists_block_275_294 m h275 (Nat.lt_succ_iff.mp h295) hm
  rcases Nat.lt_or_ge m 315 with h315 | h315
  · exact exists_block_295_314 m h295 (Nat.lt_succ_iff.mp h315) hm
  rcases Nat.lt_or_ge m 335 with h335 | h335
  · exact exists_block_315_334 m h315 (Nat.lt_succ_iff.mp h335) hm
  rcases Nat.lt_or_ge m 355 with h355 | h355
  · exact exists_block_335_354 m h335 (Nat.lt_succ_iff.mp h355) hm
  rcases Nat.lt_or_ge m 375 with h375 | h375
  · exact exists_block_355_374 m h355 (Nat.lt_succ_iff.mp h375) hm
  rcases Nat.lt_or_ge m 395 with h395 | h395
  · exact exists_block_375_394 m h375 (Nat.lt_succ_iff.mp h395) hm
  rcases Nat.lt_or_ge m 415 with h415 | h415
  · exact exists_block_395_414 m h395 (Nat.lt_succ_iff.mp h415) hm
  exact exists_block_415_415 m h415 hN hm

def H1 : Prop :=
  ∀ m : ℕ, m % 4 = 3 → 15 ≤ m → m ≤ 415 → ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m

def H2 : Prop :=
  ∀ m : ℕ, m % 4 = 3 → 415 < m → ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m

theorem H1_holds : H1 := by
  intro m hm hlo hhi
  exact exists_of_range m hlo hhi hm

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R3.H2 := by
  intro h1 h2 m hm hlo
  rcases Nat.lt_or_ge 415 m with h | h
  · exact h2 m hm h
  · exact h1 m hm hlo h

end OMA.R_OeisA234642_conjecture_R3_H2_R1
