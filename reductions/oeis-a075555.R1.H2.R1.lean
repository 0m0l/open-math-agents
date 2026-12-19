import OMAReductions.R_oeis_a075555_R1
import Mathlib

/-
  Every odd non-square n ≤ 300 is a square minus a prime.
  The leftover is the same claim for every odd non-square n > 300.
-/

namespace OMA.R_oeis_a075555_R1_H2_R1

private theorem exists_1 (hodd : Odd 1) (hsq : ¬ ∃ m : ℕ, 1 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 1 = r ^ 2 := by
  exact False.elim (hsq ⟨1, by decide⟩)
private theorem exists_2 (hodd : Odd 2) (hsq : ¬ ∃ m : ℕ, 2 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 2 = r ^ 2 := by
  cases hodd; omega
private theorem exists_3 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 3 = r ^ 2 := by
  refine ⟨13, 4, by norm_num, by decide⟩
private theorem exists_4 (hodd : Odd 4) (hsq : ¬ ∃ m : ℕ, 4 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 4 = r ^ 2 := by
  cases hodd; omega
private theorem exists_5 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 5 = r ^ 2 := by
  refine ⟨11, 4, by norm_num, by decide⟩
private theorem exists_6 (hodd : Odd 6) (hsq : ¬ ∃ m : ℕ, 6 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 6 = r ^ 2 := by
  cases hodd; omega
private theorem exists_7 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 7 = r ^ 2 := by
  refine ⟨2, 3, by norm_num, by decide⟩
private theorem exists_8 (hodd : Odd 8) (hsq : ¬ ∃ m : ℕ, 8 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 8 = r ^ 2 := by
  cases hodd; omega
private theorem exists_9 (hodd : Odd 9) (hsq : ¬ ∃ m : ℕ, 9 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 9 = r ^ 2 := by
  exact False.elim (hsq ⟨3, by decide⟩)
private theorem exists_10 (hodd : Odd 10) (hsq : ¬ ∃ m : ℕ, 10 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 10 = r ^ 2 := by
  cases hodd; omega
private theorem exists_11 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 11 = r ^ 2 := by
  refine ⟨5, 4, by norm_num, by decide⟩
private theorem exists_12 (hodd : Odd 12) (hsq : ¬ ∃ m : ℕ, 12 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 12 = r ^ 2 := by
  cases hodd; omega
private theorem exists_13 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 13 = r ^ 2 := by
  refine ⟨3, 4, by norm_num, by decide⟩
private theorem exists_14 (hodd : Odd 14) (hsq : ¬ ∃ m : ℕ, 14 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 14 = r ^ 2 := by
  cases hodd; omega
private theorem exists_15 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 15 = r ^ 2 := by
  refine ⟨181, 14, by norm_num, by decide⟩
private theorem exists_16 (hodd : Odd 16) (hsq : ¬ ∃ m : ℕ, 16 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 16 = r ^ 2 := by
  cases hodd; omega
private theorem exists_17 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 17 = r ^ 2 := by
  refine ⟨19, 6, by norm_num, by decide⟩
private theorem exists_18 (hodd : Odd 18) (hsq : ¬ ∃ m : ℕ, 18 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 18 = r ^ 2 := by
  cases hodd; omega
private theorem exists_19 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 19 = r ^ 2 := by
  refine ⟨17, 6, by norm_num, by decide⟩
private theorem exists_20 (hodd : Odd 20) (hsq : ¬ ∃ m : ℕ, 20 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 20 = r ^ 2 := by
  cases hodd; omega
private theorem exists_21 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 21 = r ^ 2 := by
  refine ⟨43, 8, by norm_num, by decide⟩
private theorem exists_22 (hodd : Odd 22) (hsq : ¬ ∃ m : ℕ, 22 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 22 = r ^ 2 := by
  cases hodd; omega
private theorem exists_23 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 23 = r ^ 2 := by
  refine ⟨2, 5, by norm_num, by decide⟩
private theorem exists_24 (hodd : Odd 24) (hsq : ¬ ∃ m : ℕ, 24 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 24 = r ^ 2 := by
  cases hodd; omega
private theorem exists_25 (hodd : Odd 25) (hsq : ¬ ∃ m : ℕ, 25 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 25 = r ^ 2 := by
  exact False.elim (hsq ⟨5, by decide⟩)
private theorem exists_26 (hodd : Odd 26) (hsq : ¬ ∃ m : ℕ, 26 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 26 = r ^ 2 := by
  cases hodd; omega
private theorem exists_27 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 27 = r ^ 2 := by
  refine ⟨37, 8, by norm_num, by decide⟩
private theorem exists_28 (hodd : Odd 28) (hsq : ¬ ∃ m : ℕ, 28 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 28 = r ^ 2 := by
  cases hodd; omega
private theorem exists_29 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 29 = r ^ 2 := by
  refine ⟨7, 6, by norm_num, by decide⟩
private theorem exists_30 (hodd : Odd 30) (hsq : ¬ ∃ m : ℕ, 30 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 30 = r ^ 2 := by
  cases hodd; omega
private theorem exists_31 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 31 = r ^ 2 := by
  refine ⟨5, 6, by norm_num, by decide⟩
private theorem exists_32 (hodd : Odd 32) (hsq : ¬ ∃ m : ℕ, 32 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 32 = r ^ 2 := by
  cases hodd; omega
private theorem exists_33 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 33 = r ^ 2 := by
  refine ⟨3, 6, by norm_num, by decide⟩
private theorem exists_34 (hodd : Odd 34) (hsq : ¬ ∃ m : ℕ, 34 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 34 = r ^ 2 := by
  cases hodd; omega
private theorem exists_35 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 35 = r ^ 2 := by
  refine ⟨29, 8, by norm_num, by decide⟩
private theorem exists_36 (hodd : Odd 36) (hsq : ¬ ∃ m : ℕ, 36 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 36 = r ^ 2 := by
  cases hodd; omega
private theorem exists_37 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 37 = r ^ 2 := by
  refine ⟨107, 12, by norm_num, by decide⟩
private theorem exists_38 (hodd : Odd 38) (hsq : ¬ ∃ m : ℕ, 38 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 38 = r ^ 2 := by
  cases hodd; omega
private theorem exists_39 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 39 = r ^ 2 := by
  refine ⟨61, 10, by norm_num, by decide⟩
private theorem exists_40 (hodd : Odd 40) (hsq : ¬ ∃ m : ℕ, 40 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 40 = r ^ 2 := by
  cases hodd; omega
private theorem exists_41 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 41 = r ^ 2 := by
  refine ⟨23, 8, by norm_num, by decide⟩
private theorem exists_42 (hodd : Odd 42) (hsq : ¬ ∃ m : ℕ, 42 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 42 = r ^ 2 := by
  cases hodd; omega
private theorem exists_43 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 43 = r ^ 2 := by
  refine ⟨101, 12, by norm_num, by decide⟩
private theorem exists_44 (hodd : Odd 44) (hsq : ¬ ∃ m : ℕ, 44 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 44 = r ^ 2 := by
  cases hodd; omega
private theorem exists_45 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 45 = r ^ 2 := by
  refine ⟨19, 8, by norm_num, by decide⟩
private theorem exists_46 (hodd : Odd 46) (hsq : ¬ ∃ m : ℕ, 46 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 46 = r ^ 2 := by
  cases hodd; omega
private theorem exists_47 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 47 = r ^ 2 := by
  refine ⟨2, 7, by norm_num, by decide⟩
private theorem exists_48 (hodd : Odd 48) (hsq : ¬ ∃ m : ℕ, 48 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 48 = r ^ 2 := by
  cases hodd; omega
private theorem exists_49 (hodd : Odd 49) (hsq : ¬ ∃ m : ℕ, 49 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 49 = r ^ 2 := by
  exact False.elim (hsq ⟨7, by decide⟩)
private theorem exists_50 (hodd : Odd 50) (hsq : ¬ ∃ m : ℕ, 50 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 50 = r ^ 2 := by
  cases hodd; omega
private theorem exists_51 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 51 = r ^ 2 := by
  refine ⟨13, 8, by norm_num, by decide⟩
private theorem exists_52 (hodd : Odd 52) (hsq : ¬ ∃ m : ℕ, 52 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 52 = r ^ 2 := by
  cases hodd; omega
private theorem exists_53 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 53 = r ^ 2 := by
  refine ⟨11, 8, by norm_num, by decide⟩
private theorem exists_54 (hodd : Odd 54) (hsq : ¬ ∃ m : ℕ, 54 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 54 = r ^ 2 := by
  cases hodd; omega
private theorem exists_55 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 55 = r ^ 2 := by
  refine ⟨89, 12, by norm_num, by decide⟩
private theorem exists_56 (hodd : Odd 56) (hsq : ¬ ∃ m : ℕ, 56 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 56 = r ^ 2 := by
  cases hodd; omega
private theorem exists_57 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 57 = r ^ 2 := by
  refine ⟨7, 8, by norm_num, by decide⟩
private theorem exists_58 (hodd : Odd 58) (hsq : ¬ ∃ m : ℕ, 58 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 58 = r ^ 2 := by
  cases hodd; omega
private theorem exists_59 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 59 = r ^ 2 := by
  refine ⟨5, 8, by norm_num, by decide⟩
private theorem exists_60 (hodd : Odd 60) (hsq : ¬ ∃ m : ℕ, 60 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 60 = r ^ 2 := by
  cases hodd; omega
private theorem exists_61 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 61 = r ^ 2 := by
  refine ⟨3, 8, by norm_num, by decide⟩
private theorem exists_62 (hodd : Odd 62) (hsq : ¬ ∃ m : ℕ, 62 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 62 = r ^ 2 := by
  cases hodd; omega
private theorem exists_63 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 63 = r ^ 2 := by
  refine ⟨37, 10, by norm_num, by decide⟩
private theorem exists_64 (hodd : Odd 64) (hsq : ¬ ∃ m : ℕ, 64 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 64 = r ^ 2 := by
  cases hodd; omega
private theorem exists_65 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 65 = r ^ 2 := by
  refine ⟨79, 12, by norm_num, by decide⟩
private theorem exists_66 (hodd : Odd 66) (hsq : ¬ ∃ m : ℕ, 66 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 66 = r ^ 2 := by
  cases hodd; omega
private theorem exists_67 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 67 = r ^ 2 := by
  refine ⟨257, 18, by norm_num, by decide⟩
private theorem exists_68 (hodd : Odd 68) (hsq : ¬ ∃ m : ℕ, 68 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 68 = r ^ 2 := by
  cases hodd; omega
private theorem exists_69 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 69 = r ^ 2 := by
  refine ⟨31, 10, by norm_num, by decide⟩
private theorem exists_70 (hodd : Odd 70) (hsq : ¬ ∃ m : ℕ, 70 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 70 = r ^ 2 := by
  cases hodd; omega
private theorem exists_71 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 71 = r ^ 2 := by
  refine ⟨29, 10, by norm_num, by decide⟩
private theorem exists_72 (hodd : Odd 72) (hsq : ¬ ∃ m : ℕ, 72 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 72 = r ^ 2 := by
  cases hodd; omega
private theorem exists_73 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 73 = r ^ 2 := by
  refine ⟨71, 12, by norm_num, by decide⟩
private theorem exists_74 (hodd : Odd 74) (hsq : ¬ ∃ m : ℕ, 74 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 74 = r ^ 2 := by
  cases hodd; omega
private theorem exists_75 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 75 = r ^ 2 := by
  refine ⟨181, 16, by norm_num, by decide⟩
private theorem exists_76 (hodd : Odd 76) (hsq : ¬ ∃ m : ℕ, 76 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 76 = r ^ 2 := by
  cases hodd; omega
private theorem exists_77 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 77 = r ^ 2 := by
  refine ⟨23, 10, by norm_num, by decide⟩
private theorem exists_78 (hodd : Odd 78) (hsq : ¬ ∃ m : ℕ, 78 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 78 = r ^ 2 := by
  cases hodd; omega
private theorem exists_79 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 79 = r ^ 2 := by
  refine ⟨2, 9, by norm_num, by decide⟩
private theorem exists_80 (hodd : Odd 80) (hsq : ¬ ∃ m : ℕ, 80 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 80 = r ^ 2 := by
  cases hodd; omega
private theorem exists_81 (hodd : Odd 81) (hsq : ¬ ∃ m : ℕ, 81 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 81 = r ^ 2 := by
  exact False.elim (hsq ⟨9, by decide⟩)
private theorem exists_82 (hodd : Odd 82) (hsq : ¬ ∃ m : ℕ, 82 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 82 = r ^ 2 := by
  cases hodd; omega
private theorem exists_83 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 83 = r ^ 2 := by
  refine ⟨17, 10, by norm_num, by decide⟩
private theorem exists_84 (hodd : Odd 84) (hsq : ¬ ∃ m : ℕ, 84 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 84 = r ^ 2 := by
  cases hodd; omega
private theorem exists_85 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 85 = r ^ 2 := by
  refine ⟨59, 12, by norm_num, by decide⟩
private theorem exists_86 (hodd : Odd 86) (hsq : ¬ ∃ m : ℕ, 86 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 86 = r ^ 2 := by
  cases hodd; omega
private theorem exists_87 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 87 = r ^ 2 := by
  refine ⟨13, 10, by norm_num, by decide⟩
private theorem exists_88 (hodd : Odd 88) (hsq : ¬ ∃ m : ℕ, 88 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 88 = r ^ 2 := by
  cases hodd; omega
private theorem exists_89 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 89 = r ^ 2 := by
  refine ⟨11, 10, by norm_num, by decide⟩
private theorem exists_90 (hodd : Odd 90) (hsq : ¬ ∃ m : ℕ, 90 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 90 = r ^ 2 := by
  cases hodd; omega
private theorem exists_91 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 91 = r ^ 2 := by
  refine ⟨53, 12, by norm_num, by decide⟩
private theorem exists_92 (hodd : Odd 92) (hsq : ¬ ∃ m : ℕ, 92 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 92 = r ^ 2 := by
  cases hodd; omega
private theorem exists_93 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 93 = r ^ 2 := by
  refine ⟨7, 10, by norm_num, by decide⟩
private theorem exists_94 (hodd : Odd 94) (hsq : ¬ ∃ m : ℕ, 94 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 94 = r ^ 2 := by
  cases hodd; omega
private theorem exists_95 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 95 = r ^ 2 := by
  refine ⟨5, 10, by norm_num, by decide⟩
private theorem exists_96 (hodd : Odd 96) (hsq : ¬ ∃ m : ℕ, 96 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 96 = r ^ 2 := by
  cases hodd; omega
private theorem exists_97 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 97 = r ^ 2 := by
  refine ⟨3, 10, by norm_num, by decide⟩
private theorem exists_98 (hodd : Odd 98) (hsq : ¬ ∃ m : ℕ, 98 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 98 = r ^ 2 := by
  cases hodd; omega
private theorem exists_99 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 99 = r ^ 2 := by
  refine ⟨97, 14, by norm_num, by decide⟩
private theorem exists_100 (hodd : Odd 100) (hsq : ¬ ∃ m : ℕ, 100 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 100 = r ^ 2 := by
  cases hodd; omega
private theorem exists_101 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 101 = r ^ 2 := by
  refine ⟨43, 12, by norm_num, by decide⟩
private theorem exists_102 (hodd : Odd 102) (hsq : ¬ ∃ m : ℕ, 102 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 102 = r ^ 2 := by
  cases hodd; omega
private theorem exists_103 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 103 = r ^ 2 := by
  refine ⟨41, 12, by norm_num, by decide⟩
private theorem exists_104 (hodd : Odd 104) (hsq : ¬ ∃ m : ℕ, 104 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 104 = r ^ 2 := by
  cases hodd; omega
private theorem exists_105 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 105 = r ^ 2 := by
  refine ⟨151, 16, by norm_num, by decide⟩
private theorem exists_106 (hodd : Odd 106) (hsq : ¬ ∃ m : ℕ, 106 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 106 = r ^ 2 := by
  cases hodd; omega
private theorem exists_107 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 107 = r ^ 2 := by
  refine ⟨37, 12, by norm_num, by decide⟩
private theorem exists_108 (hodd : Odd 108) (hsq : ¬ ∃ m : ℕ, 108 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 108 = r ^ 2 := by
  cases hodd; omega
private theorem exists_109 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 109 = r ^ 2 := by
  refine ⟨467, 24, by norm_num, by decide⟩
private theorem exists_110 (hodd : Odd 110) (hsq : ¬ ∃ m : ℕ, 110 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 110 = r ^ 2 := by
  cases hodd; omega
private theorem exists_111 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 111 = r ^ 2 := by
  refine ⟨373, 22, by norm_num, by decide⟩
private theorem exists_112 (hodd : Odd 112) (hsq : ¬ ∃ m : ℕ, 112 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 112 = r ^ 2 := by
  cases hodd; omega
private theorem exists_113 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 113 = r ^ 2 := by
  refine ⟨31, 12, by norm_num, by decide⟩
private theorem exists_114 (hodd : Odd 114) (hsq : ¬ ∃ m : ℕ, 114 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 114 = r ^ 2 := by
  cases hodd; omega
private theorem exists_115 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 115 = r ^ 2 := by
  refine ⟨29, 12, by norm_num, by decide⟩
private theorem exists_116 (hodd : Odd 116) (hsq : ¬ ∃ m : ℕ, 116 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 116 = r ^ 2 := by
  cases hodd; omega
private theorem exists_117 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 117 = r ^ 2 := by
  refine ⟨79, 14, by norm_num, by decide⟩
private theorem exists_118 (hodd : Odd 118) (hsq : ¬ ∃ m : ℕ, 118 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 118 = r ^ 2 := by
  cases hodd; omega
private theorem exists_119 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 119 = r ^ 2 := by
  refine ⟨2, 11, by norm_num, by decide⟩
private theorem exists_120 (hodd : Odd 120) (hsq : ¬ ∃ m : ℕ, 120 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 120 = r ^ 2 := by
  cases hodd; omega
private theorem exists_121 (hodd : Odd 121) (hsq : ¬ ∃ m : ℕ, 121 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 121 = r ^ 2 := by
  exact False.elim (hsq ⟨11, by decide⟩)
private theorem exists_122 (hodd : Odd 122) (hsq : ¬ ∃ m : ℕ, 122 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 122 = r ^ 2 := by
  cases hodd; omega
private theorem exists_123 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 123 = r ^ 2 := by
  refine ⟨73, 14, by norm_num, by decide⟩
private theorem exists_124 (hodd : Odd 124) (hsq : ¬ ∃ m : ℕ, 124 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 124 = r ^ 2 := by
  cases hodd; omega
private theorem exists_125 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 125 = r ^ 2 := by
  refine ⟨19, 12, by norm_num, by decide⟩
private theorem exists_126 (hodd : Odd 126) (hsq : ¬ ∃ m : ℕ, 126 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 126 = r ^ 2 := by
  cases hodd; omega
private theorem exists_127 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 127 = r ^ 2 := by
  refine ⟨17, 12, by norm_num, by decide⟩
private theorem exists_128 (hodd : Odd 128) (hsq : ¬ ∃ m : ℕ, 128 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 128 = r ^ 2 := by
  cases hodd; omega
private theorem exists_129 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 129 = r ^ 2 := by
  refine ⟨67, 14, by norm_num, by decide⟩
private theorem exists_130 (hodd : Odd 130) (hsq : ¬ ∃ m : ℕ, 130 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 130 = r ^ 2 := by
  cases hodd; omega
private theorem exists_131 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 131 = r ^ 2 := by
  refine ⟨13, 12, by norm_num, by decide⟩
private theorem exists_132 (hodd : Odd 132) (hsq : ¬ ∃ m : ℕ, 132 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 132 = r ^ 2 := by
  cases hodd; omega
private theorem exists_133 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 133 = r ^ 2 := by
  refine ⟨11, 12, by norm_num, by decide⟩
private theorem exists_134 (hodd : Odd 134) (hsq : ¬ ∃ m : ℕ, 134 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 134 = r ^ 2 := by
  cases hodd; omega
private theorem exists_135 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 135 = r ^ 2 := by
  refine ⟨61, 14, by norm_num, by decide⟩
private theorem exists_136 (hodd : Odd 136) (hsq : ¬ ∃ m : ℕ, 136 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 136 = r ^ 2 := by
  cases hodd; omega
private theorem exists_137 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 137 = r ^ 2 := by
  refine ⟨7, 12, by norm_num, by decide⟩
private theorem exists_138 (hodd : Odd 138) (hsq : ¬ ∃ m : ℕ, 138 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 138 = r ^ 2 := by
  cases hodd; omega
private theorem exists_139 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 139 = r ^ 2 := by
  refine ⟨5, 12, by norm_num, by decide⟩
private theorem exists_140 (hodd : Odd 140) (hsq : ¬ ∃ m : ℕ, 140 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 140 = r ^ 2 := by
  cases hodd; omega
private theorem exists_141 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 141 = r ^ 2 := by
  refine ⟨3, 12, by norm_num, by decide⟩
private theorem exists_142 (hodd : Odd 142) (hsq : ¬ ∃ m : ℕ, 142 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 142 = r ^ 2 := by
  cases hodd; omega
private theorem exists_143 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 143 = r ^ 2 := by
  refine ⟨53, 14, by norm_num, by decide⟩
private theorem exists_144 (hodd : Odd 144) (hsq : ¬ ∃ m : ℕ, 144 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 144 = r ^ 2 := by
  cases hodd; omega
private theorem exists_145 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 145 = r ^ 2 := by
  refine ⟨179, 18, by norm_num, by decide⟩
private theorem exists_146 (hodd : Odd 146) (hsq : ¬ ∃ m : ℕ, 146 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 146 = r ^ 2 := by
  cases hodd; omega
private theorem exists_147 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 147 = r ^ 2 := by
  refine ⟨109, 16, by norm_num, by decide⟩
private theorem exists_148 (hodd : Odd 148) (hsq : ¬ ∃ m : ℕ, 148 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 148 = r ^ 2 := by
  cases hodd; omega
private theorem exists_149 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 149 = r ^ 2 := by
  refine ⟨47, 14, by norm_num, by decide⟩
private theorem exists_150 (hodd : Odd 150) (hsq : ¬ ∃ m : ℕ, 150 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 150 = r ^ 2 := by
  cases hodd; omega
private theorem exists_151 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 151 = r ^ 2 := by
  refine ⟨173, 18, by norm_num, by decide⟩
private theorem exists_152 (hodd : Odd 152) (hsq : ¬ ∃ m : ℕ, 152 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 152 = r ^ 2 := by
  cases hodd; omega
private theorem exists_153 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 153 = r ^ 2 := by
  refine ⟨43, 14, by norm_num, by decide⟩
private theorem exists_154 (hodd : Odd 154) (hsq : ¬ ∃ m : ℕ, 154 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 154 = r ^ 2 := by
  cases hodd; omega
private theorem exists_155 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 155 = r ^ 2 := by
  refine ⟨41, 14, by norm_num, by decide⟩
private theorem exists_156 (hodd : Odd 156) (hsq : ¬ ∃ m : ℕ, 156 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 156 = r ^ 2 := by
  cases hodd; omega
private theorem exists_157 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 157 = r ^ 2 := by
  refine ⟨167, 18, by norm_num, by decide⟩
private theorem exists_158 (hodd : Odd 158) (hsq : ¬ ∃ m : ℕ, 158 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 158 = r ^ 2 := by
  cases hodd; omega
private theorem exists_159 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 159 = r ^ 2 := by
  refine ⟨37, 14, by norm_num, by decide⟩
private theorem exists_160 (hodd : Odd 160) (hsq : ¬ ∃ m : ℕ, 160 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 160 = r ^ 2 := by
  cases hodd; omega
private theorem exists_161 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 161 = r ^ 2 := by
  refine ⟨163, 18, by norm_num, by decide⟩
private theorem exists_162 (hodd : Odd 162) (hsq : ¬ ∃ m : ℕ, 162 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 162 = r ^ 2 := by
  cases hodd; omega
private theorem exists_163 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 163 = r ^ 2 := by
  refine ⟨1601, 42, by norm_num, by decide⟩
private theorem exists_164 (hodd : Odd 164) (hsq : ¬ ∃ m : ℕ, 164 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 164 = r ^ 2 := by
  cases hodd; omega
private theorem exists_165 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 165 = r ^ 2 := by
  refine ⟨31, 14, by norm_num, by decide⟩
private theorem exists_166 (hodd : Odd 166) (hsq : ¬ ∃ m : ℕ, 166 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 166 = r ^ 2 := by
  cases hodd; omega
private theorem exists_167 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 167 = r ^ 2 := by
  refine ⟨2, 13, by norm_num, by decide⟩
private theorem exists_168 (hodd : Odd 168) (hsq : ¬ ∃ m : ℕ, 168 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 168 = r ^ 2 := by
  cases hodd; omega
private theorem exists_169 (hodd : Odd 169) (hsq : ¬ ∃ m : ℕ, 169 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 169 = r ^ 2 := by
  exact False.elim (hsq ⟨13, by decide⟩)
private theorem exists_170 (hodd : Odd 170) (hsq : ¬ ∃ m : ℕ, 170 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 170 = r ^ 2 := by
  cases hodd; omega
private theorem exists_171 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 171 = r ^ 2 := by
  refine ⟨229, 20, by norm_num, by decide⟩
private theorem exists_172 (hodd : Odd 172) (hsq : ¬ ∃ m : ℕ, 172 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 172 = r ^ 2 := by
  cases hodd; omega
private theorem exists_173 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 173 = r ^ 2 := by
  refine ⟨23, 14, by norm_num, by decide⟩
private theorem exists_174 (hodd : Odd 174) (hsq : ¬ ∃ m : ℕ, 174 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 174 = r ^ 2 := by
  cases hodd; omega
private theorem exists_175 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 175 = r ^ 2 := by
  refine ⟨149, 18, by norm_num, by decide⟩
private theorem exists_176 (hodd : Odd 176) (hsq : ¬ ∃ m : ℕ, 176 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 176 = r ^ 2 := by
  cases hodd; omega
private theorem exists_177 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 177 = r ^ 2 := by
  refine ⟨19, 14, by norm_num, by decide⟩
private theorem exists_178 (hodd : Odd 178) (hsq : ¬ ∃ m : ℕ, 178 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 178 = r ^ 2 := by
  cases hodd; omega
private theorem exists_179 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 179 = r ^ 2 := by
  refine ⟨17, 14, by norm_num, by decide⟩
private theorem exists_180 (hodd : Odd 180) (hsq : ¬ ∃ m : ℕ, 180 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 180 = r ^ 2 := by
  cases hodd; omega
private theorem exists_181 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 181 = r ^ 2 := by
  refine ⟨719, 30, by norm_num, by decide⟩
private theorem exists_182 (hodd : Odd 182) (hsq : ¬ ∃ m : ℕ, 182 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 182 = r ^ 2 := by
  cases hodd; omega
private theorem exists_183 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 183 = r ^ 2 := by
  refine ⟨13, 14, by norm_num, by decide⟩
private theorem exists_184 (hodd : Odd 184) (hsq : ¬ ∃ m : ℕ, 184 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 184 = r ^ 2 := by
  cases hodd; omega
private theorem exists_185 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 185 = r ^ 2 := by
  refine ⟨11, 14, by norm_num, by decide⟩
private theorem exists_186 (hodd : Odd 186) (hsq : ¬ ∃ m : ℕ, 186 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 186 = r ^ 2 := by
  cases hodd; omega
private theorem exists_187 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 187 = r ^ 2 := by
  refine ⟨137, 18, by norm_num, by decide⟩
private theorem exists_188 (hodd : Odd 188) (hsq : ¬ ∃ m : ℕ, 188 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 188 = r ^ 2 := by
  cases hodd; omega
private theorem exists_189 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 189 = r ^ 2 := by
  refine ⟨7, 14, by norm_num, by decide⟩
private theorem exists_190 (hodd : Odd 190) (hsq : ¬ ∃ m : ℕ, 190 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 190 = r ^ 2 := by
  cases hodd; omega
private theorem exists_191 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 191 = r ^ 2 := by
  refine ⟨5, 14, by norm_num, by decide⟩
private theorem exists_192 (hodd : Odd 192) (hsq : ¬ ∃ m : ℕ, 192 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 192 = r ^ 2 := by
  cases hodd; omega
private theorem exists_193 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 193 = r ^ 2 := by
  refine ⟨3, 14, by norm_num, by decide⟩
private theorem exists_194 (hodd : Odd 194) (hsq : ¬ ∃ m : ℕ, 194 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 194 = r ^ 2 := by
  cases hodd; omega
private theorem exists_195 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 195 = r ^ 2 := by
  refine ⟨61, 16, by norm_num, by decide⟩
private theorem exists_196 (hodd : Odd 196) (hsq : ¬ ∃ m : ℕ, 196 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 196 = r ^ 2 := by
  cases hodd; omega
private theorem exists_197 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 197 = r ^ 2 := by
  refine ⟨59, 16, by norm_num, by decide⟩
private theorem exists_198 (hodd : Odd 198) (hsq : ¬ ∃ m : ℕ, 198 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 198 = r ^ 2 := by
  cases hodd; omega
private theorem exists_199 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 199 = r ^ 2 := by
  refine ⟨701, 30, by norm_num, by decide⟩
private theorem exists_200 (hodd : Odd 200) (hsq : ¬ ∃ m : ℕ, 200 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 200 = r ^ 2 := by
  cases hodd; omega
private theorem exists_201 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 201 = r ^ 2 := by
  refine ⟨199, 20, by norm_num, by decide⟩
private theorem exists_202 (hodd : Odd 202) (hsq : ¬ ∃ m : ℕ, 202 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 202 = r ^ 2 := by
  cases hodd; omega
private theorem exists_203 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 203 = r ^ 2 := by
  refine ⟨53, 16, by norm_num, by decide⟩
private theorem exists_204 (hodd : Odd 204) (hsq : ¬ ∃ m : ℕ, 204 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 204 = r ^ 2 := by
  cases hodd; omega
private theorem exists_205 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 205 = r ^ 2 := by
  refine ⟨1091, 36, by norm_num, by decide⟩
private theorem exists_206 (hodd : Odd 206) (hsq : ¬ ∃ m : ℕ, 206 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 206 = r ^ 2 := by
  cases hodd; omega
private theorem exists_207 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 207 = r ^ 2 := by
  refine ⟨193, 20, by norm_num, by decide⟩
private theorem exists_208 (hodd : Odd 208) (hsq : ¬ ∃ m : ℕ, 208 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 208 = r ^ 2 := by
  cases hodd; omega
private theorem exists_209 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 209 = r ^ 2 := by
  refine ⟨47, 16, by norm_num, by decide⟩
private theorem exists_210 (hodd : Odd 210) (hsq : ¬ ∃ m : ℕ, 210 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 210 = r ^ 2 := by
  cases hodd; omega
private theorem exists_211 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 211 = r ^ 2 := by
  refine ⟨113, 18, by norm_num, by decide⟩
private theorem exists_212 (hodd : Odd 212) (hsq : ¬ ∃ m : ℕ, 212 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 212 = r ^ 2 := by
  cases hodd; omega
private theorem exists_213 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 213 = r ^ 2 := by
  refine ⟨43, 16, by norm_num, by decide⟩
private theorem exists_214 (hodd : Odd 214) (hsq : ¬ ∃ m : ℕ, 214 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 214 = r ^ 2 := by
  cases hodd; omega
private theorem exists_215 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 215 = r ^ 2 := by
  refine ⟨41, 16, by norm_num, by decide⟩
private theorem exists_216 (hodd : Odd 216) (hsq : ¬ ∃ m : ℕ, 216 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 216 = r ^ 2 := by
  cases hodd; omega
private theorem exists_217 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 217 = r ^ 2 := by
  refine ⟨107, 18, by norm_num, by decide⟩
private theorem exists_218 (hodd : Odd 218) (hsq : ¬ ∃ m : ℕ, 218 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 218 = r ^ 2 := by
  cases hodd; omega
private theorem exists_219 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 219 = r ^ 2 := by
  refine ⟨37, 16, by norm_num, by decide⟩
private theorem exists_220 (hodd : Odd 220) (hsq : ¬ ∃ m : ℕ, 220 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 220 = r ^ 2 := by
  cases hodd; omega
private theorem exists_221 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 221 = r ^ 2 := by
  refine ⟨103, 18, by norm_num, by decide⟩
private theorem exists_222 (hodd : Odd 222) (hsq : ¬ ∃ m : ℕ, 222 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 222 = r ^ 2 := by
  cases hodd; omega
private theorem exists_223 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 223 = r ^ 2 := by
  refine ⟨2, 15, by norm_num, by decide⟩
private theorem exists_224 (hodd : Odd 224) (hsq : ¬ ∃ m : ℕ, 224 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 224 = r ^ 2 := by
  cases hodd; omega
private theorem exists_225 (hodd : Odd 225) (hsq : ¬ ∃ m : ℕ, 225 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 225 = r ^ 2 := by
  exact False.elim (hsq ⟨15, by decide⟩)
private theorem exists_226 (hodd : Odd 226) (hsq : ¬ ∃ m : ℕ, 226 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 226 = r ^ 2 := by
  cases hodd; omega
private theorem exists_227 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 227 = r ^ 2 := by
  refine ⟨29, 16, by norm_num, by decide⟩
private theorem exists_228 (hodd : Odd 228) (hsq : ¬ ∃ m : ℕ, 228 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 228 = r ^ 2 := by
  cases hodd; omega
private theorem exists_229 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 229 = r ^ 2 := by
  refine ⟨347, 24, by norm_num, by decide⟩
private theorem exists_230 (hodd : Odd 230) (hsq : ¬ ∃ m : ℕ, 230 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 230 = r ^ 2 := by
  cases hodd; omega
private theorem exists_231 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 231 = r ^ 2 := by
  refine ⟨1213, 38, by norm_num, by decide⟩
private theorem exists_232 (hodd : Odd 232) (hsq : ¬ ∃ m : ℕ, 232 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 232 = r ^ 2 := by
  cases hodd; omega
private theorem exists_233 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 233 = r ^ 2 := by
  refine ⟨23, 16, by norm_num, by decide⟩
private theorem exists_234 (hodd : Odd 234) (hsq : ¬ ∃ m : ℕ, 234 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 234 = r ^ 2 := by
  cases hodd; omega
private theorem exists_235 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 235 = r ^ 2 := by
  refine ⟨89, 18, by norm_num, by decide⟩
private theorem exists_236 (hodd : Odd 236) (hsq : ¬ ∃ m : ℕ, 236 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 236 = r ^ 2 := by
  cases hodd; omega
private theorem exists_237 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 237 = r ^ 2 := by
  refine ⟨19, 16, by norm_num, by decide⟩
private theorem exists_238 (hodd : Odd 238) (hsq : ¬ ∃ m : ℕ, 238 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 238 = r ^ 2 := by
  cases hodd; omega
private theorem exists_239 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 239 = r ^ 2 := by
  refine ⟨17, 16, by norm_num, by decide⟩
private theorem exists_240 (hodd : Odd 240) (hsq : ¬ ∃ m : ℕ, 240 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 240 = r ^ 2 := by
  cases hodd; omega
private theorem exists_241 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 241 = r ^ 2 := by
  refine ⟨83, 18, by norm_num, by decide⟩
private theorem exists_242 (hodd : Odd 242) (hsq : ¬ ∃ m : ℕ, 242 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 242 = r ^ 2 := by
  cases hodd; omega
private theorem exists_243 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 243 = r ^ 2 := by
  refine ⟨13, 16, by norm_num, by decide⟩
private theorem exists_244 (hodd : Odd 244) (hsq : ¬ ∃ m : ℕ, 244 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 244 = r ^ 2 := by
  cases hodd; omega
private theorem exists_245 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 245 = r ^ 2 := by
  refine ⟨11, 16, by norm_num, by decide⟩
private theorem exists_246 (hodd : Odd 246) (hsq : ¬ ∃ m : ℕ, 246 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 246 = r ^ 2 := by
  cases hodd; omega
private theorem exists_247 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 247 = r ^ 2 := by
  refine ⟨653, 30, by norm_num, by decide⟩
private theorem exists_248 (hodd : Odd 248) (hsq : ¬ ∃ m : ℕ, 248 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 248 = r ^ 2 := by
  cases hodd; omega
private theorem exists_249 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 249 = r ^ 2 := by
  refine ⟨7, 16, by norm_num, by decide⟩
private theorem exists_250 (hodd : Odd 250) (hsq : ¬ ∃ m : ℕ, 250 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 250 = r ^ 2 := by
  cases hodd; omega
private theorem exists_251 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 251 = r ^ 2 := by
  refine ⟨5, 16, by norm_num, by decide⟩
private theorem exists_252 (hodd : Odd 252) (hsq : ¬ ∃ m : ℕ, 252 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 252 = r ^ 2 := by
  cases hodd; omega
private theorem exists_253 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 253 = r ^ 2 := by
  refine ⟨3, 16, by norm_num, by decide⟩
private theorem exists_254 (hodd : Odd 254) (hsq : ¬ ∃ m : ℕ, 254 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 254 = r ^ 2 := by
  cases hodd; omega
private theorem exists_255 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 255 = r ^ 2 := by
  refine ⟨229, 22, by norm_num, by decide⟩
private theorem exists_256 (hodd : Odd 256) (hsq : ¬ ∃ m : ℕ, 256 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 256 = r ^ 2 := by
  cases hodd; omega
private theorem exists_257 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 257 = r ^ 2 := by
  refine ⟨67, 18, by norm_num, by decide⟩
private theorem exists_258 (hodd : Odd 258) (hsq : ¬ ∃ m : ℕ, 258 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 258 = r ^ 2 := by
  cases hodd; omega
private theorem exists_259 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 259 = r ^ 2 := by
  refine ⟨317, 24, by norm_num, by decide⟩
private theorem exists_260 (hodd : Odd 260) (hsq : ¬ ∃ m : ℕ, 260 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 260 = r ^ 2 := by
  cases hodd; omega
private theorem exists_261 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 261 = r ^ 2 := by
  refine ⟨139, 20, by norm_num, by decide⟩
private theorem exists_262 (hodd : Odd 262) (hsq : ¬ ∃ m : ℕ, 262 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 262 = r ^ 2 := by
  cases hodd; omega
private theorem exists_263 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 263 = r ^ 2 := by
  refine ⟨61, 18, by norm_num, by decide⟩
private theorem exists_264 (hodd : Odd 264) (hsq : ¬ ∃ m : ℕ, 264 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 264 = r ^ 2 := by
  cases hodd; omega
private theorem exists_265 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 265 = r ^ 2 := by
  refine ⟨59, 18, by norm_num, by decide⟩
private theorem exists_266 (hodd : Odd 266) (hsq : ¬ ∃ m : ℕ, 266 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 266 = r ^ 2 := by
  cases hodd; omega
private theorem exists_267 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 267 = r ^ 2 := by
  refine ⟨409, 26, by norm_num, by decide⟩
private theorem exists_268 (hodd : Odd 268) (hsq : ¬ ∃ m : ℕ, 268 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 268 = r ^ 2 := by
  cases hodd; omega
private theorem exists_269 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 269 = r ^ 2 := by
  refine ⟨131, 20, by norm_num, by decide⟩
private theorem exists_270 (hodd : Odd 270) (hsq : ¬ ∃ m : ℕ, 270 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 270 = r ^ 2 := by
  cases hodd; omega
private theorem exists_271 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 271 = r ^ 2 := by
  refine ⟨53, 18, by norm_num, by decide⟩
private theorem exists_272 (hodd : Odd 272) (hsq : ¬ ∃ m : ℕ, 272 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 272 = r ^ 2 := by
  cases hodd; omega
private theorem exists_273 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 273 = r ^ 2 := by
  refine ⟨127, 20, by norm_num, by decide⟩
private theorem exists_274 (hodd : Odd 274) (hsq : ¬ ∃ m : ℕ, 274 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 274 = r ^ 2 := by
  cases hodd; omega
private theorem exists_275 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 275 = r ^ 2 := by
  refine ⟨401, 26, by norm_num, by decide⟩
private theorem exists_276 (hodd : Odd 276) (hsq : ¬ ∃ m : ℕ, 276 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 276 = r ^ 2 := by
  cases hodd; omega
private theorem exists_277 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 277 = r ^ 2 := by
  refine ⟨47, 18, by norm_num, by decide⟩
private theorem exists_278 (hodd : Odd 278) (hsq : ¬ ∃ m : ℕ, 278 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 278 = r ^ 2 := by
  cases hodd; omega
private theorem exists_279 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 279 = r ^ 2 := by
  refine ⟨397, 26, by norm_num, by decide⟩
private theorem exists_280 (hodd : Odd 280) (hsq : ¬ ∃ m : ℕ, 280 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 280 = r ^ 2 := by
  cases hodd; omega
private theorem exists_281 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 281 = r ^ 2 := by
  refine ⟨43, 18, by norm_num, by decide⟩
private theorem exists_282 (hodd : Odd 282) (hsq : ¬ ∃ m : ℕ, 282 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 282 = r ^ 2 := by
  cases hodd; omega
private theorem exists_283 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 283 = r ^ 2 := by
  refine ⟨41, 18, by norm_num, by decide⟩
private theorem exists_284 (hodd : Odd 284) (hsq : ¬ ∃ m : ℕ, 284 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 284 = r ^ 2 := by
  cases hodd; omega
private theorem exists_285 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 285 = r ^ 2 := by
  refine ⟨199, 22, by norm_num, by decide⟩
private theorem exists_286 (hodd : Odd 286) (hsq : ¬ ∃ m : ℕ, 286 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 286 = r ^ 2 := by
  cases hodd; omega
private theorem exists_287 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 287 = r ^ 2 := by
  refine ⟨2, 17, by norm_num, by decide⟩
private theorem exists_288 (hodd : Odd 288) (hsq : ¬ ∃ m : ℕ, 288 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 288 = r ^ 2 := by
  cases hodd; omega
private theorem exists_289 (hodd : Odd 289) (hsq : ¬ ∃ m : ℕ, 289 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 289 = r ^ 2 := by
  exact False.elim (hsq ⟨17, by decide⟩)
private theorem exists_290 (hodd : Odd 290) (hsq : ¬ ∃ m : ℕ, 290 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 290 = r ^ 2 := by
  cases hodd; omega
private theorem exists_291 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 291 = r ^ 2 := by
  refine ⟨109, 20, by norm_num, by decide⟩
private theorem exists_292 (hodd : Odd 292) (hsq : ¬ ∃ m : ℕ, 292 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 292 = r ^ 2 := by
  cases hodd; omega
private theorem exists_293 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 293 = r ^ 2 := by
  refine ⟨31, 18, by norm_num, by decide⟩
private theorem exists_294 (hodd : Odd 294) (hsq : ¬ ∃ m : ℕ, 294 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 294 = r ^ 2 := by
  cases hodd; omega
private theorem exists_295 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 295 = r ^ 2 := by
  refine ⟨29, 18, by norm_num, by decide⟩
private theorem exists_296 (hodd : Odd 296) (hsq : ¬ ∃ m : ℕ, 296 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 296 = r ^ 2 := by
  cases hodd; omega
private theorem exists_297 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 297 = r ^ 2 := by
  refine ⟨103, 20, by norm_num, by decide⟩
private theorem exists_298 (hodd : Odd 298) (hsq : ¬ ∃ m : ℕ, 298 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 298 = r ^ 2 := by
  cases hodd; omega
private theorem exists_299 :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 299 = r ^ 2 := by
  refine ⟨101, 20, by norm_num, by decide⟩
private theorem exists_300 (hodd : Odd 300) (hsq : ¬ ∃ m : ℕ, 300 = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + 300 = r ^ 2 := by
  cases hodd; omega

private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_1 hodd hsq
  · exact exists_2 hodd hsq
  · exact exists_3
  · exact exists_4 hodd hsq
  · exact exists_5
  · exact exists_6 hodd hsq
  · exact exists_7
  · exact exists_8 hodd hsq
  · exact exists_9 hodd hsq
  · exact exists_10 hodd hsq
  · exact exists_11
  · exact exists_12 hodd hsq
  · exact exists_13
  · exact exists_14 hodd hsq
  · exact exists_15
  · exact exists_16 hodd hsq
  · exact exists_17
  · exact exists_18 hodd hsq
  · exact exists_19
  · exact exists_20 hodd hsq
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_21
  · exact exists_22 hodd hsq
  · exact exists_23
  · exact exists_24 hodd hsq
  · exact exists_25 hodd hsq
  · exact exists_26 hodd hsq
  · exact exists_27
  · exact exists_28 hodd hsq
  · exact exists_29
  · exact exists_30 hodd hsq
  · exact exists_31
  · exact exists_32 hodd hsq
  · exact exists_33
  · exact exists_34 hodd hsq
  · exact exists_35
  · exact exists_36 hodd hsq
  · exact exists_37
  · exact exists_38 hodd hsq
  · exact exists_39
  · exact exists_40 hodd hsq
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_41
  · exact exists_42 hodd hsq
  · exact exists_43
  · exact exists_44 hodd hsq
  · exact exists_45
  · exact exists_46 hodd hsq
  · exact exists_47
  · exact exists_48 hodd hsq
  · exact exists_49 hodd hsq
  · exact exists_50 hodd hsq
  · exact exists_51
  · exact exists_52 hodd hsq
  · exact exists_53
  · exact exists_54 hodd hsq
  · exact exists_55
  · exact exists_56 hodd hsq
  · exact exists_57
  · exact exists_58 hodd hsq
  · exact exists_59
  · exact exists_60 hodd hsq
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_61
  · exact exists_62 hodd hsq
  · exact exists_63
  · exact exists_64 hodd hsq
  · exact exists_65
  · exact exists_66 hodd hsq
  · exact exists_67
  · exact exists_68 hodd hsq
  · exact exists_69
  · exact exists_70 hodd hsq
  · exact exists_71
  · exact exists_72 hodd hsq
  · exact exists_73
  · exact exists_74 hodd hsq
  · exact exists_75
  · exact exists_76 hodd hsq
  · exact exists_77
  · exact exists_78 hodd hsq
  · exact exists_79
  · exact exists_80 hodd hsq
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_81 hodd hsq
  · exact exists_82 hodd hsq
  · exact exists_83
  · exact exists_84 hodd hsq
  · exact exists_85
  · exact exists_86 hodd hsq
  · exact exists_87
  · exact exists_88 hodd hsq
  · exact exists_89
  · exact exists_90 hodd hsq
  · exact exists_91
  · exact exists_92 hodd hsq
  · exact exists_93
  · exact exists_94 hodd hsq
  · exact exists_95
  · exact exists_96 hodd hsq
  · exact exists_97
  · exact exists_98 hodd hsq
  · exact exists_99
  · exact exists_100 hodd hsq
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_101
  · exact exists_102 hodd hsq
  · exact exists_103
  · exact exists_104 hodd hsq
  · exact exists_105
  · exact exists_106 hodd hsq
  · exact exists_107
  · exact exists_108 hodd hsq
  · exact exists_109
  · exact exists_110 hodd hsq
  · exact exists_111
  · exact exists_112 hodd hsq
  · exact exists_113
  · exact exists_114 hodd hsq
  · exact exists_115
  · exact exists_116 hodd hsq
  · exact exists_117
  · exact exists_118 hodd hsq
  · exact exists_119
  · exact exists_120 hodd hsq
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_121 hodd hsq
  · exact exists_122 hodd hsq
  · exact exists_123
  · exact exists_124 hodd hsq
  · exact exists_125
  · exact exists_126 hodd hsq
  · exact exists_127
  · exact exists_128 hodd hsq
  · exact exists_129
  · exact exists_130 hodd hsq
  · exact exists_131
  · exact exists_132 hodd hsq
  · exact exists_133
  · exact exists_134 hodd hsq
  · exact exists_135
  · exact exists_136 hodd hsq
  · exact exists_137
  · exact exists_138 hodd hsq
  · exact exists_139
  · exact exists_140 hodd hsq
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_141
  · exact exists_142 hodd hsq
  · exact exists_143
  · exact exists_144 hodd hsq
  · exact exists_145
  · exact exists_146 hodd hsq
  · exact exists_147
  · exact exists_148 hodd hsq
  · exact exists_149
  · exact exists_150 hodd hsq
  · exact exists_151
  · exact exists_152 hodd hsq
  · exact exists_153
  · exact exists_154 hodd hsq
  · exact exists_155
  · exact exists_156 hodd hsq
  · exact exists_157
  · exact exists_158 hodd hsq
  · exact exists_159
  · exact exists_160 hodd hsq
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_161
  · exact exists_162 hodd hsq
  · exact exists_163
  · exact exists_164 hodd hsq
  · exact exists_165
  · exact exists_166 hodd hsq
  · exact exists_167
  · exact exists_168 hodd hsq
  · exact exists_169 hodd hsq
  · exact exists_170 hodd hsq
  · exact exists_171
  · exact exists_172 hodd hsq
  · exact exists_173
  · exact exists_174 hodd hsq
  · exact exists_175
  · exact exists_176 hodd hsq
  · exact exists_177
  · exact exists_178 hodd hsq
  · exact exists_179
  · exact exists_180 hodd hsq
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_181
  · exact exists_182 hodd hsq
  · exact exists_183
  · exact exists_184 hodd hsq
  · exact exists_185
  · exact exists_186 hodd hsq
  · exact exists_187
  · exact exists_188 hodd hsq
  · exact exists_189
  · exact exists_190 hodd hsq
  · exact exists_191
  · exact exists_192 hodd hsq
  · exact exists_193
  · exact exists_194 hodd hsq
  · exact exists_195
  · exact exists_196 hodd hsq
  · exact exists_197
  · exact exists_198 hodd hsq
  · exact exists_199
  · exact exists_200 hodd hsq
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_201
  · exact exists_202 hodd hsq
  · exact exists_203
  · exact exists_204 hodd hsq
  · exact exists_205
  · exact exists_206 hodd hsq
  · exact exists_207
  · exact exists_208 hodd hsq
  · exact exists_209
  · exact exists_210 hodd hsq
  · exact exists_211
  · exact exists_212 hodd hsq
  · exact exists_213
  · exact exists_214 hodd hsq
  · exact exists_215
  · exact exists_216 hodd hsq
  · exact exists_217
  · exact exists_218 hodd hsq
  · exact exists_219
  · exact exists_220 hodd hsq
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_221
  · exact exists_222 hodd hsq
  · exact exists_223
  · exact exists_224 hodd hsq
  · exact exists_225 hodd hsq
  · exact exists_226 hodd hsq
  · exact exists_227
  · exact exists_228 hodd hsq
  · exact exists_229
  · exact exists_230 hodd hsq
  · exact exists_231
  · exact exists_232 hodd hsq
  · exact exists_233
  · exact exists_234 hodd hsq
  · exact exists_235
  · exact exists_236 hodd hsq
  · exact exists_237
  · exact exists_238 hodd hsq
  · exact exists_239
  · exact exists_240 hodd hsq
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_241
  · exact exists_242 hodd hsq
  · exact exists_243
  · exact exists_244 hodd hsq
  · exact exists_245
  · exact exists_246 hodd hsq
  · exact exists_247
  · exact exists_248 hodd hsq
  · exact exists_249
  · exact exists_250 hodd hsq
  · exact exists_251
  · exact exists_252 hodd hsq
  · exact exists_253
  · exact exists_254 hodd hsq
  · exact exists_255
  · exact exists_256 hodd hsq
  · exact exists_257
  · exact exists_258 hodd hsq
  · exact exists_259
  · exact exists_260 hodd hsq
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_261
  · exact exists_262 hodd hsq
  · exact exists_263
  · exact exists_264 hodd hsq
  · exact exists_265
  · exact exists_266 hodd hsq
  · exact exists_267
  · exact exists_268 hodd hsq
  · exact exists_269
  · exact exists_270 hodd hsq
  · exact exists_271
  · exact exists_272 hodd hsq
  · exact exists_273
  · exact exists_274 hodd hsq
  · exact exists_275
  · exact exists_276 hodd hsq
  · exact exists_277
  · exact exists_278 hodd hsq
  · exact exists_279
  · exact exists_280 hodd hsq
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_281
  · exact exists_282 hodd hsq
  · exact exists_283
  · exact exists_284 hodd hsq
  · exact exists_285
  · exact exists_286 hodd hsq
  · exact exists_287
  · exact exists_288 hodd hsq
  · exact exists_289 hodd hsq
  · exact exists_290 hodd hsq
  · exact exists_291
  · exact exists_292 hodd hsq
  · exact exists_293
  · exact exists_294 hodd hsq
  · exact exists_295
  · exact exists_296 hodd hsq
  · exact exists_297
  · exact exists_298 hodd hsq
  · exact exists_299
  · exact exists_300 hodd hsq

private theorem exists_of_range (n : ℕ) (hN : n ≤ 300) (hodd : Odd n) (hsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  have hhi : n ≤ 300 := hN
  have hlo : 1 ≤ n := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases Nat.lt_or_ge n 21 with hcut21 | hcut21
  · exact exists_block_1_20 n hlo (Nat.lt_succ_iff.mp hcut21) hodd hsq
  rcases Nat.lt_or_ge n 41 with hcut41 | hcut41
  · exact exists_block_21_40 n hcut21 (Nat.lt_succ_iff.mp hcut41) hodd hsq
  rcases Nat.lt_or_ge n 61 with hcut61 | hcut61
  · exact exists_block_41_60 n hcut41 (Nat.lt_succ_iff.mp hcut61) hodd hsq
  rcases Nat.lt_or_ge n 81 with hcut81 | hcut81
  · exact exists_block_61_80 n hcut61 (Nat.lt_succ_iff.mp hcut81) hodd hsq
  rcases Nat.lt_or_ge n 101 with hcut101 | hcut101
  · exact exists_block_81_100 n hcut81 (Nat.lt_succ_iff.mp hcut101) hodd hsq
  rcases Nat.lt_or_ge n 121 with hcut121 | hcut121
  · exact exists_block_101_120 n hcut101 (Nat.lt_succ_iff.mp hcut121) hodd hsq
  rcases Nat.lt_or_ge n 141 with hcut141 | hcut141
  · exact exists_block_121_140 n hcut121 (Nat.lt_succ_iff.mp hcut141) hodd hsq
  rcases Nat.lt_or_ge n 161 with hcut161 | hcut161
  · exact exists_block_141_160 n hcut141 (Nat.lt_succ_iff.mp hcut161) hodd hsq
  rcases Nat.lt_or_ge n 181 with hcut181 | hcut181
  · exact exists_block_161_180 n hcut161 (Nat.lt_succ_iff.mp hcut181) hodd hsq
  rcases Nat.lt_or_ge n 201 with hcut201 | hcut201
  · exact exists_block_181_200 n hcut181 (Nat.lt_succ_iff.mp hcut201) hodd hsq
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hcut201 (Nat.lt_succ_iff.mp hcut221) hodd hsq
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) hodd hsq
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) hodd hsq
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) hodd hsq
  exact exists_block_281_300 n hcut281 hhi hodd hsq

def H1 : Prop :=
  ∀ n : ℕ, Odd n → (¬ ∃ m : ℕ, n = m ^ 2) → n ≤ 300 →
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

def H2 : Prop :=
  ∀ n : ℕ, Odd n → (¬ ∃ m : ℕ, n = m ^ 2) → 300 < n →
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

theorem H1_holds : H1 := by
  intro n hodd hsq hN
  exact exists_of_range n hN hodd hsq

theorem main : H1 → H2 → OMA.R_oeis_a075555_R1.H2 := by
  intro h1 h2 n hodd hsq
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n hodd hsq h
  · exact h1 n hodd hsq h

end OMA.R_oeis_a075555_R1_H2_R1
