import OMAReductions.R_oeis_a397155_R2
import Mathlib

/-
  Every n with 1 < n ≤ 121 satisfies the leftover claim H1 of oeis-a397155.R2, by explicit witnesses.
  The leftover is every n > 121.
-/

namespace OMA.R_oeis_a397155_R2_H1_R1

private theorem exists_2 (ho : Odd 2) (_h1 : 1 < 2) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 2 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) (_h1 : 1 < 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 3 ^ 3 = 2 * q + r :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (ho : Odd 4) (_h1 : 1 < 4) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 4 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) (_h1 : 1 < 5) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 5 ^ 3 = 2 * q + r :=
  ⟨11, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (ho : Odd 6) (_h1 : 1 < 6) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 6 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) (_h1 : 1 < 7) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 7 ^ 3 = 2 * q + r :=
  ⟨3, 337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (ho : Odd 8) (_h1 : 1 < 8) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 8 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) (_h1 : 1 < 9) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9 ^ 3 = 2 * q + r :=
  ⟨5, 719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) (_h1 : 1 < 10) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 10 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) (_h1 : 1 < 11) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 11 ^ 3 = 2 * q + r :=
  ⟨2, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (ho : Odd 12) (_h1 : 1 < 12) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 12 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) (_h1 : 1 < 13) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 13 ^ 3 = 2 * q + r :=
  ⟨43, 2111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (ho : Odd 14) (_h1 : 1 < 14) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 14 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) (_h1 : 1 < 15) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 15 ^ 3 = 2 * q + r :=
  ⟨2, 3371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) (_h1 : 1 < 16) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 16 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) (_h1 : 1 < 17) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 17 ^ 3 = 2 * q + r :=
  ⟨2, 4909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (ho : Odd 18) (_h1 : 1 < 18) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 18 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) (_h1 : 1 < 19) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 19 ^ 3 = 2 * q + r :=
  ⟨13, 6833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (ho : Odd 20) (_h1 : 1 < 20) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 20 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) (_h1 : 1 < 21) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 21 ^ 3 = 2 * q + r :=
  ⟨2, 9257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) (_h1 : 1 < 22) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 22 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) (_h1 : 1 < 23) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 23 ^ 3 = 2 * q + r :=
  ⟨2, 12163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (ho : Odd 24) (_h1 : 1 < 24) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 24 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) (_h1 : 1 < 25) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 25 ^ 3 = 2 * q + r :=
  ⟨3, 15619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) (_h1 : 1 < 26) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 26 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) (_h1 : 1 < 27) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 27 ^ 3 = 2 * q + r :=
  ⟨11, 19661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) (_h1 : 1 < 28) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 28 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) (_h1 : 1 < 29) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 29 ^ 3 = 2 * q + r :=
  ⟨5, 24379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (ho : Odd 30) (_h1 : 1 < 30) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 30 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) (_h1 : 1 < 31) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 31 ^ 3 = 2 * q + r :=
  ⟨19, 29753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (ho : Odd 32) (_h1 : 1 < 32) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 32 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) (_h1 : 1 < 33) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 33 ^ 3 = 2 * q + r :=
  ⟨2, 35933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) (_h1 : 1 < 34) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 34 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) (_h1 : 1 < 35) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 35 ^ 3 = 2 * q + r :=
  ⟨11, 42853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) (_h1 : 1 < 36) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 36 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) (_h1 : 1 < 37) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 37 ^ 3 = 2 * q + r :=
  ⟨3, 50647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : Odd 38) (_h1 : 1 < 38) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 38 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) (_h1 : 1 < 39) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 39 ^ 3 = 2 * q + r :=
  ⟨19, 59281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) (_h1 : 1 < 40) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 40 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) (_h1 : 1 < 41) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 41 ^ 3 = 2 * q + r :=
  ⟨2, 68917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) (_h1 : 1 < 42) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 42 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) (_h1 : 1 < 43) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 43 ^ 3 = 2 * q + r :=
  ⟨7, 79493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) (_h1 : 1 < 44) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 44 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) (_h1 : 1 < 45) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 45 ^ 3 = 2 * q + r :=
  ⟨2, 91121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) (_h1 : 1 < 46) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 46 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) (_h1 : 1 < 47) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 47 ^ 3 = 2 * q + r :=
  ⟨5, 103813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) (_h1 : 1 < 48) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 48 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) (_h1 : 1 < 49) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 49 ^ 3 = 2 * q + r :=
  ⟨3, 117643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) (_h1 : 1 < 50) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 50 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) (_h1 : 1 < 51) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 51 ^ 3 = 2 * q + r :=
  ⟨2, 132647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) (_h1 : 1 < 52) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 52 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) (_h1 : 1 < 53) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 53 ^ 3 = 2 * q + r :=
  ⟨2, 148873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) (_h1 : 1 < 54) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 54 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) (_h1 : 1 < 55) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 55 ^ 3 = 2 * q + r :=
  ⟨13, 166349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) (_h1 : 1 < 56) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 56 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) (_h1 : 1 < 57) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 57 ^ 3 = 2 * q + r :=
  ⟨2, 185189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) (_h1 : 1 < 58) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 58 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) (_h1 : 1 < 59) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 59 ^ 3 = 2 * q + r :=
  ⟨11, 205357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) (_h1 : 1 < 60) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 60 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) (_h1 : 1 < 61) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 61 ^ 3 = 2 * q + r :=
  ⟨19, 226943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) (_h1 : 1 < 62) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 62 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) (_h1 : 1 < 63) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 63 ^ 3 = 2 * q + r :=
  ⟨2, 250043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) (_h1 : 1 < 64) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 64 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) (_h1 : 1 < 65) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 65 ^ 3 = 2 * q + r :=
  ⟨17, 274591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) (_h1 : 1 < 66) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 66 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) (_h1 : 1 < 67) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 67 ^ 3 = 2 * q + r :=
  ⟨3, 300757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) (_h1 : 1 < 68) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 68 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) (_h1 : 1 < 69) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 69 ^ 3 = 2 * q + r :=
  ⟨83, 328343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) (_h1 : 1 < 70) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 70 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) (_h1 : 1 < 71) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 71 ^ 3 = 2 * q + r :=
  ⟨41, 357829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) (_h1 : 1 < 72) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 72 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) (_h1 : 1 < 73) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 73 ^ 3 = 2 * q + r :=
  ⟨7, 389003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) (_h1 : 1 < 74) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 74 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) (_h1 : 1 < 75) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 75 ^ 3 = 2 * q + r :=
  ⟨37, 421801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) (_h1 : 1 < 76) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 76 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) (_h1 : 1 < 77) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 77 ^ 3 = 2 * q + r :=
  ⟨2, 456529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) (_h1 : 1 < 78) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 78 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) (_h1 : 1 < 79) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 79 ^ 3 = 2 * q + r :=
  ⟨13, 493013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) (_h1 : 1 < 80) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 80 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) (_h1 : 1 < 81) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 81 ^ 3 = 2 * q + r :=
  ⟨29, 531383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) (_h1 : 1 < 82) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 82 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) (_h1 : 1 < 83) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 83 ^ 3 = 2 * q + r :=
  ⟨2, 571783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) (_h1 : 1 < 84) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 84 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) (_h1 : 1 < 85) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 85 ^ 3 = 2 * q + r :=
  ⟨31, 614063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) (_h1 : 1 < 86) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 86 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) (_h1 : 1 < 87) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 87 ^ 3 = 2 * q + r :=
  ⟨13, 658477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) (_h1 : 1 < 88) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 88 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) (_h1 : 1 < 89) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 89 ^ 3 = 2 * q + r :=
  ⟨11, 704947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) (_h1 : 1 < 90) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 90 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) (_h1 : 1 < 91) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 91 ^ 3 = 2 * q + r :=
  ⟨37, 753497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) (_h1 : 1 < 92) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 92 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) (_h1 : 1 < 93) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 93 ^ 3 = 2 * q + r :=
  ⟨37, 804283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) (_h1 : 1 < 94) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 94 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) (_h1 : 1 < 95) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 95 ^ 3 = 2 * q + r :=
  ⟨3, 857369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) (_h1 : 1 < 96) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 96 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) (_h1 : 1 < 97) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 97 ^ 3 = 2 * q + r :=
  ⟨13, 912647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) (_h1 : 1 < 98) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 98 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) (_h1 : 1 < 99) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 99 ^ 3 = 2 * q + r :=
  ⟨19, 970261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) (_h1 : 1 < 100) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 100 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) (_h1 : 1 < 101) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 101 ^ 3 = 2 * q + r :=
  ⟨2, 1030297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) (_h1 : 1 < 102) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 102 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) (_h1 : 1 < 103) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 103 ^ 3 = 2 * q + r :=
  ⟨7, 1092713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) (_h1 : 1 < 104) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 104 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) (_h1 : 1 < 105) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 105 ^ 3 = 2 * q + r :=
  ⟨2, 1157621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) (_h1 : 1 < 106) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 106 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) (_h1 : 1 < 107) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 107 ^ 3 = 2 * q + r :=
  ⟨17, 1225009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) (_h1 : 1 < 108) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 108 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) (_h1 : 1 < 109) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 109 ^ 3 = 2 * q + r :=
  ⟨13, 1295003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) (_h1 : 1 < 110) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 110 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) (_h1 : 1 < 111) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 111 ^ 3 = 2 * q + r :=
  ⟨7, 1367617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) (_h1 : 1 < 112) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 112 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) (_h1 : 1 < 113) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 113 ^ 3 = 2 * q + r :=
  ⟨5, 1442887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) (_h1 : 1 < 114) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 114 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) (_h1 : 1 < 115) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 115 ^ 3 = 2 * q + r :=
  ⟨37, 1520801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) (_h1 : 1 < 116) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 116 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) (_h1 : 1 < 117) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 117 ^ 3 = 2 * q + r :=
  ⟨2, 1601609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) (_h1 : 1 < 118) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 118 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) (_h1 : 1 < 119) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 119 ^ 3 = 2 * q + r :=
  ⟨3, 1685153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) (_h1 : 1 < 120) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 120 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) (_h1 : 1 < 121) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 121 ^ 3 = 2 * q + r :=
  ⟨139, 1771283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_2 ho _h1
  · exact exists_3 ho _h1
  · exact exists_4 ho _h1
  · exact exists_5 ho _h1
  · exact exists_6 ho _h1
  · exact exists_7 ho _h1
  · exact exists_8 ho _h1
  · exact exists_9 ho _h1
  · exact exists_10 ho _h1
  · exact exists_11 ho _h1
  · exact exists_12 ho _h1
  · exact exists_13 ho _h1
  · exact exists_14 ho _h1
  · exact exists_15 ho _h1
  · exact exists_16 ho _h1
  · exact exists_17 ho _h1
  · exact exists_18 ho _h1
  · exact exists_19 ho _h1
  · exact exists_20 ho _h1
  · exact exists_21 ho _h1
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_22 ho _h1
  · exact exists_23 ho _h1
  · exact exists_24 ho _h1
  · exact exists_25 ho _h1
  · exact exists_26 ho _h1
  · exact exists_27 ho _h1
  · exact exists_28 ho _h1
  · exact exists_29 ho _h1
  · exact exists_30 ho _h1
  · exact exists_31 ho _h1
  · exact exists_32 ho _h1
  · exact exists_33 ho _h1
  · exact exists_34 ho _h1
  · exact exists_35 ho _h1
  · exact exists_36 ho _h1
  · exact exists_37 ho _h1
  · exact exists_38 ho _h1
  · exact exists_39 ho _h1
  · exact exists_40 ho _h1
  · exact exists_41 ho _h1
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_42 ho _h1
  · exact exists_43 ho _h1
  · exact exists_44 ho _h1
  · exact exists_45 ho _h1
  · exact exists_46 ho _h1
  · exact exists_47 ho _h1
  · exact exists_48 ho _h1
  · exact exists_49 ho _h1
  · exact exists_50 ho _h1
  · exact exists_51 ho _h1
  · exact exists_52 ho _h1
  · exact exists_53 ho _h1
  · exact exists_54 ho _h1
  · exact exists_55 ho _h1
  · exact exists_56 ho _h1
  · exact exists_57 ho _h1
  · exact exists_58 ho _h1
  · exact exists_59 ho _h1
  · exact exists_60 ho _h1
  · exact exists_61 ho _h1
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_62 ho _h1
  · exact exists_63 ho _h1
  · exact exists_64 ho _h1
  · exact exists_65 ho _h1
  · exact exists_66 ho _h1
  · exact exists_67 ho _h1
  · exact exists_68 ho _h1
  · exact exists_69 ho _h1
  · exact exists_70 ho _h1
  · exact exists_71 ho _h1
  · exact exists_72 ho _h1
  · exact exists_73 ho _h1
  · exact exists_74 ho _h1
  · exact exists_75 ho _h1
  · exact exists_76 ho _h1
  · exact exists_77 ho _h1
  · exact exists_78 ho _h1
  · exact exists_79 ho _h1
  · exact exists_80 ho _h1
  · exact exists_81 ho _h1
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_82 ho _h1
  · exact exists_83 ho _h1
  · exact exists_84 ho _h1
  · exact exists_85 ho _h1
  · exact exists_86 ho _h1
  · exact exists_87 ho _h1
  · exact exists_88 ho _h1
  · exact exists_89 ho _h1
  · exact exists_90 ho _h1
  · exact exists_91 ho _h1
  · exact exists_92 ho _h1
  · exact exists_93 ho _h1
  · exact exists_94 ho _h1
  · exact exists_95 ho _h1
  · exact exists_96 ho _h1
  · exact exists_97 ho _h1
  · exact exists_98 ho _h1
  · exact exists_99 ho _h1
  · exact exists_100 ho _h1
  · exact exists_101 ho _h1
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_102 ho _h1
  · exact exists_103 ho _h1
  · exact exists_104 ho _h1
  · exact exists_105 ho _h1
  · exact exists_106 ho _h1
  · exact exists_107 ho _h1
  · exact exists_108 ho _h1
  · exact exists_109 ho _h1
  · exact exists_110 ho _h1
  · exact exists_111 ho _h1
  · exact exists_112 ho _h1
  · exact exists_113 ho _h1
  · exact exists_114 ho _h1
  · exact exists_115 ho _h1
  · exact exists_116 ho _h1
  · exact exists_117 ho _h1
  · exact exists_118 ho _h1
  · exact exists_119 ho _h1
  · exact exists_120 ho _h1
  · exact exists_121 ho _h1

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 121) (ho : Odd n) (_h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22) ho _h1
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) ho _h1
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) ho _h1
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) ho _h1
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) ho _h1
  exact exists_block_102_121 n h102 hN ho _h1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 121 → Odd n → 1 < n →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop :=
  ∀ n : ℕ, 121 < n → Odd n → 1 < n →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hn hN ho _h1
  exact exists_of_range n hn hN ho _h1

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2.H1 := by
  intro h1 h2 n ho h1n
  rcases Nat.lt_or_ge 121 n with h | h
  · exact h2 n h ho h1n
  · exact h1 n h1n h ho h1n

end OMA.R_oeis_a397155_R2_H1_R1
