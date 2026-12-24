import OMAReductions.R_oeis_a291191_R2
import Mathlib

/-
  Every n with 1 ≤ n ≤ 160 satisfies the leftover claim H3 of oeis-a291191.R2, by explicit witnesses.
  The leftover is every n > 160.
-/

namespace OMA.R_oeis_a291191_R2_H3_R1

private theorem exists_1 (ho : Odd 1) :
    ∃ x y z w : ℕ, 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 0, 0, by norm_num, by norm_num⟩
private theorem exists_2 (ho : Odd 2) :
    ∃ x y z w : ℕ, 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) :
    ∃ x y z w : ℕ, 3 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 1, 1, by norm_num, by norm_num⟩
private theorem exists_4 (ho : Odd 4) :
    ∃ x y z w : ℕ, 4 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) :
    ∃ x y z w : ℕ, 5 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 0, 2, by norm_num, by norm_num⟩
private theorem exists_6 (ho : Odd 6) :
    ∃ x y z w : ℕ, 6 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) :
    ∃ x y z w : ℕ, 7 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 1, 1, 2, by norm_num, by norm_num⟩
private theorem exists_8 (ho : Odd 8) :
    ∃ x y z w : ℕ, 8 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) :
    ∃ x y z w : ℕ, 9 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 2, 2, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) :
    ∃ x y z w : ℕ, 10 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) :
    ∃ x y z w : ℕ, 11 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 1, 3, by norm_num, by norm_num⟩
private theorem exists_12 (ho : Odd 12) :
    ∃ x y z w : ℕ, 12 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) :
    ∃ x y z w : ℕ, 13 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 2, 0, 3, by norm_num, by norm_num⟩
private theorem exists_14 (ho : Odd 14) :
    ∃ x y z w : ℕ, 14 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) :
    ∃ x y z w : ℕ, 15 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 2, 1, 3, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) :
    ∃ x y z w : ℕ, 16 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) :
    ∃ x y z w : ℕ, 17 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 0, 4, by norm_num, by norm_num⟩
private theorem exists_18 (ho : Odd 18) :
    ∃ x y z w : ℕ, 18 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) :
    ∃ x y z w : ℕ, 19 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 1, 3, by norm_num, by norm_num⟩
private theorem exists_20 (ho : Odd 20) :
    ∃ x y z w : ℕ, 20 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) :
    ∃ x y z w : ℕ, 21 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 1, 2, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) :
    ∃ x y z w : ℕ, 22 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) :
    ∃ x y z w : ℕ, 23 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 3, 1, 3, by norm_num, by norm_num⟩
private theorem exists_24 (ho : Odd 24) :
    ∃ x y z w : ℕ, 24 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) :
    ∃ x y z w : ℕ, 25 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 0, 4, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) :
    ∃ x y z w : ℕ, 26 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) :
    ∃ x y z w : ℕ, 27 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 5, 1, 1, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) :
    ∃ x y z w : ℕ, 28 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) :
    ∃ x y z w : ℕ, 29 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 5, 0, 2, by norm_num, by norm_num⟩
private theorem exists_30 (ho : Odd 30) :
    ∃ x y z w : ℕ, 30 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) :
    ∃ x y z w : ℕ, 31 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 3, 3, 3, by norm_num, by norm_num⟩
private theorem exists_32 (ho : Odd 32) :
    ∃ x y z w : ℕ, 32 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) :
    ∃ x y z w : ℕ, 33 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 4, 4, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) :
    ∃ x y z w : ℕ, 34 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) :
    ∃ x y z w : ℕ, 35 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 3, 5, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) :
    ∃ x y z w : ℕ, 36 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) :
    ∃ x y z w : ℕ, 37 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 6, 0, 1, by norm_num, by norm_num⟩
private theorem exists_38 (ho : Odd 38) :
    ∃ x y z w : ℕ, 38 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) :
    ∃ x y z w : ℕ, 39 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 2, 3, 5, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) :
    ∃ x y z w : ℕ, 40 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) :
    ∃ x y z w : ℕ, 41 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 2, 6, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) :
    ∃ x y z w : ℕ, 42 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) :
    ∃ x y z w : ℕ, 43 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 3, 5, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) :
    ∃ x y z w : ℕ, 44 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) :
    ∃ x y z w : ℕ, 45 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 2, 4, 5, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) :
    ∃ x y z w : ℕ, 46 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) :
    ∃ x y z w : ℕ, 47 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 1, 3, 6, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) :
    ∃ x y z w : ℕ, 48 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) :
    ∃ x y z w : ℕ, 49 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 2, 3, 6, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) :
    ∃ x y z w : ℕ, 50 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) :
    ∃ x y z w : ℕ, 51 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 1, 7, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) :
    ∃ x y z w : ℕ, 52 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) :
    ∃ x y z w : ℕ, 53 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 4, 6, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) :
    ∃ x y z w : ℕ, 54 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) :
    ∃ x y z w : ℕ, 55 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 1, 2, 7, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) :
    ∃ x y z w : ℕ, 56 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) :
    ∃ x y z w : ℕ, 57 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 2, 2, 7, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) :
    ∃ x y z w : ℕ, 58 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) :
    ∃ x y z w : ℕ, 59 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 3, 7, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) :
    ∃ x y z w : ℕ, 60 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) :
    ∃ x y z w : ℕ, 61 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 3, 6, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) :
    ∃ x y z w : ℕ, 62 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) :
    ∃ x y z w : ℕ, 63 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 3, 2, 7, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) :
    ∃ x y z w : ℕ, 64 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) :
    ∃ x y z w : ℕ, 65 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 0, 8, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) :
    ∃ x y z w : ℕ, 66 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) :
    ∃ x y z w : ℕ, 67 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 7, 3, 3, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) :
    ∃ x y z w : ℕ, 68 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) :
    ∃ x y z w : ℕ, 69 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 2, 8, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) :
    ∃ x y z w : ℕ, 70 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) :
    ∃ x y z w : ℕ, 71 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 6, 3, 5, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) :
    ∃ x y z w : ℕ, 72 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) :
    ∃ x y z w : ℕ, 73 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 0, 8, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) :
    ∃ x y z w : ℕ, 74 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) :
    ∃ x y z w : ℕ, 75 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 7, 1, 5, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) :
    ∃ x y z w : ℕ, 76 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) :
    ∃ x y z w : ℕ, 77 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 8, 2, 3, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) :
    ∃ x y z w : ℕ, 78 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) :
    ∃ x y z w : ℕ, 79 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 5, 1, 7, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) :
    ∃ x y z w : ℕ, 80 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) :
    ∃ x y z w : ℕ, 81 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 1, 8, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) :
    ∃ x y z w : ℕ, 82 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) :
    ∃ x y z w : ℕ, 83 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 1, 9, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) :
    ∃ x y z w : ℕ, 84 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) :
    ∃ x y z w : ℕ, 85 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 2, 0, 9, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) :
    ∃ x y z w : ℕ, 86 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) :
    ∃ x y z w : ℕ, 87 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 5, 5, 6, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) :
    ∃ x y z w : ℕ, 88 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) :
    ∃ x y z w : ℕ, 89 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 7, 2, 6, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) :
    ∃ x y z w : ℕ, 90 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) :
    ∃ x y z w : ℕ, 91 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 9, 1, 3, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) :
    ∃ x y z w : ℕ, 92 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) :
    ∃ x y z w : ℕ, 93 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 2, 6, 7, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) :
    ∃ x y z w : ℕ, 94 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) :
    ∃ x y z w : ℕ, 95 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 3, 6, 7, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) :
    ∃ x y z w : ℕ, 96 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) :
    ∃ x y z w : ℕ, 97 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 0, 9, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) :
    ∃ x y z w : ℕ, 98 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) :
    ∃ x y z w : ℕ, 99 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 7, 7, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) :
    ∃ x y z w : ℕ, 100 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) :
    ∃ x y z w : ℕ, 101 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 0, 10, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) :
    ∃ x y z w : ℕ, 102 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) :
    ∃ x y z w : ℕ, 103 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 2, 7, 7, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) :
    ∃ x y z w : ℕ, 104 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) :
    ∃ x y z w : ℕ, 105 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 5, 8, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) :
    ∃ x y z w : ℕ, 106 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) :
    ∃ x y z w : ℕ, 107 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 5, 9, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) :
    ∃ x y z w : ℕ, 108 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) :
    ∃ x y z w : ℕ, 109 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 6, 8, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) :
    ∃ x y z w : ℕ, 110 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) :
    ∃ x y z w : ℕ, 111 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 2, 5, 9, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) :
    ∃ x y z w : ℕ, 112 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) :
    ∃ x y z w : ℕ, 113 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 4, 9, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) :
    ∃ x y z w : ℕ, 114 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) :
    ∃ x y z w : ℕ, 115 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 5, 9, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) :
    ∃ x y z w : ℕ, 116 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) :
    ∃ x y z w : ℕ, 117 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 4, 10, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) :
    ∃ x y z w : ℕ, 118 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) :
    ∃ x y z w : ℕ, 119 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 3, 3, 10, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) :
    ∃ x y z w : ℕ, 120 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) :
    ∃ x y z w : ℕ, 121 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 6, 2, 9, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) :
    ∃ x y z w : ℕ, 122 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) :
    ∃ x y z w : ℕ, 123 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 7, 5, 7, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) :
    ∃ x y z w : ℕ, 124 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) :
    ∃ x y z w : ℕ, 125 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 4, 10, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) :
    ∃ x y z w : ℕ, 126 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) :
    ∃ x y z w : ℕ, 127 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 3, 6, 9, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) :
    ∃ x y z w : ℕ, 128 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) :
    ∃ x y z w : ℕ, 129 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 7, 8, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) :
    ∃ x y z w : ℕ, 130 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) :
    ∃ x y z w : ℕ, 131 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 3, 11, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) :
    ∃ x y z w : ℕ, 132 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) :
    ∃ x y z w : ℕ, 133 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 6, 9, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) :
    ∃ x y z w : ℕ, 134 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) :
    ∃ x y z w : ℕ, 135 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 2, 3, 11, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) :
    ∃ x y z w : ℕ, 136 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) :
    ∃ x y z w : ℕ, 137 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 6, 1, 10, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) :
    ∃ x y z w : ℕ, 138 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) :
    ∃ x y z w : ℕ, 139 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 3, 11, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) :
    ∃ x y z w : ℕ, 140 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) :
    ∃ x y z w : ℕ, 141 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 2, 11, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) :
    ∃ x y z w : ℕ, 142 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) :
    ∃ x y z w : ℕ, 143 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 3, 2, 11, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) :
    ∃ x y z w : ℕ, 144 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) :
    ∃ x y z w : ℕ, 145 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 6, 3, 10, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) :
    ∃ x y z w : ℕ, 146 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) :
    ∃ x y z w : ℕ, 147 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 11, 1, 5, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) :
    ∃ x y z w : ℕ, 148 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) :
    ∃ x y z w : ℕ, 149 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 1, 2, 12, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) :
    ∃ x y z w : ℕ, 150 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) :
    ∃ x y z w : ℕ, 151 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 5, 2, 11, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) :
    ∃ x y z w : ℕ, 152 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_153 (ho : Odd 153) :
    ∃ x y z w : ℕ, 153 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 4, 4, 11, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) :
    ∃ x y z w : ℕ, 154 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_155 (ho : Odd 155) :
    ∃ x y z w : ℕ, 155 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 11, 3, 5, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) :
    ∃ x y z w : ℕ, 156 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_157 (ho : Odd 157) :
    ∃ x y z w : ℕ, 157 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 3, 2, 12, by norm_num, by norm_num⟩
private theorem exists_158 (ho : Odd 158) :
    ∃ x y z w : ℕ, 158 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_159 (ho : Odd 159) :
    ∃ x y z w : ℕ, 159 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 6, 1, 11, by norm_num, by norm_num⟩
private theorem exists_160 (ho : Odd 160) :
    ∃ x y z w : ℕ, 160 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_1 ho
  · exact exists_2 ho
  · exact exists_3 ho
  · exact exists_4 ho
  · exact exists_5 ho
  · exact exists_6 ho
  · exact exists_7 ho
  · exact exists_8 ho
  · exact exists_9 ho
  · exact exists_10 ho
  · exact exists_11 ho
  · exact exists_12 ho
  · exact exists_13 ho
  · exact exists_14 ho
  · exact exists_15 ho
  · exact exists_16 ho
  · exact exists_17 ho
  · exact exists_18 ho
  · exact exists_19 ho
  · exact exists_20 ho
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_21 ho
  · exact exists_22 ho
  · exact exists_23 ho
  · exact exists_24 ho
  · exact exists_25 ho
  · exact exists_26 ho
  · exact exists_27 ho
  · exact exists_28 ho
  · exact exists_29 ho
  · exact exists_30 ho
  · exact exists_31 ho
  · exact exists_32 ho
  · exact exists_33 ho
  · exact exists_34 ho
  · exact exists_35 ho
  · exact exists_36 ho
  · exact exists_37 ho
  · exact exists_38 ho
  · exact exists_39 ho
  · exact exists_40 ho
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_41 ho
  · exact exists_42 ho
  · exact exists_43 ho
  · exact exists_44 ho
  · exact exists_45 ho
  · exact exists_46 ho
  · exact exists_47 ho
  · exact exists_48 ho
  · exact exists_49 ho
  · exact exists_50 ho
  · exact exists_51 ho
  · exact exists_52 ho
  · exact exists_53 ho
  · exact exists_54 ho
  · exact exists_55 ho
  · exact exists_56 ho
  · exact exists_57 ho
  · exact exists_58 ho
  · exact exists_59 ho
  · exact exists_60 ho
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_61 ho
  · exact exists_62 ho
  · exact exists_63 ho
  · exact exists_64 ho
  · exact exists_65 ho
  · exact exists_66 ho
  · exact exists_67 ho
  · exact exists_68 ho
  · exact exists_69 ho
  · exact exists_70 ho
  · exact exists_71 ho
  · exact exists_72 ho
  · exact exists_73 ho
  · exact exists_74 ho
  · exact exists_75 ho
  · exact exists_76 ho
  · exact exists_77 ho
  · exact exists_78 ho
  · exact exists_79 ho
  · exact exists_80 ho
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_81 ho
  · exact exists_82 ho
  · exact exists_83 ho
  · exact exists_84 ho
  · exact exists_85 ho
  · exact exists_86 ho
  · exact exists_87 ho
  · exact exists_88 ho
  · exact exists_89 ho
  · exact exists_90 ho
  · exact exists_91 ho
  · exact exists_92 ho
  · exact exists_93 ho
  · exact exists_94 ho
  · exact exists_95 ho
  · exact exists_96 ho
  · exact exists_97 ho
  · exact exists_98 ho
  · exact exists_99 ho
  · exact exists_100 ho
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_101 ho
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
  · exact exists_106 ho
  · exact exists_107 ho
  · exact exists_108 ho
  · exact exists_109 ho
  · exact exists_110 ho
  · exact exists_111 ho
  · exact exists_112 ho
  · exact exists_113 ho
  · exact exists_114 ho
  · exact exists_115 ho
  · exact exists_116 ho
  · exact exists_117 ho
  · exact exists_118 ho
  · exact exists_119 ho
  · exact exists_120 ho
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_121 ho
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
  · exact exists_126 ho
  · exact exists_127 ho
  · exact exists_128 ho
  · exact exists_129 ho
  · exact exists_130 ho
  · exact exists_131 ho
  · exact exists_132 ho
  · exact exists_133 ho
  · exact exists_134 ho
  · exact exists_135 ho
  · exact exists_136 ho
  · exact exists_137 ho
  · exact exists_138 ho
  · exact exists_139 ho
  · exact exists_140 ho
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_141 ho
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho
  · exact exists_156 ho
  · exact exists_157 ho
  · exact exists_158 ho
  · exact exists_159 ho
  · exact exists_160 ho

private theorem exists_of_range (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 160) (ho : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hn (Nat.lt_succ_iff.mp h21) ho
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) ho
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) ho
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) ho
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) ho
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) ho
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) ho
  exact exists_block_141_160 n h141 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 160 → 0 < n → Odd n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 160 < n → 0 < n → Odd n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

theorem H1_holds : H1 := by
  intro n hn hN hl ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2.H3 := by
  intro h1 h2 n hl ho
  rcases Nat.lt_or_ge 160 n with h | h
  · exact h2 n h hl ho
  · exact h1 n (by omega) h hl ho

end OMA.R_oeis_a291191_R2_H3_R1
