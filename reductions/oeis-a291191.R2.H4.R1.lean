import OMAReductions.R_oeis_a291191_R2
import Mathlib

/-
  Every n with 1 ≤ n ≤ 160 satisfies the leftover claim H4 of oeis-a291191.R2, by explicit witnesses.
  The leftover is every n > 160.
-/

namespace OMA.R_oeis_a291191_R2_H4_R1

private theorem exists_1 (hd : ¬ 32 ∣ 1) :
    ∃ x y z w : ℕ, 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 1, by norm_num, by norm_num⟩
private theorem exists_2 (hd : ¬ 32 ∣ 2) :
    ∃ x y z w : ℕ, 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 1, by norm_num, by norm_num⟩
private theorem exists_3 (hd : ¬ 32 ∣ 3) :
    ∃ x y z w : ℕ, 3 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 1, by norm_num, by norm_num⟩
private theorem exists_4 (hd : ¬ 32 ∣ 4) :
    ∃ x y z w : ℕ, 4 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 2, by norm_num, by norm_num⟩
private theorem exists_5 (hd : ¬ 32 ∣ 5) :
    ∃ x y z w : ℕ, 5 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 2, by norm_num, by norm_num⟩
private theorem exists_6 (hd : ¬ 32 ∣ 6) :
    ∃ x y z w : ℕ, 6 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 2, by norm_num, by norm_num⟩
private theorem exists_7 (hd : ¬ 32 ∣ 7) :
    ∃ x y z w : ℕ, 7 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 1, by norm_num, by norm_num⟩
private theorem exists_8 (hd : ¬ 32 ∣ 8) :
    ∃ x y z w : ℕ, 8 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 2, by norm_num, by norm_num⟩
private theorem exists_9 (hd : ¬ 32 ∣ 9) :
    ∃ x y z w : ℕ, 9 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 3, by norm_num, by norm_num⟩
private theorem exists_10 (hd : ¬ 32 ∣ 10) :
    ∃ x y z w : ℕ, 10 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 3, by norm_num, by norm_num⟩
private theorem exists_11 (hd : ¬ 32 ∣ 11) :
    ∃ x y z w : ℕ, 11 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 3, by norm_num, by norm_num⟩
private theorem exists_12 (hd : ¬ 32 ∣ 12) :
    ∃ x y z w : ℕ, 12 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 0, by norm_num, by norm_num⟩
private theorem exists_13 (hd : ¬ 32 ∣ 13) :
    ∃ x y z w : ℕ, 13 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 3, by norm_num, by norm_num⟩
private theorem exists_14 (hd : ¬ 32 ∣ 14) :
    ∃ x y z w : ℕ, 14 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 3, by norm_num, by norm_num⟩
private theorem exists_15 (hd : ¬ 32 ∣ 15) :
    ∃ x y z w : ℕ, 15 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 3, by norm_num, by norm_num⟩
private theorem exists_16 (hd : ¬ 32 ∣ 16) :
    ∃ x y z w : ℕ, 16 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 4, by norm_num, by norm_num⟩
private theorem exists_17 (hd : ¬ 32 ∣ 17) :
    ∃ x y z w : ℕ, 17 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 4, by norm_num, by norm_num⟩
private theorem exists_18 (hd : ¬ 32 ∣ 18) :
    ∃ x y z w : ℕ, 18 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 3, by norm_num, by norm_num⟩
private theorem exists_19 (hd : ¬ 32 ∣ 19) :
    ∃ x y z w : ℕ, 19 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 3, by norm_num, by norm_num⟩
private theorem exists_20 (hd : ¬ 32 ∣ 20) :
    ∃ x y z w : ℕ, 20 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 4, by norm_num, by norm_num⟩
private theorem exists_21 (hd : ¬ 32 ∣ 21) :
    ∃ x y z w : ℕ, 21 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 4, by norm_num, by norm_num⟩
private theorem exists_22 (hd : ¬ 32 ∣ 22) :
    ∃ x y z w : ℕ, 22 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 4, by norm_num, by norm_num⟩
private theorem exists_23 (hd : ¬ 32 ∣ 23) :
    ∃ x y z w : ℕ, 23 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 3, by norm_num, by norm_num⟩
private theorem exists_24 (hd : ¬ 32 ∣ 24) :
    ∃ x y z w : ℕ, 24 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 0, by norm_num, by norm_num⟩
private theorem exists_25 (hd : ¬ 32 ∣ 25) :
    ∃ x y z w : ℕ, 25 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 5, by norm_num, by norm_num⟩
private theorem exists_26 (hd : ¬ 32 ∣ 26) :
    ∃ x y z w : ℕ, 26 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 5, by norm_num, by norm_num⟩
private theorem exists_27 (hd : ¬ 32 ∣ 27) :
    ∃ x y z w : ℕ, 27 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 5, by norm_num, by norm_num⟩
private theorem exists_28 (hd : ¬ 32 ∣ 28) :
    ∃ x y z w : ℕ, 28 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 4, by norm_num, by norm_num⟩
private theorem exists_29 (hd : ¬ 32 ∣ 29) :
    ∃ x y z w : ℕ, 29 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 5, by norm_num, by norm_num⟩
private theorem exists_30 (hd : ¬ 32 ∣ 30) :
    ∃ x y z w : ℕ, 30 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 5, by norm_num, by norm_num⟩
private theorem exists_31 (hd : ¬ 32 ∣ 31) :
    ∃ x y z w : ℕ, 31 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 5, by norm_num, by norm_num⟩
private theorem exists_32 (hd : ¬ 32 ∣ 32) :
    ∃ x y z w : ℕ, 32 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_33 (hd : ¬ 32 ∣ 33) :
    ∃ x y z w : ℕ, 33 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 3, by norm_num, by norm_num⟩
private theorem exists_34 (hd : ¬ 32 ∣ 34) :
    ∃ x y z w : ℕ, 34 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 5, by norm_num, by norm_num⟩
private theorem exists_35 (hd : ¬ 32 ∣ 35) :
    ∃ x y z w : ℕ, 35 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 5, by norm_num, by norm_num⟩
private theorem exists_36 (hd : ¬ 32 ∣ 36) :
    ∃ x y z w : ℕ, 36 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 6, by norm_num, by norm_num⟩
private theorem exists_37 (hd : ¬ 32 ∣ 37) :
    ∃ x y z w : ℕ, 37 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 6, by norm_num, by norm_num⟩
private theorem exists_38 (hd : ¬ 32 ∣ 38) :
    ∃ x y z w : ℕ, 38 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 6, by norm_num, by norm_num⟩
private theorem exists_39 (hd : ¬ 32 ∣ 39) :
    ∃ x y z w : ℕ, 39 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 5, by norm_num, by norm_num⟩
private theorem exists_40 (hd : ¬ 32 ∣ 40) :
    ∃ x y z w : ℕ, 40 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 6, by norm_num, by norm_num⟩
private theorem exists_41 (hd : ¬ 32 ∣ 41) :
    ∃ x y z w : ℕ, 41 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 5, by norm_num, by norm_num⟩
private theorem exists_42 (hd : ¬ 32 ∣ 42) :
    ∃ x y z w : ℕ, 42 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 6, by norm_num, by norm_num⟩
private theorem exists_43 (hd : ¬ 32 ∣ 43) :
    ∃ x y z w : ℕ, 43 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 5, by norm_num, by norm_num⟩
private theorem exists_44 (hd : ¬ 32 ∣ 44) :
    ∃ x y z w : ℕ, 44 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 2, 2, 0, by norm_num, by norm_num⟩
private theorem exists_45 (hd : ¬ 32 ∣ 45) :
    ∃ x y z w : ℕ, 45 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 6, by norm_num, by norm_num⟩
private theorem exists_46 (hd : ¬ 32 ∣ 46) :
    ∃ x y z w : ℕ, 46 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 6, by norm_num, by norm_num⟩
private theorem exists_47 (hd : ¬ 32 ∣ 47) :
    ∃ x y z w : ℕ, 47 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 3, 3, by norm_num, by norm_num⟩
private theorem exists_48 (hd : ¬ 32 ∣ 48) :
    ∃ x y z w : ℕ, 48 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 6, by norm_num, by norm_num⟩
private theorem exists_49 (hd : ¬ 32 ∣ 49) :
    ∃ x y z w : ℕ, 49 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 7, by norm_num, by norm_num⟩
private theorem exists_50 (hd : ¬ 32 ∣ 50) :
    ∃ x y z w : ℕ, 50 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 7, by norm_num, by norm_num⟩
private theorem exists_51 (hd : ¬ 32 ∣ 51) :
    ∃ x y z w : ℕ, 51 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 7, by norm_num, by norm_num⟩
private theorem exists_52 (hd : ¬ 32 ∣ 52) :
    ∃ x y z w : ℕ, 52 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 6, by norm_num, by norm_num⟩
private theorem exists_53 (hd : ¬ 32 ∣ 53) :
    ∃ x y z w : ℕ, 53 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 7, by norm_num, by norm_num⟩
private theorem exists_54 (hd : ¬ 32 ∣ 54) :
    ∃ x y z w : ℕ, 54 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 7, by norm_num, by norm_num⟩
private theorem exists_55 (hd : ¬ 32 ∣ 55) :
    ∃ x y z w : ℕ, 55 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 7, by norm_num, by norm_num⟩
private theorem exists_56 (hd : ¬ 32 ∣ 56) :
    ∃ x y z w : ℕ, 56 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 6, 2, 0, by norm_num, by norm_num⟩
private theorem exists_57 (hd : ¬ 32 ∣ 57) :
    ∃ x y z w : ℕ, 57 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 6, by norm_num, by norm_num⟩
private theorem exists_58 (hd : ¬ 32 ∣ 58) :
    ∃ x y z w : ℕ, 58 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 7, by norm_num, by norm_num⟩
private theorem exists_59 (hd : ¬ 32 ∣ 59) :
    ∃ x y z w : ℕ, 59 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 7, by norm_num, by norm_num⟩
private theorem exists_60 (hd : ¬ 32 ∣ 60) :
    ∃ x y z w : ℕ, 60 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 6, by norm_num, by norm_num⟩
private theorem exists_61 (hd : ¬ 32 ∣ 61) :
    ∃ x y z w : ℕ, 61 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 7, by norm_num, by norm_num⟩
private theorem exists_62 (hd : ¬ 32 ∣ 62) :
    ∃ x y z w : ℕ, 62 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 6, 5, by norm_num, by norm_num⟩
private theorem exists_63 (hd : ¬ 32 ∣ 63) :
    ∃ x y z w : ℕ, 63 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 7, by norm_num, by norm_num⟩
private theorem exists_64 (hd : ¬ 32 ∣ 64) :
    ∃ x y z w : ℕ, 64 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_65 (hd : ¬ 32 ∣ 65) :
    ∃ x y z w : ℕ, 65 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 8, by norm_num, by norm_num⟩
private theorem exists_66 (hd : ¬ 32 ∣ 66) :
    ∃ x y z w : ℕ, 66 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 8, by norm_num, by norm_num⟩
private theorem exists_67 (hd : ¬ 32 ∣ 67) :
    ∃ x y z w : ℕ, 67 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 7, by norm_num, by norm_num⟩
private theorem exists_68 (hd : ¬ 32 ∣ 68) :
    ∃ x y z w : ℕ, 68 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 8, by norm_num, by norm_num⟩
private theorem exists_69 (hd : ¬ 32 ∣ 69) :
    ∃ x y z w : ℕ, 69 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 8, by norm_num, by norm_num⟩
private theorem exists_70 (hd : ¬ 32 ∣ 70) :
    ∃ x y z w : ℕ, 70 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 8, by norm_num, by norm_num⟩
private theorem exists_71 (hd : ¬ 32 ∣ 71) :
    ∃ x y z w : ℕ, 71 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 1, 3, 5, by norm_num, by norm_num⟩
private theorem exists_72 (hd : ¬ 32 ∣ 72) :
    ∃ x y z w : ℕ, 72 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 2, 0, by norm_num, by norm_num⟩
private theorem exists_73 (hd : ¬ 32 ∣ 73) :
    ∃ x y z w : ℕ, 73 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 8, by norm_num, by norm_num⟩
private theorem exists_74 (hd : ¬ 32 ∣ 74) :
    ∃ x y z w : ℕ, 74 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 8, by norm_num, by norm_num⟩
private theorem exists_75 (hd : ¬ 32 ∣ 75) :
    ∃ x y z w : ℕ, 75 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 1, 3, 7, by norm_num, by norm_num⟩
private theorem exists_76 (hd : ¬ 32 ∣ 76) :
    ∃ x y z w : ℕ, 76 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 8, by norm_num, by norm_num⟩
private theorem exists_77 (hd : ¬ 32 ∣ 77) :
    ∃ x y z w : ℕ, 77 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 3, 6, 4, by norm_num, by norm_num⟩
private theorem exists_78 (hd : ¬ 32 ∣ 78) :
    ∃ x y z w : ℕ, 78 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 8, by norm_num, by norm_num⟩
private theorem exists_79 (hd : ¬ 32 ∣ 79) :
    ∃ x y z w : ℕ, 79 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 7, by norm_num, by norm_num⟩
private theorem exists_80 (hd : ¬ 32 ∣ 80) :
    ∃ x y z w : ℕ, 80 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 8, by norm_num, by norm_num⟩
private theorem exists_81 (hd : ¬ 32 ∣ 81) :
    ∃ x y z w : ℕ, 81 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 9, by norm_num, by norm_num⟩
private theorem exists_82 (hd : ¬ 32 ∣ 82) :
    ∃ x y z w : ℕ, 82 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 9, by norm_num, by norm_num⟩
private theorem exists_83 (hd : ¬ 32 ∣ 83) :
    ∃ x y z w : ℕ, 83 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 9, by norm_num, by norm_num⟩
private theorem exists_84 (hd : ¬ 32 ∣ 84) :
    ∃ x y z w : ℕ, 84 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 4, 4, 6, by norm_num, by norm_num⟩
private theorem exists_85 (hd : ¬ 32 ∣ 85) :
    ∃ x y z w : ℕ, 85 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 9, by norm_num, by norm_num⟩
private theorem exists_86 (hd : ¬ 32 ∣ 86) :
    ∃ x y z w : ℕ, 86 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 9, by norm_num, by norm_num⟩
private theorem exists_87 (hd : ¬ 32 ∣ 87) :
    ∃ x y z w : ℕ, 87 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 9, by norm_num, by norm_num⟩
private theorem exists_88 (hd : ¬ 32 ∣ 88) :
    ∃ x y z w : ℕ, 88 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 8, by norm_num, by norm_num⟩
private theorem exists_89 (hd : ¬ 32 ∣ 89) :
    ∃ x y z w : ℕ, 89 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 5, by norm_num, by norm_num⟩
private theorem exists_90 (hd : ¬ 32 ∣ 90) :
    ∃ x y z w : ℕ, 90 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 9, by norm_num, by norm_num⟩
private theorem exists_91 (hd : ¬ 32 ∣ 91) :
    ∃ x y z w : ℕ, 91 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 9, by norm_num, by norm_num⟩
private theorem exists_92 (hd : ¬ 32 ∣ 92) :
    ∃ x y z w : ℕ, 92 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 6, 2, 6, by norm_num, by norm_num⟩
private theorem exists_93 (hd : ¬ 32 ∣ 93) :
    ∃ x y z w : ℕ, 93 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 9, by norm_num, by norm_num⟩
private theorem exists_94 (hd : ¬ 32 ∣ 94) :
    ∃ x y z w : ℕ, 94 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 8, by norm_num, by norm_num⟩
private theorem exists_95 (hd : ¬ 32 ∣ 95) :
    ∃ x y z w : ℕ, 95 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 9, by norm_num, by norm_num⟩
private theorem exists_96 (hd : ¬ 32 ∣ 96) :
    ∃ x y z w : ℕ, 96 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_97 (hd : ¬ 32 ∣ 97) :
    ∃ x y z w : ℕ, 97 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 9, by norm_num, by norm_num⟩
private theorem exists_98 (hd : ¬ 32 ∣ 98) :
    ∃ x y z w : ℕ, 98 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 4, by norm_num, by norm_num⟩
private theorem exists_99 (hd : ¬ 32 ∣ 99) :
    ∃ x y z w : ℕ, 99 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 9, by norm_num, by norm_num⟩
private theorem exists_100 (hd : ¬ 32 ∣ 100) :
    ∃ x y z w : ℕ, 100 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 10, by norm_num, by norm_num⟩
private theorem exists_101 (hd : ¬ 32 ∣ 101) :
    ∃ x y z w : ℕ, 101 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 10, by norm_num, by norm_num⟩
private theorem exists_102 (hd : ¬ 32 ∣ 102) :
    ∃ x y z w : ℕ, 102 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 10, by norm_num, by norm_num⟩
private theorem exists_103 (hd : ¬ 32 ∣ 103) :
    ∃ x y z w : ℕ, 103 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 7, 5, by norm_num, by norm_num⟩
private theorem exists_104 (hd : ¬ 32 ∣ 104) :
    ∃ x y z w : ℕ, 104 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 10, by norm_num, by norm_num⟩
private theorem exists_105 (hd : ¬ 32 ∣ 105) :
    ∃ x y z w : ℕ, 105 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 10, by norm_num, by norm_num⟩
private theorem exists_106 (hd : ¬ 32 ∣ 106) :
    ∃ x y z w : ℕ, 106 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 10, by norm_num, by norm_num⟩
private theorem exists_107 (hd : ¬ 32 ∣ 107) :
    ∃ x y z w : ℕ, 107 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 5, by norm_num, by norm_num⟩
private theorem exists_108 (hd : ¬ 32 ∣ 108) :
    ∃ x y z w : ℕ, 108 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 0, by norm_num, by norm_num⟩
private theorem exists_109 (hd : ¬ 32 ∣ 109) :
    ∃ x y z w : ℕ, 109 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 10, by norm_num, by norm_num⟩
private theorem exists_110 (hd : ¬ 32 ∣ 110) :
    ∃ x y z w : ℕ, 110 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 10, by norm_num, by norm_num⟩
private theorem exists_111 (hd : ¬ 32 ∣ 111) :
    ∃ x y z w : ℕ, 111 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 9, by norm_num, by norm_num⟩
private theorem exists_112 (hd : ¬ 32 ∣ 112) :
    ∃ x y z w : ℕ, 112 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 10, by norm_num, by norm_num⟩
private theorem exists_113 (hd : ¬ 32 ∣ 113) :
    ∃ x y z w : ℕ, 113 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 7, by norm_num, by norm_num⟩
private theorem exists_114 (hd : ¬ 32 ∣ 114) :
    ∃ x y z w : ℕ, 114 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 7, by norm_num, by norm_num⟩
private theorem exists_115 (hd : ¬ 32 ∣ 115) :
    ∃ x y z w : ℕ, 115 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 5, 9, by norm_num, by norm_num⟩
private theorem exists_116 (hd : ¬ 32 ∣ 116) :
    ∃ x y z w : ℕ, 116 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 10, by norm_num, by norm_num⟩
private theorem exists_117 (hd : ¬ 32 ∣ 117) :
    ∃ x y z w : ℕ, 117 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 3, by norm_num, by norm_num⟩
private theorem exists_118 (hd : ¬ 32 ∣ 118) :
    ∃ x y z w : ℕ, 118 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 6, 9, by norm_num, by norm_num⟩
private theorem exists_119 (hd : ¬ 32 ∣ 119) :
    ∃ x y z w : ℕ, 119 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 3, 9, by norm_num, by norm_num⟩
private theorem exists_120 (hd : ¬ 32 ∣ 120) :
    ∃ x y z w : ℕ, 120 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 10, 0, by norm_num, by norm_num⟩
private theorem exists_121 (hd : ¬ 32 ∣ 121) :
    ∃ x y z w : ℕ, 121 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 11, by norm_num, by norm_num⟩
private theorem exists_122 (hd : ¬ 32 ∣ 122) :
    ∃ x y z w : ℕ, 122 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 11, by norm_num, by norm_num⟩
private theorem exists_123 (hd : ¬ 32 ∣ 123) :
    ∃ x y z w : ℕ, 123 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 11, by norm_num, by norm_num⟩
private theorem exists_124 (hd : ¬ 32 ∣ 124) :
    ∃ x y z w : ℕ, 124 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 10, by norm_num, by norm_num⟩
private theorem exists_125 (hd : ¬ 32 ∣ 125) :
    ∃ x y z w : ℕ, 125 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 11, by norm_num, by norm_num⟩
private theorem exists_126 (hd : ¬ 32 ∣ 126) :
    ∃ x y z w : ℕ, 126 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 11, by norm_num, by norm_num⟩
private theorem exists_127 (hd : ¬ 32 ∣ 127) :
    ∃ x y z w : ℕ, 127 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 11, by norm_num, by norm_num⟩
private theorem exists_128 (hd : ¬ 32 ∣ 128) :
    ∃ x y z w : ℕ, 128 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_129 (hd : ¬ 32 ∣ 129) :
    ∃ x y z w : ℕ, 129 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 8, by norm_num, by norm_num⟩
private theorem exists_130 (hd : ¬ 32 ∣ 130) :
    ∃ x y z w : ℕ, 130 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 11, by norm_num, by norm_num⟩
private theorem exists_131 (hd : ¬ 32 ∣ 131) :
    ∃ x y z w : ℕ, 131 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 11, by norm_num, by norm_num⟩
private theorem exists_132 (hd : ¬ 32 ∣ 132) :
    ∃ x y z w : ℕ, 132 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 8, 0, by norm_num, by norm_num⟩
private theorem exists_133 (hd : ¬ 32 ∣ 133) :
    ∃ x y z w : ℕ, 133 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 8, 8, by norm_num, by norm_num⟩
private theorem exists_134 (hd : ¬ 32 ∣ 134) :
    ∃ x y z w : ℕ, 134 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 5, 10, by norm_num, by norm_num⟩
private theorem exists_135 (hd : ¬ 32 ∣ 135) :
    ∃ x y z w : ℕ, 135 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 11, by norm_num, by norm_num⟩
private theorem exists_136 (hd : ¬ 32 ∣ 136) :
    ∃ x y z w : ℕ, 136 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 6, by norm_num, by norm_num⟩
private theorem exists_137 (hd : ¬ 32 ∣ 137) :
    ∃ x y z w : ℕ, 137 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 11, by norm_num, by norm_num⟩
private theorem exists_138 (hd : ¬ 32 ∣ 138) :
    ∃ x y z w : ℕ, 138 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 2, 11, by norm_num, by norm_num⟩
private theorem exists_139 (hd : ¬ 32 ∣ 139) :
    ∃ x y z w : ℕ, 139 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 11, by norm_num, by norm_num⟩
private theorem exists_140 (hd : ¬ 32 ∣ 140) :
    ∃ x y z w : ℕ, 140 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 10, 6, 0, by norm_num, by norm_num⟩
private theorem exists_141 (hd : ¬ 32 ∣ 141) :
    ∃ x y z w : ℕ, 141 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 10, 6, by norm_num, by norm_num⟩
private theorem exists_142 (hd : ¬ 32 ∣ 142) :
    ∃ x y z w : ℕ, 142 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 11, by norm_num, by norm_num⟩
private theorem exists_143 (hd : ¬ 32 ∣ 143) :
    ∃ x y z w : ℕ, 143 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 9, 3, 7, by norm_num, by norm_num⟩
private theorem exists_144 (hd : ¬ 32 ∣ 144) :
    ∃ x y z w : ℕ, 144 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 12, by norm_num, by norm_num⟩
private theorem exists_145 (hd : ¬ 32 ∣ 145) :
    ∃ x y z w : ℕ, 145 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 12, by norm_num, by norm_num⟩
private theorem exists_146 (hd : ¬ 32 ∣ 146) :
    ∃ x y z w : ℕ, 146 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 12, by norm_num, by norm_num⟩
private theorem exists_147 (hd : ¬ 32 ∣ 147) :
    ∃ x y z w : ℕ, 147 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 1, 3, 11, by norm_num, by norm_num⟩
private theorem exists_148 (hd : ¬ 32 ∣ 148) :
    ∃ x y z w : ℕ, 148 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 12, by norm_num, by norm_num⟩
private theorem exists_149 (hd : ¬ 32 ∣ 149) :
    ∃ x y z w : ℕ, 149 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 7, by norm_num, by norm_num⟩
private theorem exists_150 (hd : ¬ 32 ∣ 150) :
    ∃ x y z w : ℕ, 150 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 12, by norm_num, by norm_num⟩
private theorem exists_151 (hd : ¬ 32 ∣ 151) :
    ∃ x y z w : ℕ, 151 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 11, by norm_num, by norm_num⟩
private theorem exists_152 (hd : ¬ 32 ∣ 152) :
    ∃ x y z w : ℕ, 152 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 4, 6, 8, by norm_num, by norm_num⟩
private theorem exists_153 (hd : ¬ 32 ∣ 153) :
    ∃ x y z w : ℕ, 153 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 12, by norm_num, by norm_num⟩
private theorem exists_154 (hd : ¬ 32 ∣ 154) :
    ∃ x y z w : ℕ, 154 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 12, by norm_num, by norm_num⟩
private theorem exists_155 (hd : ¬ 32 ∣ 155) :
    ∃ x y z w : ℕ, 155 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 5, 11, by norm_num, by norm_num⟩
private theorem exists_156 (hd : ¬ 32 ∣ 156) :
    ∃ x y z w : ℕ, 156 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 12, by norm_num, by norm_num⟩
private theorem exists_157 (hd : ¬ 32 ∣ 157) :
    ∃ x y z w : ℕ, 157 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 7, by norm_num, by norm_num⟩
private theorem exists_158 (hd : ¬ 32 ∣ 158) :
    ∃ x y z w : ℕ, 158 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 6, 11, by norm_num, by norm_num⟩
private theorem exists_159 (hd : ¬ 32 ∣ 159) :
    ∃ x y z w : ℕ, 159 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 3, 11, by norm_num, by norm_num⟩
private theorem exists_160 (hd : ¬ 32 ∣ 160) :
    ∃ x y z w : ℕ, 160 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_1 hd
  · exact exists_2 hd
  · exact exists_3 hd
  · exact exists_4 hd
  · exact exists_5 hd
  · exact exists_6 hd
  · exact exists_7 hd
  · exact exists_8 hd
  · exact exists_9 hd
  · exact exists_10 hd
  · exact exists_11 hd
  · exact exists_12 hd
  · exact exists_13 hd
  · exact exists_14 hd
  · exact exists_15 hd
  · exact exists_16 hd
  · exact exists_17 hd
  · exact exists_18 hd
  · exact exists_19 hd
  · exact exists_20 hd
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_21 hd
  · exact exists_22 hd
  · exact exists_23 hd
  · exact exists_24 hd
  · exact exists_25 hd
  · exact exists_26 hd
  · exact exists_27 hd
  · exact exists_28 hd
  · exact exists_29 hd
  · exact exists_30 hd
  · exact exists_31 hd
  · exact exists_32 hd
  · exact exists_33 hd
  · exact exists_34 hd
  · exact exists_35 hd
  · exact exists_36 hd
  · exact exists_37 hd
  · exact exists_38 hd
  · exact exists_39 hd
  · exact exists_40 hd
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_41 hd
  · exact exists_42 hd
  · exact exists_43 hd
  · exact exists_44 hd
  · exact exists_45 hd
  · exact exists_46 hd
  · exact exists_47 hd
  · exact exists_48 hd
  · exact exists_49 hd
  · exact exists_50 hd
  · exact exists_51 hd
  · exact exists_52 hd
  · exact exists_53 hd
  · exact exists_54 hd
  · exact exists_55 hd
  · exact exists_56 hd
  · exact exists_57 hd
  · exact exists_58 hd
  · exact exists_59 hd
  · exact exists_60 hd
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_61 hd
  · exact exists_62 hd
  · exact exists_63 hd
  · exact exists_64 hd
  · exact exists_65 hd
  · exact exists_66 hd
  · exact exists_67 hd
  · exact exists_68 hd
  · exact exists_69 hd
  · exact exists_70 hd
  · exact exists_71 hd
  · exact exists_72 hd
  · exact exists_73 hd
  · exact exists_74 hd
  · exact exists_75 hd
  · exact exists_76 hd
  · exact exists_77 hd
  · exact exists_78 hd
  · exact exists_79 hd
  · exact exists_80 hd
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_81 hd
  · exact exists_82 hd
  · exact exists_83 hd
  · exact exists_84 hd
  · exact exists_85 hd
  · exact exists_86 hd
  · exact exists_87 hd
  · exact exists_88 hd
  · exact exists_89 hd
  · exact exists_90 hd
  · exact exists_91 hd
  · exact exists_92 hd
  · exact exists_93 hd
  · exact exists_94 hd
  · exact exists_95 hd
  · exact exists_96 hd
  · exact exists_97 hd
  · exact exists_98 hd
  · exact exists_99 hd
  · exact exists_100 hd
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_101 hd
  · exact exists_102 hd
  · exact exists_103 hd
  · exact exists_104 hd
  · exact exists_105 hd
  · exact exists_106 hd
  · exact exists_107 hd
  · exact exists_108 hd
  · exact exists_109 hd
  · exact exists_110 hd
  · exact exists_111 hd
  · exact exists_112 hd
  · exact exists_113 hd
  · exact exists_114 hd
  · exact exists_115 hd
  · exact exists_116 hd
  · exact exists_117 hd
  · exact exists_118 hd
  · exact exists_119 hd
  · exact exists_120 hd
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_121 hd
  · exact exists_122 hd
  · exact exists_123 hd
  · exact exists_124 hd
  · exact exists_125 hd
  · exact exists_126 hd
  · exact exists_127 hd
  · exact exists_128 hd
  · exact exists_129 hd
  · exact exists_130 hd
  · exact exists_131 hd
  · exact exists_132 hd
  · exact exists_133 hd
  · exact exists_134 hd
  · exact exists_135 hd
  · exact exists_136 hd
  · exact exists_137 hd
  · exact exists_138 hd
  · exact exists_139 hd
  · exact exists_140 hd
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_141 hd
  · exact exists_142 hd
  · exact exists_143 hd
  · exact exists_144 hd
  · exact exists_145 hd
  · exact exists_146 hd
  · exact exists_147 hd
  · exact exists_148 hd
  · exact exists_149 hd
  · exact exists_150 hd
  · exact exists_151 hd
  · exact exists_152 hd
  · exact exists_153 hd
  · exact exists_154 hd
  · exact exists_155 hd
  · exact exists_156 hd
  · exact exists_157 hd
  · exact exists_158 hd
  · exact exists_159 hd
  · exact exists_160 hd

private theorem exists_of_range (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 160) (hd : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hn (Nat.lt_succ_iff.mp h21) hd
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) hd
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) hd
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) hd
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) hd
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) hd
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) hd
  exact exists_block_141_160 n h141 hN hd

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 160 → 0 < n → ¬ 32 ∣ n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

def H2 : Prop :=
  ∀ n : ℕ, 160 < n → 0 < n → ¬ 32 ∣ n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

theorem H1_holds : H1 := by
  intro n hn hN hl hd
  exact exists_of_range n hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2.H4 := by
  intro h1 h2 n hl hd
  rcases Nat.lt_or_ge 160 n with h | h
  · exact h2 n h hl hd
  · exact h1 n (by omega) h hl hd

end OMA.R_oeis_a291191_R2_H4_R1
