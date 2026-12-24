import OMAReductions.R_oeis_a254661_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150, for c = 2 and c = 3, of H3 of oeis-a254661.R1.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a254661_R1_H3_R1

open OMA.S_oeis_a254661

private theorem ex_2_0 : ∃ x y z : ℕ, 0 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 0, by decide⟩
private theorem ex_2_1 : ∃ x y z : ℕ, 1 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 0, by decide⟩
private theorem ex_2_2 : ∃ x y z : ℕ, 2 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 1, by decide⟩
private theorem ex_2_3 : ∃ x y z : ℕ, 3 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 1, by decide⟩
private theorem ex_2_4 : ∃ x y z : ℕ, 4 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 1, by decide⟩
private theorem ex_2_5 : ∃ x y z : ℕ, 5 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 1, by decide⟩
private theorem ex_2_6 : ∃ x y z : ℕ, 6 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 0, 0, by decide⟩
private theorem ex_2_7 : ∃ x y z : ℕ, 7 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 2, by decide⟩
private theorem ex_2_8 : ∃ x y z : ℕ, 8 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 0, by decide⟩
private theorem ex_2_9 : ∃ x y z : ℕ, 9 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 2, by decide⟩
private theorem ex_2_10 : ∃ x y z : ℕ, 10 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 1, by decide⟩
private theorem ex_2_11 : ∃ x y z : ℕ, 11 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 1, by decide⟩
private theorem ex_2_12 : ∃ x y z : ℕ, 12 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 2, by decide⟩
private theorem ex_2_13 : ∃ x y z : ℕ, 13 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 1, by decide⟩
private theorem ex_2_14 : ∃ x y z : ℕ, 14 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 0, by decide⟩
private theorem ex_2_15 : ∃ x y z : ℕ, 15 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 3, by decide⟩
private theorem ex_2_16 : ∃ x y z : ℕ, 16 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 3, by decide⟩
private theorem ex_2_17 : ∃ x y z : ℕ, 17 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 3, by decide⟩
private theorem ex_2_18 : ∃ x y z : ℕ, 18 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 0, by decide⟩
private theorem ex_2_19 : ∃ x y z : ℕ, 19 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 0, by decide⟩
private theorem ex_2_20 : ∃ x y z : ℕ, 20 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 1, by decide⟩
private theorem ex_2_21 : ∃ x y z : ℕ, 21 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 1, by decide⟩
private theorem ex_2_22 : ∃ x y z : ℕ, 22 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨5, 0, 2, by decide⟩
private theorem ex_2_23 : ∃ x y z : ℕ, 23 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 3, by decide⟩
private theorem ex_2_24 : ∃ x y z : ℕ, 24 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 3, by decide⟩
private theorem ex_2_25 : ∃ x y z : ℕ, 25 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 2, by decide⟩
private theorem ex_2_26 : ∃ x y z : ℕ, 26 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 4, by decide⟩
private theorem ex_2_27 : ∃ x y z : ℕ, 27 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 4, by decide⟩
private theorem ex_2_28 : ∃ x y z : ℕ, 28 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 4, by decide⟩
private theorem ex_2_29 : ∃ x y z : ℕ, 29 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 4, by decide⟩
private theorem ex_2_30 : ∃ x y z : ℕ, 30 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 3, 1, by decide⟩
private theorem ex_2_31 : ∃ x y z : ℕ, 31 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 4, by decide⟩
private theorem ex_2_32 : ∃ x y z : ℕ, 32 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 0, by decide⟩
private theorem ex_2_33 : ∃ x y z : ℕ, 33 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 3, by decide⟩
private theorem ex_2_34 : ∃ x y z : ℕ, 34 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 4, by decide⟩
private theorem ex_2_35 : ∃ x y z : ℕ, 35 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 4, by decide⟩
private theorem ex_2_36 : ∃ x y z : ℕ, 36 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 3, by decide⟩
private theorem ex_2_37 : ∃ x y z : ℕ, 37 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 4, by decide⟩
private theorem ex_2_38 : ∃ x y z : ℕ, 38 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 4, 0, by decide⟩
private theorem ex_2_39 : ∃ x y z : ℕ, 39 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 2, by decide⟩
private theorem ex_2_40 : ∃ x y z : ℕ, 40 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 5, by decide⟩
private theorem ex_2_41 : ∃ x y z : ℕ, 41 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 5, by decide⟩
private theorem ex_2_42 : ∃ x y z : ℕ, 42 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 5, by decide⟩
private theorem ex_2_43 : ∃ x y z : ℕ, 43 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 5, by decide⟩
private theorem ex_2_44 : ∃ x y z : ℕ, 44 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 4, by decide⟩
private theorem ex_2_45 : ∃ x y z : ℕ, 45 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 4, by decide⟩
private theorem ex_2_46 : ∃ x y z : ℕ, 46 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 0, 5, by decide⟩
private theorem ex_2_47 : ∃ x y z : ℕ, 47 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 3, by decide⟩
private theorem ex_2_48 : ∃ x y z : ℕ, 48 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 5, by decide⟩
private theorem ex_2_49 : ∃ x y z : ℕ, 49 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 5, by decide⟩
private theorem ex_2_50 : ∃ x y z : ℕ, 50 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 0, by decide⟩
private theorem ex_2_51 : ∃ x y z : ℕ, 51 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 0, by decide⟩
private theorem ex_2_52 : ∃ x y z : ℕ, 52 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 1, by decide⟩
private theorem ex_2_53 : ∃ x y z : ℕ, 53 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 1, by decide⟩
private theorem ex_2_54 : ∃ x y z : ℕ, 54 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 5, by decide⟩
private theorem ex_2_55 : ∃ x y z : ℕ, 55 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 5, 1, by decide⟩
private theorem ex_2_56 : ∃ x y z : ℕ, 56 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 5, 0, by decide⟩
private theorem ex_2_57 : ∃ x y z : ℕ, 57 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 6, by decide⟩
private theorem ex_2_58 : ∃ x y z : ℕ, 58 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 5, by decide⟩
private theorem ex_2_59 : ∃ x y z : ℕ, 59 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 6, by decide⟩
private theorem ex_2_60 : ∃ x y z : ℕ, 60 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 6, by decide⟩
private theorem ex_2_61 : ∃ x y z : ℕ, 61 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 5, by decide⟩
private theorem ex_2_62 : ∃ x y z : ℕ, 62 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 6, by decide⟩
private theorem ex_2_63 : ∃ x y z : ℕ, 63 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 0, 6, by decide⟩
private theorem ex_2_64 : ∃ x y z : ℕ, 64 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 3, 5, by decide⟩
private theorem ex_2_65 : ∃ x y z : ℕ, 65 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 6, by decide⟩
private theorem ex_2_66 : ∃ x y z : ℕ, 66 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 6, by decide⟩
private theorem ex_2_67 : ∃ x y z : ℕ, 67 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 0, 6, by decide⟩
private theorem ex_2_68 : ∃ x y z : ℕ, 68 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 6, by decide⟩
private theorem ex_2_69 : ∃ x y z : ℕ, 69 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 1, 6, by decide⟩
private theorem ex_2_70 : ∃ x y z : ℕ, 70 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨7, 1, 5, by decide⟩
private theorem ex_2_71 : ∃ x y z : ℕ, 71 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 6, by decide⟩
private theorem ex_2_72 : ∃ x y z : ℕ, 72 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 5, by decide⟩
private theorem ex_2_73 : ∃ x y z : ℕ, 73 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 5, by decide⟩
private theorem ex_2_74 : ∃ x y z : ℕ, 74 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 1, by decide⟩
private theorem ex_2_75 : ∃ x y z : ℕ, 75 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 6, by decide⟩
private theorem ex_2_76 : ∃ x y z : ℕ, 76 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 4, by decide⟩
private theorem ex_2_77 : ∃ x y z : ℕ, 77 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 7, by decide⟩
private theorem ex_2_78 : ∃ x y z : ℕ, 78 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 7, by decide⟩
private theorem ex_2_79 : ∃ x y z : ℕ, 79 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 7, by decide⟩
private theorem ex_2_80 : ∃ x y z : ℕ, 80 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 7, by decide⟩
private theorem ex_2_81 : ∃ x y z : ℕ, 81 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 3, 6, by decide⟩
private theorem ex_2_82 : ∃ x y z : ℕ, 82 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 7, by decide⟩
private theorem ex_2_83 : ∃ x y z : ℕ, 83 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 0, 7, by decide⟩
private theorem ex_2_84 : ∃ x y z : ℕ, 84 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 6, 1, by decide⟩
private theorem ex_2_85 : ∃ x y z : ℕ, 85 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 7, by decide⟩
private theorem ex_2_86 : ∃ x y z : ℕ, 86 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 7, by decide⟩
private theorem ex_2_87 : ∃ x y z : ℕ, 87 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 3, by decide⟩
private theorem ex_2_88 : ∃ x y z : ℕ, 88 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 6, 3, by decide⟩
private theorem ex_2_89 : ∃ x y z : ℕ, 89 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 6, by decide⟩
private theorem ex_2_90 : ∃ x y z : ℕ, 90 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 5, by decide⟩
private theorem ex_2_91 : ∃ x y z : ℕ, 91 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 5, by decide⟩
private theorem ex_2_92 : ∃ x y z : ℕ, 92 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 4, 6, by decide⟩
private theorem ex_2_93 : ∃ x y z : ℕ, 93 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 5, 5, by decide⟩
private theorem ex_2_94 : ∃ x y z : ℕ, 94 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨5, 1, 7, by decide⟩
private theorem ex_2_95 : ∃ x y z : ℕ, 95 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 7, by decide⟩
private theorem ex_2_96 : ∃ x y z : ℕ, 96 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 7, by decide⟩
private theorem ex_2_97 : ∃ x y z : ℕ, 97 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 6, 3, by decide⟩
private theorem ex_2_98 : ∃ x y z : ℕ, 98 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 4, by decide⟩
private theorem ex_2_99 : ∃ x y z : ℕ, 99 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 6, 4, by decide⟩
private theorem ex_2_100 : ∃ x y z : ℕ, 100 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 8, by decide⟩
private theorem ex_2_101 : ∃ x y z : ℕ, 101 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 8, by decide⟩
private theorem ex_2_102 : ∃ x y z : ℕ, 102 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 8, by decide⟩
private theorem ex_2_103 : ∃ x y z : ℕ, 103 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 8, by decide⟩
private theorem ex_2_104 : ∃ x y z : ℕ, 104 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 6, 4, by decide⟩
private theorem ex_2_105 : ∃ x y z : ℕ, 105 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 7, 2, by decide⟩
private theorem ex_2_106 : ∃ x y z : ℕ, 106 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 7, 2, by decide⟩
private theorem ex_2_107 : ∃ x y z : ℕ, 107 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 6, by decide⟩
private theorem ex_2_108 : ∃ x y z : ℕ, 108 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 8, by decide⟩
private theorem ex_2_109 : ∃ x y z : ℕ, 109 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 7, by decide⟩
private theorem ex_2_110 : ∃ x y z : ℕ, 110 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 7, by decide⟩
private theorem ex_2_111 : ∃ x y z : ℕ, 111 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 8, by decide⟩
private theorem ex_2_112 : ∃ x y z : ℕ, 112 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 5, by decide⟩
private theorem ex_2_113 : ∃ x y z : ℕ, 113 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 7, 3, by decide⟩
private theorem ex_2_114 : ∃ x y z : ℕ, 114 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 7, 3, by decide⟩
private theorem ex_2_115 : ∃ x y z : ℕ, 115 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 6, 5, by decide⟩
private theorem ex_2_116 : ∃ x y z : ℕ, 116 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 7, 3, by decide⟩
private theorem ex_2_117 : ∃ x y z : ℕ, 117 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 5, 6, by decide⟩
private theorem ex_2_118 : ∃ x y z : ℕ, 118 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 8, by decide⟩
private theorem ex_2_119 : ∃ x y z : ℕ, 119 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 8, by decide⟩
private theorem ex_2_120 : ∃ x y z : ℕ, 120 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨5, 7, 2, by decide⟩
private theorem ex_2_121 : ∃ x y z : ℕ, 121 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 8, by decide⟩
private theorem ex_2_122 : ∃ x y z : ℕ, 122 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 6, 5, by decide⟩
private theorem ex_2_123 : ∃ x y z : ℕ, 123 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 7, 3, by decide⟩
private theorem ex_2_124 : ∃ x y z : ℕ, 124 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 7, 4, by decide⟩
private theorem ex_2_125 : ∃ x y z : ℕ, 125 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 7, 4, by decide⟩
private theorem ex_2_126 : ∃ x y z : ℕ, 126 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 9, by decide⟩
private theorem ex_2_127 : ∃ x y z : ℕ, 127 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 7, by decide⟩
private theorem ex_2_128 : ∃ x y z : ℕ, 128 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 9, by decide⟩
private theorem ex_2_129 : ∃ x y z : ℕ, 129 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 6, by decide⟩
private theorem ex_2_130 : ∃ x y z : ℕ, 130 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 8, 1, by decide⟩
private theorem ex_2_131 : ∃ x y z : ℕ, 131 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 8, 1, by decide⟩
private theorem ex_2_132 : ∃ x y z : ℕ, 132 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 8, by decide⟩
private theorem ex_2_133 : ∃ x y z : ℕ, 133 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 8, by decide⟩
private theorem ex_2_134 : ∃ x y z : ℕ, 134 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 9, by decide⟩
private theorem ex_2_135 : ∃ x y z : ℕ, 135 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 8, 2, by decide⟩
private theorem ex_2_136 : ∃ x y z : ℕ, 136 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 8, 2, by decide⟩
private theorem ex_2_137 : ∃ x y z : ℕ, 137 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 9, by decide⟩
private theorem ex_2_138 : ∃ x y z : ℕ, 138 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 7, 5, by decide⟩
private theorem ex_2_139 : ∃ x y z : ℕ, 139 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 7, 5, by decide⟩
private theorem ex_2_140 : ∃ x y z : ℕ, 140 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 9, by decide⟩
private theorem ex_2_141 : ∃ x y z : ℕ, 141 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 7, 5, by decide⟩
private theorem ex_2_142 : ∃ x y z : ℕ, 142 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 4, 8, by decide⟩
private theorem ex_2_143 : ∃ x y z : ℕ, 143 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 8, 3, by decide⟩
private theorem ex_2_144 : ∃ x y z : ℕ, 144 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 9, by decide⟩
private theorem ex_2_145 : ∃ x y z : ℕ, 145 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 9, by decide⟩
private theorem ex_2_146 : ∃ x y z : ℕ, 146 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 8, 3, by decide⟩
private theorem ex_2_147 : ∃ x y z : ℕ, 147 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 9, by decide⟩
private theorem ex_2_148 : ∃ x y z : ℕ, 148 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 7, 5, by decide⟩
private theorem ex_2_149 : ∃ x y z : ℕ, 149 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 7, by decide⟩
private theorem ex_2_150 : ∃ x y z : ℕ, 150 = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 8, by decide⟩
private theorem blk_2_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_0
  · exact ex_2_1
  · exact ex_2_2
  · exact ex_2_3
  · exact ex_2_4
  · exact ex_2_5
  · exact ex_2_6
  · exact ex_2_7
  · exact ex_2_8
  · exact ex_2_9
  · exact ex_2_10
  · exact ex_2_11
  · exact ex_2_12
  · exact ex_2_13
  · exact ex_2_14
  · exact ex_2_15
  · exact ex_2_16
  · exact ex_2_17
  · exact ex_2_18
  · exact ex_2_19
private theorem blk_2_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_20
  · exact ex_2_21
  · exact ex_2_22
  · exact ex_2_23
  · exact ex_2_24
  · exact ex_2_25
  · exact ex_2_26
  · exact ex_2_27
  · exact ex_2_28
  · exact ex_2_29
  · exact ex_2_30
  · exact ex_2_31
  · exact ex_2_32
  · exact ex_2_33
  · exact ex_2_34
  · exact ex_2_35
  · exact ex_2_36
  · exact ex_2_37
  · exact ex_2_38
  · exact ex_2_39
private theorem blk_2_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_40
  · exact ex_2_41
  · exact ex_2_42
  · exact ex_2_43
  · exact ex_2_44
  · exact ex_2_45
  · exact ex_2_46
  · exact ex_2_47
  · exact ex_2_48
  · exact ex_2_49
  · exact ex_2_50
  · exact ex_2_51
  · exact ex_2_52
  · exact ex_2_53
  · exact ex_2_54
  · exact ex_2_55
  · exact ex_2_56
  · exact ex_2_57
  · exact ex_2_58
  · exact ex_2_59
private theorem blk_2_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_60
  · exact ex_2_61
  · exact ex_2_62
  · exact ex_2_63
  · exact ex_2_64
  · exact ex_2_65
  · exact ex_2_66
  · exact ex_2_67
  · exact ex_2_68
  · exact ex_2_69
  · exact ex_2_70
  · exact ex_2_71
  · exact ex_2_72
  · exact ex_2_73
  · exact ex_2_74
  · exact ex_2_75
  · exact ex_2_76
  · exact ex_2_77
  · exact ex_2_78
  · exact ex_2_79
private theorem blk_2_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_80
  · exact ex_2_81
  · exact ex_2_82
  · exact ex_2_83
  · exact ex_2_84
  · exact ex_2_85
  · exact ex_2_86
  · exact ex_2_87
  · exact ex_2_88
  · exact ex_2_89
  · exact ex_2_90
  · exact ex_2_91
  · exact ex_2_92
  · exact ex_2_93
  · exact ex_2_94
  · exact ex_2_95
  · exact ex_2_96
  · exact ex_2_97
  · exact ex_2_98
  · exact ex_2_99
private theorem blk_2_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_100
  · exact ex_2_101
  · exact ex_2_102
  · exact ex_2_103
  · exact ex_2_104
  · exact ex_2_105
  · exact ex_2_106
  · exact ex_2_107
  · exact ex_2_108
  · exact ex_2_109
  · exact ex_2_110
  · exact ex_2_111
  · exact ex_2_112
  · exact ex_2_113
  · exact ex_2_114
  · exact ex_2_115
  · exact ex_2_116
  · exact ex_2_117
  · exact ex_2_118
  · exact ex_2_119
private theorem blk_2_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_120
  · exact ex_2_121
  · exact ex_2_122
  · exact ex_2_123
  · exact ex_2_124
  · exact ex_2_125
  · exact ex_2_126
  · exact ex_2_127
  · exact ex_2_128
  · exact ex_2_129
  · exact ex_2_130
  · exact ex_2_131
  · exact ex_2_132
  · exact ex_2_133
  · exact ex_2_134
  · exact ex_2_135
  · exact ex_2_136
  · exact ex_2_137
  · exact ex_2_138
  · exact ex_2_139
private theorem blk_2_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_2_140
  · exact ex_2_141
  · exact ex_2_142
  · exact ex_2_143
  · exact ex_2_144
  · exact ex_2_145
  · exact ex_2_146
  · exact ex_2_147
  · exact ex_2_148
  · exact ex_2_149
  · exact ex_2_150
private theorem rng_2 (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 2 * y ^ 2 + z * (3 * z + 1) / 2 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact blk_2_0_19 n hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact blk_2_20_39 n h20 (Nat.lt_succ_iff.mp h40)
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact blk_2_40_59 n h40 (Nat.lt_succ_iff.mp h60)
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact blk_2_60_79 n h60 (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact blk_2_80_99 n h80 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact blk_2_100_119 n h100 (Nat.lt_succ_iff.mp h120)
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact blk_2_120_139 n h120 (Nat.lt_succ_iff.mp h140)
  exact blk_2_140_150 n h140 hN

private theorem ex_3_0 : ∃ x y z : ℕ, 0 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 0, by decide⟩
private theorem ex_3_1 : ∃ x y z : ℕ, 1 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 0, by decide⟩
private theorem ex_3_2 : ∃ x y z : ℕ, 2 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 1, by decide⟩
private theorem ex_3_3 : ∃ x y z : ℕ, 3 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 0, by decide⟩
private theorem ex_3_4 : ∃ x y z : ℕ, 4 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 0, by decide⟩
private theorem ex_3_5 : ∃ x y z : ℕ, 5 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 1, by decide⟩
private theorem ex_3_6 : ∃ x y z : ℕ, 6 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 1, by decide⟩
private theorem ex_3_7 : ∃ x y z : ℕ, 7 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 2, by decide⟩
private theorem ex_3_8 : ∃ x y z : ℕ, 8 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 2, by decide⟩
private theorem ex_3_9 : ∃ x y z : ℕ, 9 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 1, 0, by decide⟩
private theorem ex_3_10 : ∃ x y z : ℕ, 10 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 2, by decide⟩
private theorem ex_3_11 : ∃ x y z : ℕ, 11 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 2, by decide⟩
private theorem ex_3_12 : ∃ x y z : ℕ, 12 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 0, by decide⟩
private theorem ex_3_13 : ∃ x y z : ℕ, 13 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 0, by decide⟩
private theorem ex_3_14 : ∃ x y z : ℕ, 14 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 1, by decide⟩
private theorem ex_3_15 : ∃ x y z : ℕ, 15 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 3, by decide⟩
private theorem ex_3_16 : ∃ x y z : ℕ, 16 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 3, by decide⟩
private theorem ex_3_17 : ∃ x y z : ℕ, 17 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 1, by decide⟩
private theorem ex_3_18 : ∃ x y z : ℕ, 18 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 3, by decide⟩
private theorem ex_3_19 : ∃ x y z : ℕ, 19 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 2, by decide⟩
private theorem ex_3_20 : ∃ x y z : ℕ, 20 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 2, by decide⟩
private theorem ex_3_21 : ∃ x y z : ℕ, 21 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 3, by decide⟩
private theorem ex_3_22 : ∃ x y z : ℕ, 22 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 2, by decide⟩
private theorem ex_3_23 : ∃ x y z : ℕ, 23 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨6, 0, 1, by decide⟩
private theorem ex_3_24 : ∃ x y z : ℕ, 24 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 1, 3, by decide⟩
private theorem ex_3_25 : ∃ x y z : ℕ, 25 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 2, by decide⟩
private theorem ex_3_26 : ∃ x y z : ℕ, 26 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 4, by decide⟩
private theorem ex_3_27 : ∃ x y z : ℕ, 27 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 3, by decide⟩
private theorem ex_3_28 : ∃ x y z : ℕ, 28 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 3, by decide⟩
private theorem ex_3_29 : ∃ x y z : ℕ, 29 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 4, by decide⟩
private theorem ex_3_30 : ∃ x y z : ℕ, 30 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 4, by decide⟩
private theorem ex_3_31 : ∃ x y z : ℕ, 31 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨6, 1, 2, by decide⟩
private theorem ex_3_32 : ∃ x y z : ℕ, 32 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 4, by decide⟩
private theorem ex_3_33 : ∃ x y z : ℕ, 33 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 3, by decide⟩
private theorem ex_3_34 : ∃ x y z : ℕ, 34 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 2, by decide⟩
private theorem ex_3_35 : ∃ x y z : ℕ, 35 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 2, by decide⟩
private theorem ex_3_36 : ∃ x y z : ℕ, 36 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 0, 4, by decide⟩
private theorem ex_3_37 : ∃ x y z : ℕ, 37 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 2, by decide⟩
private theorem ex_3_38 : ∃ x y z : ℕ, 38 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 4, by decide⟩
private theorem ex_3_39 : ∃ x y z : ℕ, 39 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 4, by decide⟩
private theorem ex_3_40 : ∃ x y z : ℕ, 40 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 5, by decide⟩
private theorem ex_3_41 : ∃ x y z : ℕ, 41 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 5, by decide⟩
private theorem ex_3_42 : ∃ x y z : ℕ, 42 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 3, by decide⟩
private theorem ex_3_43 : ∃ x y z : ℕ, 43 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 5, by decide⟩
private theorem ex_3_44 : ∃ x y z : ℕ, 44 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 5, by decide⟩
private theorem ex_3_45 : ∃ x y z : ℕ, 45 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 3, by decide⟩
private theorem ex_3_46 : ∃ x y z : ℕ, 46 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 1, 5, by decide⟩
private theorem ex_3_47 : ∃ x y z : ℕ, 47 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨6, 0, 4, by decide⟩
private theorem ex_3_48 : ∃ x y z : ℕ, 48 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 0, by decide⟩
private theorem ex_3_49 : ∃ x y z : ℕ, 49 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 0, by decide⟩
private theorem ex_3_50 : ∃ x y z : ℕ, 50 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 1, by decide⟩
private theorem ex_3_51 : ∃ x y z : ℕ, 51 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 1, by decide⟩
private theorem ex_3_52 : ∃ x y z : ℕ, 52 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 5, by decide⟩
private theorem ex_3_53 : ∃ x y z : ℕ, 53 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 4, by decide⟩
private theorem ex_3_54 : ∃ x y z : ℕ, 54 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 4, by decide⟩
private theorem ex_3_55 : ∃ x y z : ℕ, 55 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 2, by decide⟩
private theorem ex_3_56 : ∃ x y z : ℕ, 56 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 2, by decide⟩
private theorem ex_3_57 : ∃ x y z : ℕ, 57 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 6, by decide⟩
private theorem ex_3_58 : ∃ x y z : ℕ, 58 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 6, by decide⟩
private theorem ex_3_59 : ∃ x y z : ℕ, 59 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 3, 4, by decide⟩
private theorem ex_3_60 : ∃ x y z : ℕ, 60 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 6, by decide⟩
private theorem ex_3_61 : ∃ x y z : ℕ, 61 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 6, by decide⟩
private theorem ex_3_62 : ∃ x y z : ℕ, 62 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 2, 5, by decide⟩
private theorem ex_3_63 : ∃ x y z : ℕ, 63 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 3, by decide⟩
private theorem ex_3_64 : ∃ x y z : ℕ, 64 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 3, by decide⟩
private theorem ex_3_65 : ∃ x y z : ℕ, 65 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 4, 2, by decide⟩
private theorem ex_3_66 : ∃ x y z : ℕ, 66 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 4, 3, by decide⟩
private theorem ex_3_67 : ∃ x y z : ℕ, 67 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 5, by decide⟩
private theorem ex_3_68 : ∃ x y z : ℕ, 68 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 5, by decide⟩
private theorem ex_3_69 : ∃ x y z : ℕ, 69 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 6, by decide⟩
private theorem ex_3_70 : ∃ x y z : ℕ, 70 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 6, by decide⟩
private theorem ex_3_71 : ∃ x y z : ℕ, 71 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨6, 4, 1, by decide⟩
private theorem ex_3_72 : ∃ x y z : ℕ, 72 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 6, by decide⟩
private theorem ex_3_73 : ∃ x y z : ℕ, 73 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 3, 5, by decide⟩
private theorem ex_3_74 : ∃ x y z : ℕ, 74 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 4, by decide⟩
private theorem ex_3_75 : ∃ x y z : ℕ, 75 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 0, by decide⟩
private theorem ex_3_76 : ∃ x y z : ℕ, 76 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 0, by decide⟩
private theorem ex_3_77 : ∃ x y z : ℕ, 77 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 7, by decide⟩
private theorem ex_3_78 : ∃ x y z : ℕ, 78 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 0, 7, by decide⟩
private theorem ex_3_79 : ∃ x y z : ℕ, 79 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 2, 6, by decide⟩
private theorem ex_3_80 : ∃ x y z : ℕ, 80 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 7, by decide⟩
private theorem ex_3_81 : ∃ x y z : ℕ, 81 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 7, by decide⟩
private theorem ex_3_82 : ∃ x y z : ℕ, 82 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 2, by decide⟩
private theorem ex_3_83 : ∃ x y z : ℕ, 83 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 2, by decide⟩
private theorem ex_3_84 : ∃ x y z : ℕ, 84 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 6, by decide⟩
private theorem ex_3_85 : ∃ x y z : ℕ, 85 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 6, by decide⟩
private theorem ex_3_86 : ∃ x y z : ℕ, 86 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 1, 7, by decide⟩
private theorem ex_3_87 : ∃ x y z : ℕ, 87 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 6, by decide⟩
private theorem ex_3_88 : ∃ x y z : ℕ, 88 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 5, by decide⟩
private theorem ex_3_89 : ∃ x y z : ℕ, 89 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 7, by decide⟩
private theorem ex_3_90 : ∃ x y z : ℕ, 90 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 3, by decide⟩
private theorem ex_3_91 : ∃ x y z : ℕ, 91 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 3, by decide⟩
private theorem ex_3_92 : ∃ x y z : ℕ, 92 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 7, by decide⟩
private theorem ex_3_93 : ∃ x y z : ℕ, 93 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 5, 3, by decide⟩
private theorem ex_3_94 : ∃ x y z : ℕ, 94 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 4, 5, by decide⟩
private theorem ex_3_95 : ∃ x y z : ℕ, 95 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 7, by decide⟩
private theorem ex_3_96 : ∃ x y z : ℕ, 96 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 5, 3, by decide⟩
private theorem ex_3_97 : ∃ x y z : ℕ, 97 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨5, 5, 2, by decide⟩
private theorem ex_3_98 : ∃ x y z : ℕ, 98 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 4, 5, by decide⟩
private theorem ex_3_99 : ∃ x y z : ℕ, 99 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 2, 7, by decide⟩
private theorem ex_3_100 : ∃ x y z : ℕ, 100 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 8, by decide⟩
private theorem ex_3_101 : ∃ x y z : ℕ, 101 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 4, by decide⟩
private theorem ex_3_102 : ∃ x y z : ℕ, 102 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 4, by decide⟩
private theorem ex_3_103 : ∃ x y z : ℕ, 103 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 8, by decide⟩
private theorem ex_3_104 : ∃ x y z : ℕ, 104 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 7, by decide⟩
private theorem ex_3_105 : ∃ x y z : ℕ, 105 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 6, by decide⟩
private theorem ex_3_106 : ∃ x y z : ℕ, 106 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 4, 6, by decide⟩
private theorem ex_3_107 : ∃ x y z : ℕ, 107 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 3, 7, by decide⟩
private theorem ex_3_108 : ∃ x y z : ℕ, 108 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 0, by decide⟩
private theorem ex_3_109 : ∃ x y z : ℕ, 109 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 6, 0, by decide⟩
private theorem ex_3_110 : ∃ x y z : ℕ, 110 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 1, by decide⟩
private theorem ex_3_111 : ∃ x y z : ℕ, 111 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 6, 1, by decide⟩
private theorem ex_3_112 : ∃ x y z : ℕ, 112 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 8, by decide⟩
private theorem ex_3_113 : ∃ x y z : ℕ, 113 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 8, by decide⟩
private theorem ex_3_114 : ∃ x y z : ℕ, 114 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 6, 0, by decide⟩
private theorem ex_3_115 : ∃ x y z : ℕ, 115 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 5, by decide⟩
private theorem ex_3_116 : ∃ x y z : ℕ, 116 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 5, by decide⟩
private theorem ex_3_117 : ∃ x y z : ℕ, 117 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨7, 2, 7, by decide⟩
private theorem ex_3_118 : ∃ x y z : ℕ, 118 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 5, 5, by decide⟩
private theorem ex_3_119 : ∃ x y z : ℕ, 119 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨5, 3, 7, by decide⟩
private theorem ex_3_120 : ∃ x y z : ℕ, 120 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 6, 1, by decide⟩
private theorem ex_3_121 : ∃ x y z : ℕ, 121 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 5, 5, by decide⟩
private theorem ex_3_122 : ∃ x y z : ℕ, 122 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 2, 8, by decide⟩
private theorem ex_3_123 : ∃ x y z : ℕ, 123 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 3, by decide⟩
private theorem ex_3_124 : ∃ x y z : ℕ, 124 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 6, 3, by decide⟩
private theorem ex_3_125 : ∃ x y z : ℕ, 125 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 7, by decide⟩
private theorem ex_3_126 : ∃ x y z : ℕ, 126 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 0, 9, by decide⟩
private theorem ex_3_127 : ∃ x y z : ℕ, 127 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 3, 8, by decide⟩
private theorem ex_3_128 : ∃ x y z : ℕ, 128 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 3, 8, by decide⟩
private theorem ex_3_129 : ∃ x y z : ℕ, 129 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 1, 9, by decide⟩
private theorem ex_3_130 : ∃ x y z : ℕ, 130 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 1, 9, by decide⟩
private theorem ex_3_131 : ∃ x y z : ℕ, 131 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 4, 7, by decide⟩
private theorem ex_3_132 : ∃ x y z : ℕ, 132 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 5, 6, by decide⟩
private theorem ex_3_133 : ∃ x y z : ℕ, 133 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 5, 6, by decide⟩
private theorem ex_3_134 : ∃ x y z : ℕ, 134 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 6, 4, by decide⟩
private theorem ex_3_135 : ∃ x y z : ℕ, 135 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 6, 4, by decide⟩
private theorem ex_3_136 : ∃ x y z : ℕ, 136 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 0, 9, by decide⟩
private theorem ex_3_137 : ∃ x y z : ℕ, 137 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 6, 4, by decide⟩
private theorem ex_3_138 : ∃ x y z : ℕ, 138 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 2, 9, by decide⟩
private theorem ex_3_139 : ∃ x y z : ℕ, 139 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 2, 9, by decide⟩
private theorem ex_3_140 : ∃ x y z : ℕ, 140 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 6, 4, by decide⟩
private theorem ex_3_141 : ∃ x y z : ℕ, 141 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨2, 2, 9, by decide⟩
private theorem ex_3_142 : ∃ x y z : ℕ, 142 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨4, 5, 6, by decide⟩
private theorem ex_3_143 : ∃ x y z : ℕ, 143 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨7, 5, 5, by decide⟩
private theorem ex_3_144 : ∃ x y z : ℕ, 144 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨3, 2, 9, by decide⟩
private theorem ex_3_145 : ∃ x y z : ℕ, 145 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨9, 0, 8, by decide⟩
private theorem ex_3_146 : ∃ x y z : ℕ, 146 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨6, 4, 7, by decide⟩
private theorem ex_3_147 : ∃ x y z : ℕ, 147 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 7, 0, by decide⟩
private theorem ex_3_148 : ∃ x y z : ℕ, 148 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 4, 8, by decide⟩
private theorem ex_3_149 : ∃ x y z : ℕ, 149 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨0, 7, 1, by decide⟩
private theorem ex_3_150 : ∃ x y z : ℕ, 150 = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := ⟨1, 7, 1, by decide⟩
private theorem blk_3_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_0
  · exact ex_3_1
  · exact ex_3_2
  · exact ex_3_3
  · exact ex_3_4
  · exact ex_3_5
  · exact ex_3_6
  · exact ex_3_7
  · exact ex_3_8
  · exact ex_3_9
  · exact ex_3_10
  · exact ex_3_11
  · exact ex_3_12
  · exact ex_3_13
  · exact ex_3_14
  · exact ex_3_15
  · exact ex_3_16
  · exact ex_3_17
  · exact ex_3_18
  · exact ex_3_19
private theorem blk_3_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_20
  · exact ex_3_21
  · exact ex_3_22
  · exact ex_3_23
  · exact ex_3_24
  · exact ex_3_25
  · exact ex_3_26
  · exact ex_3_27
  · exact ex_3_28
  · exact ex_3_29
  · exact ex_3_30
  · exact ex_3_31
  · exact ex_3_32
  · exact ex_3_33
  · exact ex_3_34
  · exact ex_3_35
  · exact ex_3_36
  · exact ex_3_37
  · exact ex_3_38
  · exact ex_3_39
private theorem blk_3_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_40
  · exact ex_3_41
  · exact ex_3_42
  · exact ex_3_43
  · exact ex_3_44
  · exact ex_3_45
  · exact ex_3_46
  · exact ex_3_47
  · exact ex_3_48
  · exact ex_3_49
  · exact ex_3_50
  · exact ex_3_51
  · exact ex_3_52
  · exact ex_3_53
  · exact ex_3_54
  · exact ex_3_55
  · exact ex_3_56
  · exact ex_3_57
  · exact ex_3_58
  · exact ex_3_59
private theorem blk_3_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_60
  · exact ex_3_61
  · exact ex_3_62
  · exact ex_3_63
  · exact ex_3_64
  · exact ex_3_65
  · exact ex_3_66
  · exact ex_3_67
  · exact ex_3_68
  · exact ex_3_69
  · exact ex_3_70
  · exact ex_3_71
  · exact ex_3_72
  · exact ex_3_73
  · exact ex_3_74
  · exact ex_3_75
  · exact ex_3_76
  · exact ex_3_77
  · exact ex_3_78
  · exact ex_3_79
private theorem blk_3_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_80
  · exact ex_3_81
  · exact ex_3_82
  · exact ex_3_83
  · exact ex_3_84
  · exact ex_3_85
  · exact ex_3_86
  · exact ex_3_87
  · exact ex_3_88
  · exact ex_3_89
  · exact ex_3_90
  · exact ex_3_91
  · exact ex_3_92
  · exact ex_3_93
  · exact ex_3_94
  · exact ex_3_95
  · exact ex_3_96
  · exact ex_3_97
  · exact ex_3_98
  · exact ex_3_99
private theorem blk_3_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_100
  · exact ex_3_101
  · exact ex_3_102
  · exact ex_3_103
  · exact ex_3_104
  · exact ex_3_105
  · exact ex_3_106
  · exact ex_3_107
  · exact ex_3_108
  · exact ex_3_109
  · exact ex_3_110
  · exact ex_3_111
  · exact ex_3_112
  · exact ex_3_113
  · exact ex_3_114
  · exact ex_3_115
  · exact ex_3_116
  · exact ex_3_117
  · exact ex_3_118
  · exact ex_3_119
private theorem blk_3_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_120
  · exact ex_3_121
  · exact ex_3_122
  · exact ex_3_123
  · exact ex_3_124
  · exact ex_3_125
  · exact ex_3_126
  · exact ex_3_127
  · exact ex_3_128
  · exact ex_3_129
  · exact ex_3_130
  · exact ex_3_131
  · exact ex_3_132
  · exact ex_3_133
  · exact ex_3_134
  · exact ex_3_135
  · exact ex_3_136
  · exact ex_3_137
  · exact ex_3_138
  · exact ex_3_139
private theorem blk_3_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact ex_3_140
  · exact ex_3_141
  · exact ex_3_142
  · exact ex_3_143
  · exact ex_3_144
  · exact ex_3_145
  · exact ex_3_146
  · exact ex_3_147
  · exact ex_3_148
  · exact ex_3_149
  · exact ex_3_150
private theorem rng_3 (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) : ∃ x y z : ℕ, n = x * (x + 1) / 2 + 3 * y ^ 2 + z * (3 * z + 1) / 2 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact blk_3_0_19 n hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact blk_3_20_39 n h20 (Nat.lt_succ_iff.mp h40)
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact blk_3_40_59 n h40 (Nat.lt_succ_iff.mp h60)
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact blk_3_60_79 n h60 (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact blk_3_80_99 n h80 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact blk_3_100_119 n h100 (Nat.lt_succ_iff.mp h120)
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact blk_3_120_139 n h120 (Nat.lt_succ_iff.mp h140)
  exact blk_3_140_150 n h140 hN

def H1 : Prop :=
  ∀ c ∈ ({2, 3} : Finset ℕ), ∀ n : ℕ, n ≤ 150 → ∃ x y z : ℕ, n = x * (x + 1) / 2 + c * y ^ 2 + z * (3 * z + 1) / 2

def H2 : Prop :=
  ∀ c ∈ ({2, 3} : Finset ℕ), ∀ n : ℕ, 150 < n → ∃ x y z : ℕ, n = x * (x + 1) / 2 + c * y ^ 2 + z * (3 * z + 1) / 2

theorem H1_holds : H1 := by
  intro c hc n hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact rng_2 n (Nat.zero_le n) hN
  · exact rng_3 n (Nat.zero_le n) hN

theorem main : H1 → H2 → OMA.R_oeis_a254661_R1.H3 := by
  intro h1 h2 c hc n
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 c hc n h
  · exact h1 c hc n h

end OMA.R_oeis_a254661_R1_H3_R1
