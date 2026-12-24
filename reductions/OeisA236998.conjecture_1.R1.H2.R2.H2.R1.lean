import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R2
import Mathlib


/-
  Every m with 10 < m ≤ 170 satisfies the leftover claim H2 of OeisA236998.conjecture_1.R1.H2.R2, by explicit witnesses.
  The leftover is every m > 170.
-/

namespace OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1

private theorem exists_11 (ho : ¬ 2 ∣ 11) (h19 : 11 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 11 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_12 (ho : ¬ 2 ∣ 12) (h19 : 12 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 12 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_13 (ho : ¬ 2 ∣ 13) (h19 : 13 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 13 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_14 (ho : ¬ 2 ∣ 14) (h19 : 14 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 14 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_15 (ho : ¬ 2 ∣ 15) (h19 : 15 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 15 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 12, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_16 (ho : ¬ 2 ∣ 16) (h19 : 16 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 16 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_17 (ho : ¬ 2 ∣ 17) (h19 : 17 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 17 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 16, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_18 (ho : ¬ 2 ∣ 18) (h19 : 18 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 18 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_19 (ho : ¬ 2 ∣ 19) (h19 : 19 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 19 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd rfl h19
private theorem exists_20 (ho : ¬ 2 ∣ 20) (h19 : 20 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 20 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_21 (ho : ¬ 2 ∣ 21) (h19 : 21 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 21 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 20, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_22 (ho : ¬ 2 ∣ 22) (h19 : 22 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 22 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_23 (ho : ¬ 2 ∣ 23) (h19 : 23 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 23 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨6, 17, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_24 (ho : ¬ 2 ∣ 24) (h19 : 24 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 24 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_25 (ho : ¬ 2 ∣ 25) (h19 : 25 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 25 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 24, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_26 (ho : ¬ 2 ∣ 26) (h19 : 26 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 26 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_27 (ho : ¬ 2 ∣ 27) (h19 : 27 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 27 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨8, 19, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_28 (ho : ¬ 2 ∣ 28) (h19 : 28 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 28 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_29 (ho : ¬ 2 ∣ 29) (h19 : 29 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 29 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 27, by norm_num, by norm_num, by norm_num, ⟨6, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_30 (ho : ¬ 2 ∣ 30) (h19 : 30 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 30 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_31 (ho : ¬ 2 ∣ 31) (h19 : 31 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 31 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 30, by norm_num, by norm_num, by norm_num, ⟨4, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_32 (ho : ¬ 2 ∣ 32) (h19 : 32 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 32 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_33 (ho : ¬ 2 ∣ 33) (h19 : 33 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 33 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨7, 26, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_34 (ho : ¬ 2 ∣ 34) (h19 : 34 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 34 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_35 (ho : ¬ 2 ∣ 35) (h19 : 35 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 35 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 32, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_36 (ho : ¬ 2 ∣ 36) (h19 : 36 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 36 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_37 (ho : ¬ 2 ∣ 37) (h19 : 37 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 37 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 34, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_38 (ho : ¬ 2 ∣ 38) (h19 : 38 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 38 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_39 (ho : ¬ 2 ∣ 39) (h19 : 39 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 39 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 38, by norm_num, by norm_num, by norm_num, ⟨6, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_40 (ho : ¬ 2 ∣ 40) (h19 : 40 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 40 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_41 (ho : ¬ 2 ∣ 41) (h19 : 41 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 41 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨4, 37, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_42 (ho : ¬ 2 ∣ 42) (h19 : 42 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 42 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_43 (ho : ¬ 2 ∣ 43) (h19 : 43 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 43 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 40, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_44 (ho : ¬ 2 ∣ 44) (h19 : 44 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 44 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_45 (ho : ¬ 2 ∣ 45) (h19 : 45 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 45 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨9, 36, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_46 (ho : ¬ 2 ∣ 46) (h19 : 46 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 46 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_47 (ho : ¬ 2 ∣ 47) (h19 : 47 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 47 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨15, 32, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_48 (ho : ¬ 2 ∣ 48) (h19 : 48 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 48 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_49 (ho : ¬ 2 ∣ 49) (h19 : 49 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 49 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨7, 42, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_50 (ho : ¬ 2 ∣ 50) (h19 : 50 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 50 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_51 (ho : ¬ 2 ∣ 51) (h19 : 51 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 51 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 48, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_52 (ho : ¬ 2 ∣ 52) (h19 : 52 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 52 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_53 (ho : ¬ 2 ∣ 53) (h19 : 53 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 53 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 51, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_54 (ho : ¬ 2 ∣ 54) (h19 : 54 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 54 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_55 (ho : ¬ 2 ∣ 55) (h19 : 55 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 55 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 54, by norm_num, by norm_num, by norm_num, ⟨6, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_56 (ho : ¬ 2 ∣ 56) (h19 : 56 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 56 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_57 (ho : ¬ 2 ∣ 57) (h19 : 57 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 57 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨20, 37, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_58 (ho : ¬ 2 ∣ 58) (h19 : 58 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 58 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_59 (ho : ¬ 2 ∣ 59) (h19 : 59 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 59 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 54, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_60 (ho : ¬ 2 ∣ 60) (h19 : 60 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 60 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_61 (ho : ¬ 2 ∣ 61) (h19 : 61 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 61 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨4, 57, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_62 (ho : ¬ 2 ∣ 62) (h19 : 62 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 62 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_63 (ho : ¬ 2 ∣ 63) (h19 : 63 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 63 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 60, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_64 (ho : ¬ 2 ∣ 64) (h19 : 64 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 64 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_65 (ho : ¬ 2 ∣ 65) (h19 : 65 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 65 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 64, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_66 (ho : ¬ 2 ∣ 66) (h19 : 66 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 66 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_67 (ho : ¬ 2 ∣ 67) (h19 : 67 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 67 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨4, 63, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_68 (ho : ¬ 2 ∣ 68) (h19 : 68 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 68 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_69 (ho : ¬ 2 ∣ 69) (h19 : 69 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 69 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 68, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_70 (ho : ¬ 2 ∣ 70) (h19 : 70 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 70 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_71 (ho : ¬ 2 ∣ 71) (h19 : 71 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 71 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨17, 54, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_72 (ho : ¬ 2 ∣ 72) (h19 : 72 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 72 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_73 (ho : ¬ 2 ∣ 73) (h19 : 73 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 73 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 68, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_74 (ho : ¬ 2 ∣ 74) (h19 : 74 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 74 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_75 (ho : ¬ 2 ∣ 75) (h19 : 75 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 75 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 73, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_76 (ho : ¬ 2 ∣ 76) (h19 : 76 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 76 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_77 (ho : ¬ 2 ∣ 77) (h19 : 77 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 77 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 74, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_78 (ho : ¬ 2 ∣ 78) (h19 : 78 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 78 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_79 (ho : ¬ 2 ∣ 79) (h19 : 79 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 79 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 76, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_80 (ho : ¬ 2 ∣ 80) (h19 : 80 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 80 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_81 (ho : ¬ 2 ∣ 81) (h19 : 81 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 81 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 80, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_82 (ho : ¬ 2 ∣ 82) (h19 : 82 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 82 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_83 (ho : ¬ 2 ∣ 83) (h19 : 83 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 83 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨10, 73, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_84 (ho : ¬ 2 ∣ 84) (h19 : 84 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 84 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_85 (ho : ¬ 2 ∣ 85) (h19 : 85 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 85 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 80, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_86 (ho : ¬ 2 ∣ 86) (h19 : 86 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 86 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_87 (ho : ¬ 2 ∣ 87) (h19 : 87 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 87 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨24, 63, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_88 (ho : ¬ 2 ∣ 88) (h19 : 88 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 88 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_89 (ho : ¬ 2 ∣ 89) (h19 : 89 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 89 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨4, 85, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_90 (ho : ¬ 2 ∣ 90) (h19 : 90 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 90 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_91 (ho : ¬ 2 ∣ 91) (h19 : 91 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 91 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨6, 85, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_92 (ho : ¬ 2 ∣ 92) (h19 : 92 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 92 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_93 (ho : ¬ 2 ∣ 93) (h19 : 93 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 93 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 91, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_94 (ho : ¬ 2 ∣ 94) (h19 : 94 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 94 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_95 (ho : ¬ 2 ∣ 95) (h19 : 95 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 95 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨19, 76, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_96 (ho : ¬ 2 ∣ 96) (h19 : 96 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 96 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_97 (ho : ¬ 2 ∣ 97) (h19 : 97 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 97 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 96, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_98 (ho : ¬ 2 ∣ 98) (h19 : 98 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 98 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_99 (ho : ¬ 2 ∣ 99) (h19 : 99 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 99 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨8, 91, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_100 (ho : ¬ 2 ∣ 100) (h19 : 100 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 100 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_101 (ho : ¬ 2 ∣ 101) (h19 : 101 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 101 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 96, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_102 (ho : ¬ 2 ∣ 102) (h19 : 102 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 102 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_103 (ho : ¬ 2 ∣ 103) (h19 : 103 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 103 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_104 (ho : ¬ 2 ∣ 104) (h19 : 104 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 104 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_105 (ho : ¬ 2 ∣ 105) (h19 : 105 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 105 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨4, 101, by norm_num, by norm_num, by norm_num, ⟨20, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_106 (ho : ¬ 2 ∣ 106) (h19 : 106 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 106 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_107 (ho : ¬ 2 ∣ 107) (h19 : 107 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 107 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 102, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_108 (ho : ¬ 2 ∣ 108) (h19 : 108 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 108 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_109 (ho : ¬ 2 ∣ 109) (h19 : 109 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 109 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨24, 85, by norm_num, by norm_num, by norm_num, ⟨32, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_110 (ho : ¬ 2 ∣ 110) (h19 : 110 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 110 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_111 (ho : ¬ 2 ∣ 111) (h19 : 111 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 111 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 108, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_112 (ho : ¬ 2 ∣ 112) (h19 : 112 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 112 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_113 (ho : ¬ 2 ∣ 113) (h19 : 113 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 113 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 111, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_114 (ho : ¬ 2 ∣ 114) (h19 : 114 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 114 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_115 (ho : ¬ 2 ∣ 115) (h19 : 115 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 115 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨23, 92, by norm_num, by norm_num, by norm_num, ⟨44, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_116 (ho : ¬ 2 ∣ 116) (h19 : 116 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 116 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_117 (ho : ¬ 2 ∣ 117) (h19 : 117 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 117 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 114, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_118 (ho : ¬ 2 ∣ 118) (h19 : 118 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 118 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_119 (ho : ¬ 2 ∣ 119) (h19 : 119 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 119 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 117, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_120 (ho : ¬ 2 ∣ 120) (h19 : 120 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 120 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_121 (ho : ¬ 2 ∣ 121) (h19 : 121 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 121 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 120, by norm_num, by norm_num, by norm_num, ⟨8, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_122 (ho : ¬ 2 ∣ 122) (h19 : 122 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 122 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_123 (ho : ¬ 2 ∣ 123) (h19 : 123 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 123 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨12, 111, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_124 (ho : ¬ 2 ∣ 124) (h19 : 124 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 124 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_125 (ho : ¬ 2 ∣ 125) (h19 : 125 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 125 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 120, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_126 (ho : ¬ 2 ∣ 126) (h19 : 126 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 126 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_127 (ho : ¬ 2 ∣ 127) (h19 : 127 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 127 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨10, 117, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_128 (ho : ¬ 2 ∣ 128) (h19 : 128 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 128 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_129 (ho : ¬ 2 ∣ 129) (h19 : 129 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 129 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 126, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_130 (ho : ¬ 2 ∣ 130) (h19 : 130 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 130 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_131 (ho : ¬ 2 ∣ 131) (h19 : 131 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 131 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_132 (ho : ¬ 2 ∣ 132) (h19 : 132 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 132 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_133 (ho : ¬ 2 ∣ 133) (h19 : 133 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 133 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨19, 114, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_134 (ho : ¬ 2 ∣ 134) (h19 : 134 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 134 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_135 (ho : ¬ 2 ∣ 135) (h19 : 135 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 135 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨25, 110, by norm_num, by norm_num, by norm_num, ⟨40, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_136 (ho : ¬ 2 ∣ 136) (h19 : 136 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 136 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_137 (ho : ¬ 2 ∣ 137) (h19 : 137 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 137 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 135, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_138 (ho : ¬ 2 ∣ 138) (h19 : 138 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 138 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_139 (ho : ¬ 2 ∣ 139) (h19 : 139 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 139 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 136, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_140 (ho : ¬ 2 ∣ 140) (h19 : 140 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 140 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_141 (ho : ¬ 2 ∣ 141) (h19 : 141 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 141 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨15, 126, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_142 (ho : ¬ 2 ∣ 142) (h19 : 142 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 142 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_143 (ho : ¬ 2 ∣ 143) (h19 : 143 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 143 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨8, 135, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_144 (ho : ¬ 2 ∣ 144) (h19 : 144 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 144 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_145 (ho : ¬ 2 ∣ 145) (h19 : 145 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 145 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨10, 135, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_146 (ho : ¬ 2 ∣ 146) (h19 : 146 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 146 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_147 (ho : ¬ 2 ∣ 147) (h19 : 147 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 147 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 146, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_148 (ho : ¬ 2 ∣ 148) (h19 : 148 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 148 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_149 (ho : ¬ 2 ∣ 149) (h19 : 149 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 149 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 148, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_150 (ho : ¬ 2 ∣ 150) (h19 : 150 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 150 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_151 (ho : ¬ 2 ∣ 151) (h19 : 151 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 151 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 146, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_152 (ho : ¬ 2 ∣ 152) (h19 : 152 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 152 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_153 (ho : ¬ 2 ∣ 153) (h19 : 153 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 153 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨1, 152, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_154 (ho : ¬ 2 ∣ 154) (h19 : 154 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 154 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_155 (ho : ¬ 2 ∣ 155) (h19 : 155 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 155 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨19, 136, by norm_num, by norm_num, by norm_num, ⟨48, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_156 (ho : ¬ 2 ∣ 156) (h19 : 156 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 156 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_157 (ho : ¬ 2 ∣ 157) (h19 : 157 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 157 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨5, 152, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_158 (ho : ¬ 2 ∣ 158) (h19 : 158 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 158 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_159 (ho : ¬ 2 ∣ 159) (h19 : 159 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 159 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨48, 111, by norm_num, by norm_num, by norm_num, ⟨48, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_160 (ho : ¬ 2 ∣ 160) (h19 : 160 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 160 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_161 (ho : ¬ 2 ∣ 161) (h19 : 161 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 161 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨23, 138, by norm_num, by norm_num, by norm_num, ⟨44, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_162 (ho : ¬ 2 ∣ 162) (h19 : 162 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 162 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_163 (ho : ¬ 2 ∣ 163) (h19 : 163 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 163 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨3, 160, by norm_num, by norm_num, by norm_num, ⟨16, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_164 (ho : ¬ 2 ∣ 164) (h19 : 164 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 164 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_165 (ho : ¬ 2 ∣ 165) (h19 : 165 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 165 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨2, 163, by norm_num, by norm_num, by norm_num, ⟨18, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_166 (ho : ¬ 2 ∣ 166) (h19 : 166 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 166 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_167 (ho : ¬ 2 ∣ 167) (h19 : 167 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 167 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨32, 135, by norm_num, by norm_num, by norm_num, ⟨48, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_168 (ho : ¬ 2 ∣ 168) (h19 : 168 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 168 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_169 (ho : ¬ 2 ∣ 169) (h19 : 169 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 169 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  ⟨17, 152, by norm_num, by norm_num, by norm_num, ⟨48, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_170 (ho : ¬ 2 ∣ 170) (h19 : 170 ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 170 ∧ IsSquare (2 * (x.totient * y.totient)) :=
  absurd (by set_option maxRecDepth 100000 in decide) ho
private theorem exists_block_11_30 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 30) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_11 ho h19
  · exact exists_12 ho h19
  · exact exists_13 ho h19
  · exact exists_14 ho h19
  · exact exists_15 ho h19
  · exact exists_16 ho h19
  · exact exists_17 ho h19
  · exact exists_18 ho h19
  · exact exists_19 ho h19
  · exact exists_20 ho h19
  · exact exists_21 ho h19
  · exact exists_22 ho h19
  · exact exists_23 ho h19
  · exact exists_24 ho h19
  · exact exists_25 ho h19
  · exact exists_26 ho h19
  · exact exists_27 ho h19
  · exact exists_28 ho h19
  · exact exists_29 ho h19
  · exact exists_30 ho h19
private theorem exists_block_31_50 (m : ℕ) (hlo : 31 ≤ m) (hhi : m ≤ 50) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_31 ho h19
  · exact exists_32 ho h19
  · exact exists_33 ho h19
  · exact exists_34 ho h19
  · exact exists_35 ho h19
  · exact exists_36 ho h19
  · exact exists_37 ho h19
  · exact exists_38 ho h19
  · exact exists_39 ho h19
  · exact exists_40 ho h19
  · exact exists_41 ho h19
  · exact exists_42 ho h19
  · exact exists_43 ho h19
  · exact exists_44 ho h19
  · exact exists_45 ho h19
  · exact exists_46 ho h19
  · exact exists_47 ho h19
  · exact exists_48 ho h19
  · exact exists_49 ho h19
  · exact exists_50 ho h19
private theorem exists_block_51_70 (m : ℕ) (hlo : 51 ≤ m) (hhi : m ≤ 70) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_51 ho h19
  · exact exists_52 ho h19
  · exact exists_53 ho h19
  · exact exists_54 ho h19
  · exact exists_55 ho h19
  · exact exists_56 ho h19
  · exact exists_57 ho h19
  · exact exists_58 ho h19
  · exact exists_59 ho h19
  · exact exists_60 ho h19
  · exact exists_61 ho h19
  · exact exists_62 ho h19
  · exact exists_63 ho h19
  · exact exists_64 ho h19
  · exact exists_65 ho h19
  · exact exists_66 ho h19
  · exact exists_67 ho h19
  · exact exists_68 ho h19
  · exact exists_69 ho h19
  · exact exists_70 ho h19
private theorem exists_block_71_90 (m : ℕ) (hlo : 71 ≤ m) (hhi : m ≤ 90) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_71 ho h19
  · exact exists_72 ho h19
  · exact exists_73 ho h19
  · exact exists_74 ho h19
  · exact exists_75 ho h19
  · exact exists_76 ho h19
  · exact exists_77 ho h19
  · exact exists_78 ho h19
  · exact exists_79 ho h19
  · exact exists_80 ho h19
  · exact exists_81 ho h19
  · exact exists_82 ho h19
  · exact exists_83 ho h19
  · exact exists_84 ho h19
  · exact exists_85 ho h19
  · exact exists_86 ho h19
  · exact exists_87 ho h19
  · exact exists_88 ho h19
  · exact exists_89 ho h19
  · exact exists_90 ho h19
private theorem exists_block_91_110 (m : ℕ) (hlo : 91 ≤ m) (hhi : m ≤ 110) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_91 ho h19
  · exact exists_92 ho h19
  · exact exists_93 ho h19
  · exact exists_94 ho h19
  · exact exists_95 ho h19
  · exact exists_96 ho h19
  · exact exists_97 ho h19
  · exact exists_98 ho h19
  · exact exists_99 ho h19
  · exact exists_100 ho h19
  · exact exists_101 ho h19
  · exact exists_102 ho h19
  · exact exists_103 ho h19
  · exact exists_104 ho h19
  · exact exists_105 ho h19
  · exact exists_106 ho h19
  · exact exists_107 ho h19
  · exact exists_108 ho h19
  · exact exists_109 ho h19
  · exact exists_110 ho h19
private theorem exists_block_111_130 (m : ℕ) (hlo : 111 ≤ m) (hhi : m ≤ 130) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_111 ho h19
  · exact exists_112 ho h19
  · exact exists_113 ho h19
  · exact exists_114 ho h19
  · exact exists_115 ho h19
  · exact exists_116 ho h19
  · exact exists_117 ho h19
  · exact exists_118 ho h19
  · exact exists_119 ho h19
  · exact exists_120 ho h19
  · exact exists_121 ho h19
  · exact exists_122 ho h19
  · exact exists_123 ho h19
  · exact exists_124 ho h19
  · exact exists_125 ho h19
  · exact exists_126 ho h19
  · exact exists_127 ho h19
  · exact exists_128 ho h19
  · exact exists_129 ho h19
  · exact exists_130 ho h19
private theorem exists_block_131_150 (m : ℕ) (hlo : 131 ≤ m) (hhi : m ≤ 150) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_131 ho h19
  · exact exists_132 ho h19
  · exact exists_133 ho h19
  · exact exists_134 ho h19
  · exact exists_135 ho h19
  · exact exists_136 ho h19
  · exact exists_137 ho h19
  · exact exists_138 ho h19
  · exact exists_139 ho h19
  · exact exists_140 ho h19
  · exact exists_141 ho h19
  · exact exists_142 ho h19
  · exact exists_143 ho h19
  · exact exists_144 ho h19
  · exact exists_145 ho h19
  · exact exists_146 ho h19
  · exact exists_147 ho h19
  · exact exists_148 ho h19
  · exact exists_149 ho h19
  · exact exists_150 ho h19
private theorem exists_block_151_170 (m : ℕ) (hlo : 151 ≤ m) (hhi : m ≤ 170) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  interval_cases m
  · exact exists_151 ho h19
  · exact exists_152 ho h19
  · exact exists_153 ho h19
  · exact exists_154 ho h19
  · exact exists_155 ho h19
  · exact exists_156 ho h19
  · exact exists_157 ho h19
  · exact exists_158 ho h19
  · exact exists_159 ho h19
  · exact exists_160 ho h19
  · exact exists_161 ho h19
  · exact exists_162 ho h19
  · exact exists_163 ho h19
  · exact exists_164 ho h19
  · exact exists_165 ho h19
  · exact exists_166 ho h19
  · exact exists_167 ho h19
  · exact exists_168 ho h19
  · exact exists_169 ho h19
  · exact exists_170 ho h19

private theorem exists_of_range (m : ℕ) (hn : 10 < m) (hN : m ≤ 170) (ho : ¬ 2 ∣ m) (h19 : m ≠ 19) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient)) := by
  rcases Nat.lt_or_ge m 31 with h31 | h31
  · exact exists_block_11_30 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h31) ho h19
  rcases Nat.lt_or_ge m 51 with h51 | h51
  · exact exists_block_31_50 m h31 (Nat.lt_succ_iff.mp h51) ho h19
  rcases Nat.lt_or_ge m 71 with h71 | h71
  · exact exists_block_51_70 m h51 (Nat.lt_succ_iff.mp h71) ho h19
  rcases Nat.lt_or_ge m 91 with h91 | h91
  · exact exists_block_71_90 m h71 (Nat.lt_succ_iff.mp h91) ho h19
  rcases Nat.lt_or_ge m 111 with h111 | h111
  · exact exists_block_91_110 m h91 (Nat.lt_succ_iff.mp h111) ho h19
  rcases Nat.lt_or_ge m 131 with h131 | h131
  · exact exists_block_111_130 m h111 (Nat.lt_succ_iff.mp h131) ho h19
  rcases Nat.lt_or_ge m 151 with h151 | h151
  · exact exists_block_131_150 m h131 (Nat.lt_succ_iff.mp h151) ho h19
  exact exists_block_151_170 m h151 hN ho h19

def H1 : Prop :=
  ∀ m : ℕ, 10 < m → m ≤ 170 → ¬ 2 ∣ m → m ≠ 19 →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient))

def H2 : Prop :=
  ∀ m : ℕ, 170 < m → ¬ 2 ∣ m → m ≠ 19 →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient))

theorem H1_holds : H1 := by
  intro m hn hN ho h19
  exact exists_of_range m hn hN ho h19

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1_H2_R2.H2 := by
  intro h1 h2 m hn ho h19
  rcases Nat.lt_or_ge 170 m with h | h
  · exact h2 m h ho h19
  · exact h1 m hn h ho h19

end OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1
