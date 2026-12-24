import OMAReductions.R_oeis_a387947_R3
import Mathlib

/-
  Explicit witnesses for odd m with 27 ≤ m ≤ 350 of H2 of oeis-a387947.R3.
  The leftover is the same statement for odd m > 350.
-/

namespace OMA.R_oeis_a387947_R3_H2_R1

private theorem exists_27 (ho : Odd 27) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 27 ∧ 27 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 28 ∧ 28 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_29 (ho : Odd 29) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 29 ∧ 29 ∣ a * (2 * b + a) :=
  ⟨23, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (ho : Odd 30) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 30 ∧ 30 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_31 (ho : Odd 31) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 31 ∧ 31 ∣ a * (2 * b + a) :=
  ⟨29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (ho : Odd 32) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 32 ∧ 32 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_33 (ho : Odd 33) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 33 ∧ 33 ∣ a * (2 * b + a) :=
  ⟨22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 34 ∧ 34 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_35 (ho : Odd 35) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 35 ∧ 35 ∣ a * (2 * b + a) :=
  ⟨5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 36 ∧ 36 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_37 (ho : Odd 37) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 37 ∧ 37 ∣ a * (2 * b + a) :=
  ⟨35, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : Odd 38) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 38 ∧ 38 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_39 (ho : Odd 39) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 39 ∧ 39 ∣ a * (2 * b + a) :=
  ⟨13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 40 ∧ 40 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_41 (ho : Odd 41) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 41 ∧ 41 ∣ a * (2 * b + a) :=
  ⟨37, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 42 ∧ 42 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_43 (ho : Odd 43) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 43 ∧ 43 ∣ a * (2 * b + a) :=
  ⟨39, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 44 ∧ 44 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_45 (ho : Odd 45) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 45 ∧ 45 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 46 ∧ 46 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_47 (ho : Odd 47) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 47 ∧ 47 ∣ a * (2 * b + a) :=
  ⟨41, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 48 ∧ 48 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_49 (ho : Odd 49) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 49 ∧ 49 ∣ a * (2 * b + a) :=
  ⟨47, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 50 ∧ 50 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_51 (ho : Odd 51) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 51 ∧ 51 ∣ a * (2 * b + a) :=
  ⟨34, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 52 ∧ 52 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_53 (ho : Odd 53) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 53 ∧ 53 ∣ a * (2 * b + a) :=
  ⟨49, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 54 ∧ 54 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_55 (ho : Odd 55) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 55 ∧ 55 ∣ a * (2 * b + a) :=
  ⟨20, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 56 ∧ 56 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_57 (ho : Odd 57) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 57 ∧ 57 ∣ a * (2 * b + a) :=
  ⟨19, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 58 ∧ 58 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_59 (ho : Odd 59) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 59 ∧ 59 ∣ a * (2 * b + a) :=
  ⟨53, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 60 ∧ 60 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_61 (ho : Odd 61) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 61 ∧ 61 ∣ a * (2 * b + a) :=
  ⟨51, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 62 ∧ 62 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_63 (ho : Odd 63) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 63 ∧ 63 ∣ a * (2 * b + a) :=
  ⟨7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 64 ∧ 64 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_65 (ho : Odd 65) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 65 ∧ 65 ∣ a * (2 * b + a) :=
  ⟨13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 66 ∧ 66 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_67 (ho : Odd 67) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 67 ∧ 67 ∣ a * (2 * b + a) :=
  ⟨63, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 68 ∧ 68 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_69 (ho : Odd 69) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 69 ∧ 69 ∣ a * (2 * b + a) :=
  ⟨67, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 70 ∧ 70 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_71 (ho : Odd 71) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 71 ∧ 71 ∣ a * (2 * b + a) :=
  ⟨67, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 72 ∧ 72 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_73 (ho : Odd 73) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 73 ∧ 73 ∣ a * (2 * b + a) :=
  ⟨63, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 74 ∧ 74 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_75 (ho : Odd 75) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 75 ∧ 75 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 76 ∧ 76 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_77 (ho : Odd 77) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 77 ∧ 77 ∣ a * (2 * b + a) :=
  ⟨7, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 78 ∧ 78 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_79 (ho : Odd 79) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 79 ∧ 79 ∣ a * (2 * b + a) :=
  ⟨77, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 80 ∧ 80 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_81 (ho : Odd 81) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 81 ∧ 81 ∣ a * (2 * b + a) :=
  ⟨27, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 82 ∧ 82 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_83 (ho : Odd 83) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 83 ∧ 83 ∣ a * (2 * b + a) :=
  ⟨79, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 84 ∧ 84 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_85 (ho : Odd 85) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 85 ∧ 85 ∣ a * (2 * b + a) :=
  ⟨68, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 86 ∧ 86 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_87 (ho : Odd 87) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 87 ∧ 87 ∣ a * (2 * b + a) :=
  ⟨85, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 88 ∧ 88 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_89 (ho : Odd 89) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 89 ∧ 89 ∣ a * (2 * b + a) :=
  ⟨83, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 90 ∧ 90 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_91 (ho : Odd 91) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 91 ∧ 91 ∣ a * (2 * b + a) :=
  ⟨89, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 92 ∧ 92 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_93 (ho : Odd 93) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 93 ∧ 93 ∣ a * (2 * b + a) :=
  ⟨27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 94 ∧ 94 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_95 (ho : Odd 95) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 95 ∧ 95 ∣ a * (2 * b + a) :=
  ⟨38, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 96 ∧ 96 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_97 (ho : Odd 97) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 97 ∧ 97 ∣ a * (2 * b + a) :=
  ⟨95, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 98 ∧ 98 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_99 (ho : Odd 99) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 99 ∧ 99 ∣ a * (2 * b + a) :=
  ⟨88, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 100 ∧ 100 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_101 (ho : Odd 101) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 101 ∧ 101 ∣ a * (2 * b + a) :=
  ⟨97, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 102 ∧ 102 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_103 (ho : Odd 103) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 103 ∧ 103 ∣ a * (2 * b + a) :=
  ⟨93, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 104 ∧ 104 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_105 (ho : Odd 105) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 105 ∧ 105 ∣ a * (2 * b + a) :=
  ⟨28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 106 ∧ 106 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_107 (ho : Odd 107) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 107 ∧ 107 ∣ a * (2 * b + a) :=
  ⟨103, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 108 ∧ 108 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_109 (ho : Odd 109) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 109 ∧ 109 ∣ a * (2 * b + a) :=
  ⟨87, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 110 ∧ 110 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_111 (ho : Odd 111) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 111 ∧ 111 ∣ a * (2 * b + a) :=
  ⟨33, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 112 ∧ 112 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_113 (ho : Odd 113) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 113 ∧ 113 ∣ a * (2 * b + a) :=
  ⟨109, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 114 ∧ 114 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_115 (ho : Odd 115) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 115 ∧ 115 ∣ a * (2 * b + a) :=
  ⟨113, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 116 ∧ 116 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_117 (ho : Odd 117) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 117 ∧ 117 ∣ a * (2 * b + a) :=
  ⟨52, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 118 ∧ 118 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_119 (ho : Odd 119) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 119 ∧ 119 ∣ a * (2 * b + a) :=
  ⟨49, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 120 ∧ 120 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_121 (ho : Odd 121) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 121 ∧ 121 ∣ a * (2 * b + a) :=
  ⟨119, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 122 ∧ 122 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_123 (ho : Odd 123) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 123 ∧ 123 ∣ a * (2 * b + a) :=
  ⟨82, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 124 ∧ 124 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_125 (ho : Odd 125) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 125 ∧ 125 ∣ a * (2 * b + a) :=
  ⟨15, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 126 ∧ 126 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_127 (ho : Odd 127) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 127 ∧ 127 ∣ a * (2 * b + a) :=
  ⟨123, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 128 ∧ 128 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_129 (ho : Odd 129) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 129 ∧ 129 ∣ a * (2 * b + a) :=
  ⟨43, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 130 ∧ 130 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_131 (ho : Odd 131) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 131 ∧ 131 ∣ a * (2 * b + a) :=
  ⟨125, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 132 ∧ 132 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_133 (ho : Odd 133) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 133 ∧ 133 ∣ a * (2 * b + a) :=
  ⟨19, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 134 ∧ 134 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_135 (ho : Odd 135) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 135 ∧ 135 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 136 ∧ 136 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_137 (ho : Odd 137) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 137 ∧ 137 ∣ a * (2 * b + a) :=
  ⟨133, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 138 ∧ 138 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_139 (ho : Odd 139) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 139 ∧ 139 ∣ a * (2 * b + a) :=
  ⟨137, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 140 ∧ 140 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_141 (ho : Odd 141) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 141 ∧ 141 ∣ a * (2 * b + a) :=
  ⟨94, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 142 ∧ 142 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_143 (ho : Odd 143) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 143 ∧ 143 ∣ a * (2 * b + a) :=
  ⟨130, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 144 ∧ 144 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_145 (ho : Odd 145) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 145 ∧ 145 ∣ a * (2 * b + a) :=
  ⟨85, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 146 ∧ 146 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_147 (ho : Odd 147) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 147 ∧ 147 ∣ a * (2 * b + a) :=
  ⟨49, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 148 ∧ 148 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_149 (ho : Odd 149) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 149 ∧ 149 ∣ a * (2 * b + a) :=
  ⟨143, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 150 ∧ 150 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_151 (ho : Odd 151) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 151 ∧ 151 ∣ a * (2 * b + a) :=
  ⟨141, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 152 ∧ 152 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_153 (ho : Odd 153) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 153 ∧ 153 ∣ a * (2 * b + a) :=
  ⟨34, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 154 ∧ 154 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_155 (ho : Odd 155) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 155 ∧ 155 ∣ a * (2 * b + a) :=
  ⟨31, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 156 ∧ 156 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_157 (ho : Odd 157) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 157 ∧ 157 ∣ a * (2 * b + a) :=
  ⟨155, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (ho : Odd 158) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 158 ∧ 158 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_159 (ho : Odd 159) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 159 ∧ 159 ∣ a * (2 * b + a) :=
  ⟨157, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (ho : Odd 160) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 160 ∧ 160 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_161 (ho : Odd 161) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 161 ∧ 161 ∣ a * (2 * b + a) :=
  ⟨42, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (ho : Odd 162) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 162 ∧ 162 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_163 (ho : Odd 163) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 163 ∧ 163 ∣ a * (2 * b + a) :=
  ⟨153, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (ho : Odd 164) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 164 ∧ 164 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_165 (ho : Odd 165) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 165 ∧ 165 ∣ a * (2 * b + a) :=
  ⟨55, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (ho : Odd 166) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 166 ∧ 166 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_167 (ho : Odd 167) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 167 ∧ 167 ∣ a * (2 * b + a) :=
  ⟨163, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (ho : Odd 168) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 168 ∧ 168 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_169 (ho : Odd 169) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 169 ∧ 169 ∣ a * (2 * b + a) :=
  ⟨167, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (ho : Odd 170) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 170 ∧ 170 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_171 (ho : Odd 171) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 171 ∧ 171 ∣ a * (2 * b + a) :=
  ⟨133, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (ho : Odd 172) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 172 ∧ 172 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_173 (ho : Odd 173) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 173 ∧ 173 ∣ a * (2 * b + a) :=
  ⟨163, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (ho : Odd 174) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 174 ∧ 174 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_175 (ho : Odd 175) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 175 ∧ 175 ∣ a * (2 * b + a) :=
  ⟨98, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (ho : Odd 176) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 176 ∧ 176 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_177 (ho : Odd 177) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 177 ∧ 177 ∣ a * (2 * b + a) :=
  ⟨118, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (ho : Odd 178) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 178 ∧ 178 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_179 (ho : Odd 179) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 179 ∧ 179 ∣ a * (2 * b + a) :=
  ⟨173, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (ho : Odd 180) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 180 ∧ 180 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_181 (ho : Odd 181) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 181 ∧ 181 ∣ a * (2 * b + a) :=
  ⟨177, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (ho : Odd 182) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 182 ∧ 182 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_183 (ho : Odd 183) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 183 ∧ 183 ∣ a * (2 * b + a) :=
  ⟨51, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (ho : Odd 184) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 184 ∧ 184 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_185 (ho : Odd 185) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 185 ∧ 185 ∣ a * (2 * b + a) :=
  ⟨35, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (ho : Odd 186) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 186 ∧ 186 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_187 (ho : Odd 187) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 187 ∧ 187 ∣ a * (2 * b + a) :=
  ⟨119, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (ho : Odd 188) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 188 ∧ 188 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_189 (ho : Odd 189) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 189 ∧ 189 ∣ a * (2 * b + a) :=
  ⟨133, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (ho : Odd 190) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 190 ∧ 190 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_191 (ho : Odd 191) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 191 ∧ 191 ∣ a * (2 * b + a) :=
  ⟨187, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (ho : Odd 192) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 192 ∧ 192 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_193 (ho : Odd 193) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 193 ∧ 193 ∣ a * (2 * b + a) :=
  ⟨189, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (ho : Odd 194) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 194 ∧ 194 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_195 (ho : Odd 195) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 195 ∧ 195 ∣ a * (2 * b + a) :=
  ⟨13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (ho : Odd 196) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 196 ∧ 196 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_197 (ho : Odd 197) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 197 ∧ 197 ∣ a * (2 * b + a) :=
  ⟨191, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (ho : Odd 198) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 198 ∧ 198 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_199 (ho : Odd 199) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 199 ∧ 199 ∣ a * (2 * b + a) :=
  ⟨197, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (ho : Odd 200) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 200 ∧ 200 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_201 (ho : Odd 201) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 201 ∧ 201 ∣ a * (2 * b + a) :=
  ⟨67, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 202 ∧ 202 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_203 (ho : Odd 203) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 203 ∧ 203 ∣ a * (2 * b + a) :=
  ⟨145, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 204 ∧ 204 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_205 (ho : Odd 205) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 205 ∧ 205 ∣ a * (2 * b + a) :=
  ⟨80, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 206 ∧ 206 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_207 (ho : Odd 207) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 207 ∧ 207 ∣ a * (2 * b + a) :=
  ⟨115, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 208 ∧ 208 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_209 (ho : Odd 209) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 209 ∧ 209 ∣ a * (2 * b + a) :=
  ⟨55, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 210 ∧ 210 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_211 (ho : Odd 211) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 211 ∧ 211 ∣ a * (2 * b + a) :=
  ⟨209, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (ho : Odd 212) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 212 ∧ 212 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_213 (ho : Odd 213) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 213 ∧ 213 ∣ a * (2 * b + a) :=
  ⟨138, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (ho : Odd 214) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 214 ∧ 214 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_215 (ho : Odd 215) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 215 ∧ 215 ∣ a * (2 * b + a) :=
  ⟨43, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 216 ∧ 216 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_217 (ho : Odd 217) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 217 ∧ 217 ∣ a * (2 * b + a) :=
  ⟨124, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 218 ∧ 218 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_219 (ho : Odd 219) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 219 ∧ 219 ∣ a * (2 * b + a) :=
  ⟨73, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 220 ∧ 220 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_221 (ho : Odd 221) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 221 ∧ 221 ∣ a * (2 * b + a) :=
  ⟨13, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 222 ∧ 222 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_223 (ho : Odd 223) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 223 ∧ 223 ∣ a * (2 * b + a) :=
  ⟨219, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (ho : Odd 224) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 224 ∧ 224 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_225 (ho : Odd 225) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 225 ∧ 225 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 226 ∧ 226 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_227 (ho : Odd 227) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 227 ∧ 227 ∣ a * (2 * b + a) :=
  ⟨221, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (ho : Odd 228) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 228 ∧ 228 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_229 (ho : Odd 229) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 229 ∧ 229 ∣ a * (2 * b + a) :=
  ⟨227, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (ho : Odd 230) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 230 ∧ 230 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_231 (ho : Odd 231) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 231 ∧ 231 ∣ a * (2 * b + a) :=
  ⟨154, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 232 ∧ 232 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_233 (ho : Odd 233) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 233 ∧ 233 ∣ a * (2 * b + a) :=
  ⟨229, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (ho : Odd 234) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 234 ∧ 234 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_235 (ho : Odd 235) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 235 ∧ 235 ∣ a * (2 * b + a) :=
  ⟨188, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (ho : Odd 236) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 236 ∧ 236 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_237 (ho : Odd 237) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 237 ∧ 237 ∣ a * (2 * b + a) :=
  ⟨69, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 238 ∧ 238 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_239 (ho : Odd 239) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 239 ∧ 239 ∣ a * (2 * b + a) :=
  ⟨227, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (ho : Odd 240) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 240 ∧ 240 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_241 (ho : Odd 241) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 241 ∧ 241 ∣ a * (2 * b + a) :=
  ⟨237, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (ho : Odd 242) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 242 ∧ 242 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_243 (ho : Odd 243) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 243 ∧ 243 ∣ a * (2 * b + a) :=
  ⟨75, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 244 ∧ 244 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_245 (ho : Odd 245) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 245 ∧ 245 ∣ a * (2 * b + a) :=
  ⟨98, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 246 ∧ 246 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_247 (ho : Odd 247) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 247 ∧ 247 ∣ a * (2 * b + a) :=
  ⟨243, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 248 ∧ 248 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_249 (ho : Odd 249) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 249 ∧ 249 ∣ a * (2 * b + a) :=
  ⟨237, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (ho : Odd 250) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 250 ∧ 250 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_251 (ho : Odd 251) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 251 ∧ 251 ∣ a * (2 * b + a) :=
  ⟨247, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (ho : Odd 252) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 252 ∧ 252 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_253 (ho : Odd 253) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 253 ∧ 253 ∣ a * (2 * b + a) :=
  ⟨88, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 254 ∧ 254 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_255 (ho : Odd 255) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 255 ∧ 255 ∣ a * (2 * b + a) :=
  ⟨85, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (ho : Odd 256) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 256 ∧ 256 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_257 (ho : Odd 257) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 257 ∧ 257 ∣ a * (2 * b + a) :=
  ⟨251, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (ho : Odd 258) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 258 ∧ 258 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_259 (ho : Odd 259) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 259 ∧ 259 ∣ a * (2 * b + a) :=
  ⟨35, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (ho : Odd 260) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 260 ∧ 260 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_261 (ho : Odd 261) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 261 ∧ 261 ∣ a * (2 * b + a) :=
  ⟨232, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (ho : Odd 262) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 262 ∧ 262 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_263 (ho : Odd 263) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 263 ∧ 263 ∣ a * (2 * b + a) :=
  ⟨259, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (ho : Odd 264) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 264 ∧ 264 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_265 (ho : Odd 265) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 265 ∧ 265 ∣ a * (2 * b + a) :=
  ⟨53, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 266 ∧ 266 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_267 (ho : Odd 267) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 267 ∧ 267 ∣ a * (2 * b + a) :=
  ⟨178, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (ho : Odd 268) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 268 ∧ 268 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_269 (ho : Odd 269) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 269 ∧ 269 ∣ a * (2 * b + a) :=
  ⟨253, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (ho : Odd 270) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 270 ∧ 270 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_271 (ho : Odd 271) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 271 ∧ 271 ∣ a * (2 * b + a) :=
  ⟨269, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (ho : Odd 272) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 272 ∧ 272 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_273 (ho : Odd 273) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 273 ∧ 273 ∣ a * (2 * b + a) :=
  ⟨154, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 274 ∧ 274 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_275 (ho : Odd 275) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 275 ∧ 275 ∣ a * (2 * b + a) :=
  ⟨271, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 276 ∧ 276 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_277 (ho : Odd 277) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 277 ∧ 277 ∣ a * (2 * b + a) :=
  ⟨231, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (ho : Odd 278) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 278 ∧ 278 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_279 (ho : Odd 279) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 279 ∧ 279 ∣ a * (2 * b + a) :=
  ⟨124, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 280 ∧ 280 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_281 (ho : Odd 281) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 281 ∧ 281 ∣ a * (2 * b + a) :=
  ⟨275, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (ho : Odd 282) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 282 ∧ 282 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_283 (ho : Odd 283) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 283 ∧ 283 ∣ a * (2 * b + a) :=
  ⟨279, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (ho : Odd 284) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 284 ∧ 284 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_285 (ho : Odd 285) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 285 ∧ 285 ∣ a * (2 * b + a) :=
  ⟨55, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 286 ∧ 286 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_287 (ho : Odd 287) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 287 ∧ 287 ∣ a * (2 * b + a) :=
  ⟨82, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 288 ∧ 288 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_289 (ho : Odd 289) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 289 ∧ 289 ∣ a * (2 * b + a) :=
  ⟨287, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 290 ∧ 290 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_291 (ho : Odd 291) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 291 ∧ 291 ∣ a * (2 * b + a) :=
  ⟨97, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 292 ∧ 292 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_293 (ho : Odd 293) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 293 ∧ 293 ∣ a * (2 * b + a) :=
  ⟨283, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (ho : Odd 294) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 294 ∧ 294 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_295 (ho : Odd 295) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 295 ∧ 295 ∣ a * (2 * b + a) :=
  ⟨118, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 296 ∧ 296 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_297 (ho : Odd 297) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 297 ∧ 297 ∣ a * (2 * b + a) :=
  ⟨295, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 298 ∧ 298 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_299 (ho : Odd 299) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 299 ∧ 299 ∣ a * (2 * b + a) :=
  ⟨115, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 300 ∧ 300 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_301 (ho : Odd 301) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 301 ∧ 301 ∣ a * (2 * b + a) :=
  ⟨215, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 302 ∧ 302 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_303 (ho : Odd 303) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 303 ∧ 303 ∣ a * (2 * b + a) :=
  ⟨198, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 304 ∧ 304 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_305 (ho : Odd 305) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 305 ∧ 305 ∣ a * (2 * b + a) :=
  ⟨61, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 306 ∧ 306 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_307 (ho : Odd 307) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 307 ∧ 307 ∣ a * (2 * b + a) :=
  ⟨305, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 308 ∧ 308 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_309 (ho : Odd 309) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 309 ∧ 309 ∣ a * (2 * b + a) :=
  ⟨307, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 310 ∧ 310 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_311 (ho : Odd 311) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 311 ∧ 311 ∣ a * (2 * b + a) :=
  ⟨307, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 312 ∧ 312 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_313 (ho : Odd 313) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 313 ∧ 313 ∣ a * (2 * b + a) :=
  ⟨303, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 314 ∧ 314 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_315 (ho : Odd 315) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 315 ∧ 315 ∣ a * (2 * b + a) :=
  ⟨133, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 316 ∧ 316 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_317 (ho : Odd 317) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 317 ∧ 317 ∣ a * (2 * b + a) :=
  ⟨313, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 318 ∧ 318 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_319 (ho : Odd 319) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 319 ∧ 319 ∣ a * (2 * b + a) :=
  ⟨286, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 320 ∧ 320 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_321 (ho : Odd 321) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 321 ∧ 321 ∣ a * (2 * b + a) :=
  ⟨214, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 322 ∧ 322 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_323 (ho : Odd 323) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 323 ∧ 323 ∣ a * (2 * b + a) :=
  ⟨17, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 324 ∧ 324 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_325 (ho : Odd 325) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 325 ∧ 325 ∣ a * (2 * b + a) :=
  ⟨50, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 326 ∧ 326 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_327 (ho : Odd 327) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 327 ∧ 327 ∣ a * (2 * b + a) :=
  ⟨325, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 328 ∧ 328 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_329 (ho : Odd 329) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 329 ∧ 329 ∣ a * (2 * b + a) :=
  ⟨47, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 330 ∧ 330 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_331 (ho : Odd 331) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 331 ∧ 331 ∣ a * (2 * b + a) :=
  ⟨329, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 332 ∧ 332 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_333 (ho : Odd 333) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 333 ∧ 333 ∣ a * (2 * b + a) :=
  ⟨259, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 334 ∧ 334 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_335 (ho : Odd 335) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 335 ∧ 335 ∣ a * (2 * b + a) :=
  ⟨195, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 336 ∧ 336 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_337 (ho : Odd 337) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 337 ∧ 337 ∣ a * (2 * b + a) :=
  ⟨335, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 338 ∧ 338 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_339 (ho : Odd 339) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 339 ∧ 339 ∣ a * (2 * b + a) :=
  ⟨337, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 340 ∧ 340 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_341 (ho : Odd 341) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 341 ∧ 341 ∣ a * (2 * b + a) :=
  ⟨308, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 342 ∧ 342 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_343 (ho : Odd 343) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 343 ∧ 343 ∣ a * (2 * b + a) :=
  ⟨339, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 344 ∧ 344 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_345 (ho : Odd 345) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 345 ∧ 345 ∣ a * (2 * b + a) :=
  ⟨115, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 346 ∧ 346 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_347 (ho : Odd 347) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 347 ∧ 347 ∣ a * (2 * b + a) :=
  ⟨343, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 348 ∧ 348 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_349 (ho : Odd 349) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 349 ∧ 349 ∣ a * (2 * b + a) :=
  ⟨333, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 350 ∧ 350 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_block_27_46 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 46) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_41 ho
  · exact exists_42 ho
  · exact exists_43 ho
  · exact exists_44 ho
  · exact exists_45 ho
  · exact exists_46 ho
private theorem exists_block_47_66 (m : ℕ) (hlo : 47 ≤ m) (hhi : m ≤ 66) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_61 ho
  · exact exists_62 ho
  · exact exists_63 ho
  · exact exists_64 ho
  · exact exists_65 ho
  · exact exists_66 ho
private theorem exists_block_67_86 (m : ℕ) (hlo : 67 ≤ m) (hhi : m ≤ 86) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_81 ho
  · exact exists_82 ho
  · exact exists_83 ho
  · exact exists_84 ho
  · exact exists_85 ho
  · exact exists_86 ho
private theorem exists_block_87_106 (m : ℕ) (hlo : 87 ≤ m) (hhi : m ≤ 106) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_101 ho
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
  · exact exists_106 ho
private theorem exists_block_107_126 (m : ℕ) (hlo : 107 ≤ m) (hhi : m ≤ 126) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_121 ho
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
  · exact exists_126 ho
private theorem exists_block_127_146 (m : ℕ) (hlo : 127 ≤ m) (hhi : m ≤ 146) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_141 ho
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
private theorem exists_block_147_166 (m : ℕ) (hlo : 147 ≤ m) (hhi : m ≤ 166) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_161 ho
  · exact exists_162 ho
  · exact exists_163 ho
  · exact exists_164 ho
  · exact exists_165 ho
  · exact exists_166 ho
private theorem exists_block_167_186 (m : ℕ) (hlo : 167 ≤ m) (hhi : m ≤ 186) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_167 ho
  · exact exists_168 ho
  · exact exists_169 ho
  · exact exists_170 ho
  · exact exists_171 ho
  · exact exists_172 ho
  · exact exists_173 ho
  · exact exists_174 ho
  · exact exists_175 ho
  · exact exists_176 ho
  · exact exists_177 ho
  · exact exists_178 ho
  · exact exists_179 ho
  · exact exists_180 ho
  · exact exists_181 ho
  · exact exists_182 ho
  · exact exists_183 ho
  · exact exists_184 ho
  · exact exists_185 ho
  · exact exists_186 ho
private theorem exists_block_187_206 (m : ℕ) (hlo : 187 ≤ m) (hhi : m ≤ 206) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_187 ho
  · exact exists_188 ho
  · exact exists_189 ho
  · exact exists_190 ho
  · exact exists_191 ho
  · exact exists_192 ho
  · exact exists_193 ho
  · exact exists_194 ho
  · exact exists_195 ho
  · exact exists_196 ho
  · exact exists_197 ho
  · exact exists_198 ho
  · exact exists_199 ho
  · exact exists_200 ho
  · exact exists_201 ho
  · exact exists_202 ho
  · exact exists_203 ho
  · exact exists_204 ho
  · exact exists_205 ho
  · exact exists_206 ho
private theorem exists_block_207_226 (m : ℕ) (hlo : 207 ≤ m) (hhi : m ≤ 226) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_207 ho
  · exact exists_208 ho
  · exact exists_209 ho
  · exact exists_210 ho
  · exact exists_211 ho
  · exact exists_212 ho
  · exact exists_213 ho
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
private theorem exists_block_227_246 (m : ℕ) (hlo : 227 ≤ m) (hhi : m ≤ 246) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
private theorem exists_block_247_266 (m : ℕ) (hlo : 247 ≤ m) (hhi : m ≤ 266) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho
  · exact exists_251 ho
  · exact exists_252 ho
  · exact exists_253 ho
  · exact exists_254 ho
  · exact exists_255 ho
  · exact exists_256 ho
  · exact exists_257 ho
  · exact exists_258 ho
  · exact exists_259 ho
  · exact exists_260 ho
  · exact exists_261 ho
  · exact exists_262 ho
  · exact exists_263 ho
  · exact exists_264 ho
  · exact exists_265 ho
  · exact exists_266 ho
private theorem exists_block_267_286 (m : ℕ) (hlo : 267 ≤ m) (hhi : m ≤ 286) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_267 ho
  · exact exists_268 ho
  · exact exists_269 ho
  · exact exists_270 ho
  · exact exists_271 ho
  · exact exists_272 ho
  · exact exists_273 ho
  · exact exists_274 ho
  · exact exists_275 ho
  · exact exists_276 ho
  · exact exists_277 ho
  · exact exists_278 ho
  · exact exists_279 ho
  · exact exists_280 ho
  · exact exists_281 ho
  · exact exists_282 ho
  · exact exists_283 ho
  · exact exists_284 ho
  · exact exists_285 ho
  · exact exists_286 ho
private theorem exists_block_287_306 (m : ℕ) (hlo : 287 ≤ m) (hhi : m ≤ 306) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_287 ho
  · exact exists_288 ho
  · exact exists_289 ho
  · exact exists_290 ho
  · exact exists_291 ho
  · exact exists_292 ho
  · exact exists_293 ho
  · exact exists_294 ho
  · exact exists_295 ho
  · exact exists_296 ho
  · exact exists_297 ho
  · exact exists_298 ho
  · exact exists_299 ho
  · exact exists_300 ho
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
private theorem exists_block_307_326 (m : ℕ) (hlo : 307 ≤ m) (hhi : m ≤ 326) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
private theorem exists_block_327_346 (m : ℕ) (hlo : 327 ≤ m) (hhi : m ≤ 346) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
private theorem exists_block_347_350 (m : ℕ) (hlo : 347 ≤ m) (hhi : m ≤ 350) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho

private theorem exists_of_range (m : ℕ) (hlo : 27 ≤ m) (hN : m ≤ 350) (ho : Odd m) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  rcases Nat.lt_or_ge m 47 with h47 | h47
  · exact exists_block_27_46 m hlo (Nat.lt_succ_iff.mp h47) ho
  rcases Nat.lt_or_ge m 67 with h67 | h67
  · exact exists_block_47_66 m h47 (Nat.lt_succ_iff.mp h67) ho
  rcases Nat.lt_or_ge m 87 with h87 | h87
  · exact exists_block_67_86 m h67 (Nat.lt_succ_iff.mp h87) ho
  rcases Nat.lt_or_ge m 107 with h107 | h107
  · exact exists_block_87_106 m h87 (Nat.lt_succ_iff.mp h107) ho
  rcases Nat.lt_or_ge m 127 with h127 | h127
  · exact exists_block_107_126 m h107 (Nat.lt_succ_iff.mp h127) ho
  rcases Nat.lt_or_ge m 147 with h147 | h147
  · exact exists_block_127_146 m h127 (Nat.lt_succ_iff.mp h147) ho
  rcases Nat.lt_or_ge m 167 with h167 | h167
  · exact exists_block_147_166 m h147 (Nat.lt_succ_iff.mp h167) ho
  rcases Nat.lt_or_ge m 187 with h187 | h187
  · exact exists_block_167_186 m h167 (Nat.lt_succ_iff.mp h187) ho
  rcases Nat.lt_or_ge m 207 with h207 | h207
  · exact exists_block_187_206 m h187 (Nat.lt_succ_iff.mp h207) ho
  rcases Nat.lt_or_ge m 227 with h227 | h227
  · exact exists_block_207_226 m h207 (Nat.lt_succ_iff.mp h227) ho
  rcases Nat.lt_or_ge m 247 with h247 | h247
  · exact exists_block_227_246 m h227 (Nat.lt_succ_iff.mp h247) ho
  rcases Nat.lt_or_ge m 267 with h267 | h267
  · exact exists_block_247_266 m h247 (Nat.lt_succ_iff.mp h267) ho
  rcases Nat.lt_or_ge m 287 with h287 | h287
  · exact exists_block_267_286 m h267 (Nat.lt_succ_iff.mp h287) ho
  rcases Nat.lt_or_ge m 307 with h307 | h307
  · exact exists_block_287_306 m h287 (Nat.lt_succ_iff.mp h307) ho
  rcases Nat.lt_or_ge m 327 with h327 | h327
  · exact exists_block_307_326 m h307 (Nat.lt_succ_iff.mp h327) ho
  rcases Nat.lt_or_ge m 347 with h347 | h347
  · exact exists_block_327_346 m h327 (Nat.lt_succ_iff.mp h347) ho
  exact exists_block_347_350 m h347 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 25 < m → m ≤ 350 → Odd m → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a)

def H2 : Prop :=
  ∀ m : ℕ, 350 < m → Odd m → (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi ho
  exact exists_of_range m (by rcases ho with ⟨k, hk⟩; omega) hhi ho

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3.H2 := by
  intro h1 h2 m hlo ho hp
  rcases Nat.lt_or_ge 350 m with h | h
  · exact h2 m h ho hp
  · exact h1 m hlo h ho

end OMA.R_oeis_a387947_R3_H2_R1
