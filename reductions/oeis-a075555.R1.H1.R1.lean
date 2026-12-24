import OMAReductions.R_oeis_a075555_R1
import Mathlib

/-
  Explicit witnesses for even non-squares n ≤ 300 of H1 of oeis-a075555.R1.
  The leftover is the same statement for even non-squares n > 300.
-/

namespace OMA.R_oeis_a075555_R1_H1_R1

private theorem exists_0 (he : Even 0) (hnsq : ¬ ∃ m : ℕ, 0 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 0 = r ^ 2 :=
  absurd ⟨0, by norm_num⟩ hnsq
private theorem exists_1 (he : Even 1) (hnsq : ¬ ∃ m : ℕ, 1 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 1 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_2 (he : Even 2) (hnsq : ¬ ∃ m : ℕ, 2 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 2 = r ^ 2 :=
  ⟨2, 2, by norm_num, by norm_num⟩
private theorem exists_3 (he : Even 3) (hnsq : ¬ ∃ m : ℕ, 3 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 3 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_4 (he : Even 4) (hnsq : ¬ ∃ m : ℕ, 4 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 4 = r ^ 2 :=
  absurd ⟨2, by norm_num⟩ hnsq
private theorem exists_5 (he : Even 5) (hnsq : ¬ ∃ m : ℕ, 5 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 5 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_6 (he : Even 6) (hnsq : ¬ ∃ m : ℕ, 6 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 6 = r ^ 2 :=
  ⟨3, 3, by norm_num, by norm_num⟩
private theorem exists_7 (he : Even 7) (hnsq : ¬ ∃ m : ℕ, 7 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 7 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_8 (he : Even 8) (hnsq : ¬ ∃ m : ℕ, 8 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 8 = r ^ 2 :=
  ⟨17, 5, by norm_num, by norm_num⟩
private theorem exists_9 (he : Even 9) (hnsq : ¬ ∃ m : ℕ, 9 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 9 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_10 (he : Even 10) (hnsq : ¬ ∃ m : ℕ, 10 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 10 = r ^ 2 :=
  ⟨71, 9, by norm_num, by norm_num⟩
private theorem exists_11 (he : Even 11) (hnsq : ¬ ∃ m : ℕ, 11 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 11 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_12 (he : Even 12) (hnsq : ¬ ∃ m : ℕ, 12 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 12 = r ^ 2 :=
  ⟨13, 5, by norm_num, by norm_num⟩
private theorem exists_13 (he : Even 13) (hnsq : ¬ ∃ m : ℕ, 13 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 13 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_14 (he : Even 14) (hnsq : ¬ ∃ m : ℕ, 14 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 14 = r ^ 2 :=
  ⟨2, 4, by norm_num, by norm_num⟩
private theorem exists_15 (he : Even 15) (hnsq : ¬ ∃ m : ℕ, 15 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 15 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_16 (he : Even 16) (hnsq : ¬ ∃ m : ℕ, 16 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 16 = r ^ 2 :=
  absurd ⟨4, by norm_num⟩ hnsq
private theorem exists_17 (he : Even 17) (hnsq : ¬ ∃ m : ℕ, 17 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 17 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_18 (he : Even 18) (hnsq : ¬ ∃ m : ℕ, 18 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 18 = r ^ 2 :=
  ⟨7, 5, by norm_num, by norm_num⟩
private theorem exists_19 (he : Even 19) (hnsq : ¬ ∃ m : ℕ, 19 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 19 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_20 (he : Even 20) (hnsq : ¬ ∃ m : ℕ, 20 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 20 = r ^ 2 :=
  ⟨5, 5, by norm_num, by norm_num⟩
private theorem exists_21 (he : Even 21) (hnsq : ¬ ∃ m : ℕ, 21 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 21 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_22 (he : Even 22) (hnsq : ¬ ∃ m : ℕ, 22 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 22 = r ^ 2 :=
  ⟨3, 5, by norm_num, by norm_num⟩
private theorem exists_23 (he : Even 23) (hnsq : ¬ ∃ m : ℕ, 23 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 23 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_24 (he : Even 24) (hnsq : ¬ ∃ m : ℕ, 24 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 24 = r ^ 2 :=
  ⟨97, 11, by norm_num, by norm_num⟩
private theorem exists_25 (he : Even 25) (hnsq : ¬ ∃ m : ℕ, 25 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 25 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_26 (he : Even 26) (hnsq : ¬ ∃ m : ℕ, 26 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 26 = r ^ 2 :=
  ⟨23, 7, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) (hnsq : ¬ ∃ m : ℕ, 27 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 27 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_28 (he : Even 28) (hnsq : ¬ ∃ m : ℕ, 28 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 28 = r ^ 2 :=
  ⟨53, 9, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) (hnsq : ¬ ∃ m : ℕ, 29 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 29 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_30 (he : Even 30) (hnsq : ¬ ∃ m : ℕ, 30 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 30 = r ^ 2 :=
  ⟨19, 7, by norm_num, by norm_num⟩
private theorem exists_31 (he : Even 31) (hnsq : ¬ ∃ m : ℕ, 31 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 31 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_32 (he : Even 32) (hnsq : ¬ ∃ m : ℕ, 32 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 32 = r ^ 2 :=
  ⟨17, 7, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) (hnsq : ¬ ∃ m : ℕ, 33 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 33 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_34 (he : Even 34) (hnsq : ¬ ∃ m : ℕ, 34 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 34 = r ^ 2 :=
  ⟨2, 6, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) (hnsq : ¬ ∃ m : ℕ, 35 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 35 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_36 (he : Even 36) (hnsq : ¬ ∃ m : ℕ, 36 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 36 = r ^ 2 :=
  absurd ⟨6, by norm_num⟩ hnsq
private theorem exists_37 (he : Even 37) (hnsq : ¬ ∃ m : ℕ, 37 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 37 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_38 (he : Even 38) (hnsq : ¬ ∃ m : ℕ, 38 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 38 = r ^ 2 :=
  ⟨11, 7, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) (hnsq : ¬ ∃ m : ℕ, 39 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 39 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_40 (he : Even 40) (hnsq : ¬ ∃ m : ℕ, 40 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 40 = r ^ 2 :=
  ⟨41, 9, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) (hnsq : ¬ ∃ m : ℕ, 41 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 41 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_42 (he : Even 42) (hnsq : ¬ ∃ m : ℕ, 42 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 42 = r ^ 2 :=
  ⟨7, 7, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) (hnsq : ¬ ∃ m : ℕ, 43 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 43 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_44 (he : Even 44) (hnsq : ¬ ∃ m : ℕ, 44 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 44 = r ^ 2 :=
  ⟨5, 7, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) (hnsq : ¬ ∃ m : ℕ, 45 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 45 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_46 (he : Even 46) (hnsq : ¬ ∃ m : ℕ, 46 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 46 = r ^ 2 :=
  ⟨3, 7, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) (hnsq : ¬ ∃ m : ℕ, 47 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 47 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_48 (he : Even 48) (hnsq : ¬ ∃ m : ℕ, 48 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 48 = r ^ 2 :=
  ⟨73, 11, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) (hnsq : ¬ ∃ m : ℕ, 49 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 49 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_50 (he : Even 50) (hnsq : ¬ ∃ m : ℕ, 50 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 50 = r ^ 2 :=
  ⟨31, 9, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) (hnsq : ¬ ∃ m : ℕ, 51 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 51 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_52 (he : Even 52) (hnsq : ¬ ∃ m : ℕ, 52 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 52 = r ^ 2 :=
  ⟨29, 9, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) (hnsq : ¬ ∃ m : ℕ, 53 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 53 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_54 (he : Even 54) (hnsq : ¬ ∃ m : ℕ, 54 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 54 = r ^ 2 :=
  ⟨67, 11, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) (hnsq : ¬ ∃ m : ℕ, 55 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 55 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_56 (he : Even 56) (hnsq : ¬ ∃ m : ℕ, 56 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 56 = r ^ 2 :=
  ⟨113, 13, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) (hnsq : ¬ ∃ m : ℕ, 57 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 57 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_58 (he : Even 58) (hnsq : ¬ ∃ m : ℕ, 58 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 58 = r ^ 2 :=
  ⟨23, 9, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) (hnsq : ¬ ∃ m : ℕ, 59 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 59 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_60 (he : Even 60) (hnsq : ¬ ∃ m : ℕ, 60 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 60 = r ^ 2 :=
  ⟨61, 11, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) (hnsq : ¬ ∃ m : ℕ, 61 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 61 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_62 (he : Even 62) (hnsq : ¬ ∃ m : ℕ, 62 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 62 = r ^ 2 :=
  ⟨2, 8, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) (hnsq : ¬ ∃ m : ℕ, 63 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 63 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_64 (he : Even 64) (hnsq : ¬ ∃ m : ℕ, 64 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 64 = r ^ 2 :=
  absurd ⟨8, by norm_num⟩ hnsq
private theorem exists_65 (he : Even 65) (hnsq : ¬ ∃ m : ℕ, 65 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 65 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_66 (he : Even 66) (hnsq : ¬ ∃ m : ℕ, 66 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 66 = r ^ 2 :=
  ⟨103, 13, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) (hnsq : ¬ ∃ m : ℕ, 67 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 67 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_68 (he : Even 68) (hnsq : ¬ ∃ m : ℕ, 68 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 68 = r ^ 2 :=
  ⟨13, 9, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) (hnsq : ¬ ∃ m : ℕ, 69 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 69 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_70 (he : Even 70) (hnsq : ¬ ∃ m : ℕ, 70 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 70 = r ^ 2 :=
  ⟨11, 9, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) (hnsq : ¬ ∃ m : ℕ, 71 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 71 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_72 (he : Even 72) (hnsq : ¬ ∃ m : ℕ, 72 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 72 = r ^ 2 :=
  ⟨97, 13, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) (hnsq : ¬ ∃ m : ℕ, 73 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 73 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_74 (he : Even 74) (hnsq : ¬ ∃ m : ℕ, 74 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 74 = r ^ 2 :=
  ⟨7, 9, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) (hnsq : ¬ ∃ m : ℕ, 75 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 75 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_76 (he : Even 76) (hnsq : ¬ ∃ m : ℕ, 76 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 76 = r ^ 2 :=
  ⟨5, 9, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) (hnsq : ¬ ∃ m : ℕ, 77 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 77 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_78 (he : Even 78) (hnsq : ¬ ∃ m : ℕ, 78 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 78 = r ^ 2 :=
  ⟨3, 9, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) (hnsq : ¬ ∃ m : ℕ, 79 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 79 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_80 (he : Even 80) (hnsq : ¬ ∃ m : ℕ, 80 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 80 = r ^ 2 :=
  ⟨41, 11, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) (hnsq : ¬ ∃ m : ℕ, 81 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 81 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_82 (he : Even 82) (hnsq : ¬ ∃ m : ℕ, 82 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 82 = r ^ 2 :=
  ⟨359, 21, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) (hnsq : ¬ ∃ m : ℕ, 83 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 83 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_84 (he : Even 84) (hnsq : ¬ ∃ m : ℕ, 84 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 84 = r ^ 2 :=
  ⟨37, 11, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) (hnsq : ¬ ∃ m : ℕ, 85 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 85 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_86 (he : Even 86) (hnsq : ¬ ∃ m : ℕ, 86 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 86 = r ^ 2 :=
  ⟨83, 13, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) (hnsq : ¬ ∃ m : ℕ, 87 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 87 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_88 (he : Even 88) (hnsq : ¬ ∃ m : ℕ, 88 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 88 = r ^ 2 :=
  ⟨137, 15, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) (hnsq : ¬ ∃ m : ℕ, 89 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 89 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_90 (he : Even 90) (hnsq : ¬ ∃ m : ℕ, 90 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 90 = r ^ 2 :=
  ⟨31, 11, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) (hnsq : ¬ ∃ m : ℕ, 91 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 91 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_92 (he : Even 92) (hnsq : ¬ ∃ m : ℕ, 92 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 92 = r ^ 2 :=
  ⟨29, 11, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) (hnsq : ¬ ∃ m : ℕ, 93 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 93 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_94 (he : Even 94) (hnsq : ¬ ∃ m : ℕ, 94 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 94 = r ^ 2 :=
  ⟨131, 15, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) (hnsq : ¬ ∃ m : ℕ, 95 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 95 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_96 (he : Even 96) (hnsq : ¬ ∃ m : ℕ, 96 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 96 = r ^ 2 :=
  ⟨73, 13, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) (hnsq : ¬ ∃ m : ℕ, 97 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 97 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_98 (he : Even 98) (hnsq : ¬ ∃ m : ℕ, 98 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 98 = r ^ 2 :=
  ⟨2, 10, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) (hnsq : ¬ ∃ m : ℕ, 99 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 99 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_100 (he : Even 100) (hnsq : ¬ ∃ m : ℕ, 100 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 100 = r ^ 2 :=
  absurd ⟨10, by norm_num⟩ hnsq
private theorem exists_101 (he : Even 101) (hnsq : ¬ ∃ m : ℕ, 101 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 101 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_102 (he : Even 102) (hnsq : ¬ ∃ m : ℕ, 102 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 102 = r ^ 2 :=
  ⟨19, 11, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) (hnsq : ¬ ∃ m : ℕ, 103 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 103 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_104 (he : Even 104) (hnsq : ¬ ∃ m : ℕ, 104 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 104 = r ^ 2 :=
  ⟨17, 11, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) (hnsq : ¬ ∃ m : ℕ, 105 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 105 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_106 (he : Even 106) (hnsq : ¬ ∃ m : ℕ, 106 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 106 = r ^ 2 :=
  ⟨983, 33, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) (hnsq : ¬ ∃ m : ℕ, 107 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 107 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_108 (he : Even 108) (hnsq : ¬ ∃ m : ℕ, 108 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 108 = r ^ 2 :=
  ⟨13, 11, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) (hnsq : ¬ ∃ m : ℕ, 109 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 109 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_110 (he : Even 110) (hnsq : ¬ ∃ m : ℕ, 110 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 110 = r ^ 2 :=
  ⟨11, 11, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) (hnsq : ¬ ∃ m : ℕ, 111 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 111 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_112 (he : Even 112) (hnsq : ¬ ∃ m : ℕ, 112 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 112 = r ^ 2 :=
  ⟨113, 15, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) (hnsq : ¬ ∃ m : ℕ, 113 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 113 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_114 (he : Even 114) (hnsq : ¬ ∃ m : ℕ, 114 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 114 = r ^ 2 :=
  ⟨7, 11, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) (hnsq : ¬ ∃ m : ℕ, 115 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 115 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_116 (he : Even 116) (hnsq : ¬ ∃ m : ℕ, 116 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 116 = r ^ 2 :=
  ⟨5, 11, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) (hnsq : ¬ ∃ m : ℕ, 117 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 117 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_118 (he : Even 118) (hnsq : ¬ ∃ m : ℕ, 118 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 118 = r ^ 2 :=
  ⟨3, 11, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) (hnsq : ¬ ∃ m : ℕ, 119 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 119 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_120 (he : Even 120) (hnsq : ¬ ∃ m : ℕ, 120 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 120 = r ^ 2 :=
  ⟨241, 19, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) (hnsq : ¬ ∃ m : ℕ, 121 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 121 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_122 (he : Even 122) (hnsq : ¬ ∃ m : ℕ, 122 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 122 = r ^ 2 :=
  ⟨47, 13, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) (hnsq : ¬ ∃ m : ℕ, 123 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 123 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_124 (he : Even 124) (hnsq : ¬ ∃ m : ℕ, 124 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 124 = r ^ 2 :=
  ⟨101, 15, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) (hnsq : ¬ ∃ m : ℕ, 125 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 125 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_126 (he : Even 126) (hnsq : ¬ ∃ m : ℕ, 126 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 126 = r ^ 2 :=
  ⟨43, 13, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) (hnsq : ¬ ∃ m : ℕ, 127 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 127 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_128 (he : Even 128) (hnsq : ¬ ∃ m : ℕ, 128 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 128 = r ^ 2 :=
  ⟨41, 13, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) (hnsq : ¬ ∃ m : ℕ, 129 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 129 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_130 (he : Even 130) (hnsq : ¬ ∃ m : ℕ, 130 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 130 = r ^ 2 :=
  ⟨311, 21, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) (hnsq : ¬ ∃ m : ℕ, 131 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 131 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_132 (he : Even 132) (hnsq : ¬ ∃ m : ℕ, 132 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 132 = r ^ 2 :=
  ⟨37, 13, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) (hnsq : ¬ ∃ m : ℕ, 133 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 133 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_134 (he : Even 134) (hnsq : ¬ ∃ m : ℕ, 134 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 134 = r ^ 2 :=
  ⟨227, 19, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) (hnsq : ¬ ∃ m : ℕ, 135 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 135 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_136 (he : Even 136) (hnsq : ¬ ∃ m : ℕ, 136 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 136 = r ^ 2 :=
  ⟨89, 15, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) (hnsq : ¬ ∃ m : ℕ, 137 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 137 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_138 (he : Even 138) (hnsq : ¬ ∃ m : ℕ, 138 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 138 = r ^ 2 :=
  ⟨31, 13, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) (hnsq : ¬ ∃ m : ℕ, 139 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 139 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_140 (he : Even 140) (hnsq : ¬ ∃ m : ℕ, 140 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 140 = r ^ 2 :=
  ⟨29, 13, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) (hnsq : ¬ ∃ m : ℕ, 141 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 141 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_142 (he : Even 142) (hnsq : ¬ ∃ m : ℕ, 142 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 142 = r ^ 2 :=
  ⟨2, 12, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) (hnsq : ¬ ∃ m : ℕ, 143 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 143 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_144 (he : Even 144) (hnsq : ¬ ∃ m : ℕ, 144 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 144 = r ^ 2 :=
  absurd ⟨12, by norm_num⟩ hnsq
private theorem exists_145 (he : Even 145) (hnsq : ¬ ∃ m : ℕ, 145 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 145 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_146 (he : Even 146) (hnsq : ¬ ∃ m : ℕ, 146 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 146 = r ^ 2 :=
  ⟨23, 13, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) (hnsq : ¬ ∃ m : ℕ, 147 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 147 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_148 (he : Even 148) (hnsq : ¬ ∃ m : ℕ, 148 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 148 = r ^ 2 :=
  ⟨293, 21, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) (hnsq : ¬ ∃ m : ℕ, 149 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 149 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_150 (he : Even 150) (hnsq : ¬ ∃ m : ℕ, 150 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 150 = r ^ 2 :=
  ⟨19, 13, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) (hnsq : ¬ ∃ m : ℕ, 151 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 151 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_152 (he : Even 152) (hnsq : ¬ ∃ m : ℕ, 152 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 152 = r ^ 2 :=
  ⟨17, 13, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) (hnsq : ¬ ∃ m : ℕ, 153 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 153 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_154 (he : Even 154) (hnsq : ¬ ∃ m : ℕ, 154 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 154 = r ^ 2 :=
  ⟨71, 15, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) (hnsq : ¬ ∃ m : ℕ, 155 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 155 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_156 (he : Even 156) (hnsq : ¬ ∃ m : ℕ, 156 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 156 = r ^ 2 :=
  ⟨13, 13, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) (hnsq : ¬ ∃ m : ℕ, 157 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 157 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_158 (he : Even 158) (hnsq : ¬ ∃ m : ℕ, 158 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 158 = r ^ 2 :=
  ⟨11, 13, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) (hnsq : ¬ ∃ m : ℕ, 159 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 159 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_160 (he : Even 160) (hnsq : ¬ ∃ m : ℕ, 160 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 160 = r ^ 2 :=
  ⟨281, 21, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) (hnsq : ¬ ∃ m : ℕ, 161 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 161 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_162 (he : Even 162) (hnsq : ¬ ∃ m : ℕ, 162 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 162 = r ^ 2 :=
  ⟨7, 13, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) (hnsq : ¬ ∃ m : ℕ, 163 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 163 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_164 (he : Even 164) (hnsq : ¬ ∃ m : ℕ, 164 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 164 = r ^ 2 :=
  ⟨5, 13, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) (hnsq : ¬ ∃ m : ℕ, 165 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 165 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_166 (he : Even 166) (hnsq : ¬ ∃ m : ℕ, 166 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 166 = r ^ 2 :=
  ⟨3, 13, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) (hnsq : ¬ ∃ m : ℕ, 167 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 167 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_168 (he : Even 168) (hnsq : ¬ ∃ m : ℕ, 168 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 168 = r ^ 2 :=
  ⟨193, 19, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) (hnsq : ¬ ∃ m : ℕ, 169 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 169 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_170 (he : Even 170) (hnsq : ¬ ∃ m : ℕ, 170 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 170 = r ^ 2 :=
  ⟨191, 19, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) (hnsq : ¬ ∃ m : ℕ, 171 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 171 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_172 (he : Even 172) (hnsq : ¬ ∃ m : ℕ, 172 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 172 = r ^ 2 :=
  ⟨53, 15, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) (hnsq : ¬ ∃ m : ℕ, 173 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 173 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_174 (he : Even 174) (hnsq : ¬ ∃ m : ℕ, 174 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 174 = r ^ 2 :=
  ⟨787, 31, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) (hnsq : ¬ ∃ m : ℕ, 175 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 175 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_176 (he : Even 176) (hnsq : ¬ ∃ m : ℕ, 176 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 176 = r ^ 2 :=
  ⟨113, 17, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) (hnsq : ¬ ∃ m : ℕ, 177 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 177 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_178 (he : Even 178) (hnsq : ¬ ∃ m : ℕ, 178 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 178 = r ^ 2 :=
  ⟨47, 15, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) (hnsq : ¬ ∃ m : ℕ, 179 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 179 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_180 (he : Even 180) (hnsq : ¬ ∃ m : ℕ, 180 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 180 = r ^ 2 :=
  ⟨109, 17, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) (hnsq : ¬ ∃ m : ℕ, 181 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 181 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_182 (he : Even 182) (hnsq : ¬ ∃ m : ℕ, 182 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 182 = r ^ 2 :=
  ⟨43, 15, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) (hnsq : ¬ ∃ m : ℕ, 183 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 183 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_184 (he : Even 184) (hnsq : ¬ ∃ m : ℕ, 184 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 184 = r ^ 2 :=
  ⟨41, 15, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) (hnsq : ¬ ∃ m : ℕ, 185 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 185 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_186 (he : Even 186) (hnsq : ¬ ∃ m : ℕ, 186 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 186 = r ^ 2 :=
  ⟨103, 17, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) (hnsq : ¬ ∃ m : ℕ, 187 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 187 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_188 (he : Even 188) (hnsq : ¬ ∃ m : ℕ, 188 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 188 = r ^ 2 :=
  ⟨37, 15, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) (hnsq : ¬ ∃ m : ℕ, 189 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 189 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_190 (he : Even 190) (hnsq : ¬ ∃ m : ℕ, 190 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 190 = r ^ 2 :=
  ⟨251, 21, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) (hnsq : ¬ ∃ m : ℕ, 191 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 191 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_192 (he : Even 192) (hnsq : ¬ ∃ m : ℕ, 192 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 192 = r ^ 2 :=
  ⟨97, 17, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) (hnsq : ¬ ∃ m : ℕ, 193 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 193 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_194 (he : Even 194) (hnsq : ¬ ∃ m : ℕ, 194 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 194 = r ^ 2 :=
  ⟨2, 14, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) (hnsq : ¬ ∃ m : ℕ, 195 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 195 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_196 (he : Even 196) (hnsq : ¬ ∃ m : ℕ, 196 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 196 = r ^ 2 :=
  absurd ⟨14, by norm_num⟩ hnsq
private theorem exists_197 (he : Even 197) (hnsq : ¬ ∃ m : ℕ, 197 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 197 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_198 (he : Even 198) (hnsq : ¬ ∃ m : ℕ, 198 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 198 = r ^ 2 :=
  ⟨163, 19, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) (hnsq : ¬ ∃ m : ℕ, 199 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 199 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_200 (he : Even 200) (hnsq : ¬ ∃ m : ℕ, 200 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 200 = r ^ 2 :=
  ⟨89, 17, by norm_num, by norm_num⟩
private theorem exists_201 (he : Even 201) (hnsq : ¬ ∃ m : ℕ, 201 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 201 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_202 (he : Even 202) (hnsq : ¬ ∃ m : ℕ, 202 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 202 = r ^ 2 :=
  ⟨23, 15, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) (hnsq : ¬ ∃ m : ℕ, 203 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 203 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_204 (he : Even 204) (hnsq : ¬ ∃ m : ℕ, 204 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 204 = r ^ 2 :=
  ⟨157, 19, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) (hnsq : ¬ ∃ m : ℕ, 205 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 205 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_206 (he : Even 206) (hnsq : ¬ ∃ m : ℕ, 206 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 206 = r ^ 2 :=
  ⟨19, 15, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) (hnsq : ¬ ∃ m : ℕ, 207 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 207 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_208 (he : Even 208) (hnsq : ¬ ∃ m : ℕ, 208 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 208 = r ^ 2 :=
  ⟨17, 15, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) (hnsq : ¬ ∃ m : ℕ, 209 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 209 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_210 (he : Even 210) (hnsq : ¬ ∃ m : ℕ, 210 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 210 = r ^ 2 :=
  ⟨79, 17, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) (hnsq : ¬ ∃ m : ℕ, 211 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 211 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_212 (he : Even 212) (hnsq : ¬ ∃ m : ℕ, 212 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 212 = r ^ 2 :=
  ⟨13, 15, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) (hnsq : ¬ ∃ m : ℕ, 213 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 213 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_214 (he : Even 214) (hnsq : ¬ ∃ m : ℕ, 214 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 214 = r ^ 2 :=
  ⟨11, 15, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) (hnsq : ¬ ∃ m : ℕ, 215 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 215 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_216 (he : Even 216) (hnsq : ¬ ∃ m : ℕ, 216 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 216 = r ^ 2 :=
  ⟨73, 17, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) (hnsq : ¬ ∃ m : ℕ, 217 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 217 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_218 (he : Even 218) (hnsq : ¬ ∃ m : ℕ, 218 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 218 = r ^ 2 :=
  ⟨7, 15, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) (hnsq : ¬ ∃ m : ℕ, 219 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 219 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_220 (he : Even 220) (hnsq : ¬ ∃ m : ℕ, 220 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 220 = r ^ 2 :=
  ⟨5, 15, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) (hnsq : ¬ ∃ m : ℕ, 221 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 221 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_222 (he : Even 222) (hnsq : ¬ ∃ m : ℕ, 222 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 222 = r ^ 2 :=
  ⟨3, 15, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) (hnsq : ¬ ∃ m : ℕ, 223 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 223 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_224 (he : Even 224) (hnsq : ¬ ∃ m : ℕ, 224 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 224 = r ^ 2 :=
  ⟨137, 19, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) (hnsq : ¬ ∃ m : ℕ, 225 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 225 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_226 (he : Even 226) (hnsq : ¬ ∃ m : ℕ, 226 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 226 = r ^ 2 :=
  ⟨503, 27, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) (hnsq : ¬ ∃ m : ℕ, 227 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 227 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_228 (he : Even 228) (hnsq : ¬ ∃ m : ℕ, 228 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 228 = r ^ 2 :=
  ⟨61, 17, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) (hnsq : ¬ ∃ m : ℕ, 229 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 229 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_230 (he : Even 230) (hnsq : ¬ ∃ m : ℕ, 230 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 230 = r ^ 2 :=
  ⟨59, 17, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) (hnsq : ¬ ∃ m : ℕ, 231 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 231 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_232 (he : Even 232) (hnsq : ¬ ∃ m : ℕ, 232 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 232 = r ^ 2 :=
  ⟨857, 33, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) (hnsq : ¬ ∃ m : ℕ, 233 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 233 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_234 (he : Even 234) (hnsq : ¬ ∃ m : ℕ, 234 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 234 = r ^ 2 :=
  ⟨127, 19, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) (hnsq : ¬ ∃ m : ℕ, 235 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 235 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_236 (he : Even 236) (hnsq : ¬ ∃ m : ℕ, 236 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 236 = r ^ 2 :=
  ⟨53, 17, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) (hnsq : ¬ ∃ m : ℕ, 237 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 237 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_238 (he : Even 238) (hnsq : ¬ ∃ m : ℕ, 238 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 238 = r ^ 2 :=
  ⟨491, 27, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) (hnsq : ¬ ∃ m : ℕ, 239 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 239 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_240 (he : Even 240) (hnsq : ¬ ∃ m : ℕ, 240 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 240 = r ^ 2 :=
  ⟨601, 29, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) (hnsq : ¬ ∃ m : ℕ, 241 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 241 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_242 (he : Even 242) (hnsq : ¬ ∃ m : ℕ, 242 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 242 = r ^ 2 :=
  ⟨47, 17, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) (hnsq : ¬ ∃ m : ℕ, 243 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 243 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_244 (he : Even 244) (hnsq : ¬ ∃ m : ℕ, 244 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 244 = r ^ 2 :=
  ⟨197, 21, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) (hnsq : ¬ ∃ m : ℕ, 245 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 245 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_246 (he : Even 246) (hnsq : ¬ ∃ m : ℕ, 246 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 246 = r ^ 2 :=
  ⟨43, 17, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) (hnsq : ¬ ∃ m : ℕ, 247 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 247 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_248 (he : Even 248) (hnsq : ¬ ∃ m : ℕ, 248 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 248 = r ^ 2 :=
  ⟨41, 17, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) (hnsq : ¬ ∃ m : ℕ, 249 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 249 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_250 (he : Even 250) (hnsq : ¬ ∃ m : ℕ, 250 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 250 = r ^ 2 :=
  ⟨191, 21, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) (hnsq : ¬ ∃ m : ℕ, 251 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 251 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_252 (he : Even 252) (hnsq : ¬ ∃ m : ℕ, 252 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 252 = r ^ 2 :=
  ⟨37, 17, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) (hnsq : ¬ ∃ m : ℕ, 253 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 253 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_254 (he : Even 254) (hnsq : ¬ ∃ m : ℕ, 254 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 254 = r ^ 2 :=
  ⟨2, 16, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) (hnsq : ¬ ∃ m : ℕ, 255 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 255 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_256 (he : Even 256) (hnsq : ¬ ∃ m : ℕ, 256 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 256 = r ^ 2 :=
  absurd ⟨16, by norm_num⟩ hnsq
private theorem exists_257 (he : Even 257) (hnsq : ¬ ∃ m : ℕ, 257 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 257 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_258 (he : Even 258) (hnsq : ¬ ∃ m : ℕ, 258 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 258 = r ^ 2 :=
  ⟨31, 17, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) (hnsq : ¬ ∃ m : ℕ, 259 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 259 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_260 (he : Even 260) (hnsq : ¬ ∃ m : ℕ, 260 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 260 = r ^ 2 :=
  ⟨29, 17, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) (hnsq : ¬ ∃ m : ℕ, 261 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 261 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_262 (he : Even 262) (hnsq : ¬ ∃ m : ℕ, 262 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 262 = r ^ 2 :=
  ⟨179, 21, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) (hnsq : ¬ ∃ m : ℕ, 263 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 263 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_264 (he : Even 264) (hnsq : ¬ ∃ m : ℕ, 264 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 264 = r ^ 2 :=
  ⟨97, 19, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) (hnsq : ¬ ∃ m : ℕ, 265 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 265 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_266 (he : Even 266) (hnsq : ¬ ∃ m : ℕ, 266 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 266 = r ^ 2 :=
  ⟨23, 17, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) (hnsq : ¬ ∃ m : ℕ, 267 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 267 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_268 (he : Even 268) (hnsq : ¬ ∃ m : ℕ, 268 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 268 = r ^ 2 :=
  ⟨173, 21, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) (hnsq : ¬ ∃ m : ℕ, 269 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 269 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_270 (he : Even 270) (hnsq : ¬ ∃ m : ℕ, 270 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 270 = r ^ 2 :=
  ⟨19, 17, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) (hnsq : ¬ ∃ m : ℕ, 271 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 271 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_272 (he : Even 272) (hnsq : ¬ ∃ m : ℕ, 272 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 272 = r ^ 2 :=
  ⟨17, 17, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) (hnsq : ¬ ∃ m : ℕ, 273 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 273 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_274 (he : Even 274) (hnsq : ¬ ∃ m : ℕ, 274 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 274 = r ^ 2 :=
  ⟨167, 21, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) (hnsq : ¬ ∃ m : ℕ, 275 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 275 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_276 (he : Even 276) (hnsq : ¬ ∃ m : ℕ, 276 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 276 = r ^ 2 :=
  ⟨13, 17, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) (hnsq : ¬ ∃ m : ℕ, 277 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 277 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_278 (he : Even 278) (hnsq : ¬ ∃ m : ℕ, 278 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 278 = r ^ 2 :=
  ⟨11, 17, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) (hnsq : ¬ ∃ m : ℕ, 279 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 279 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_280 (he : Even 280) (hnsq : ¬ ∃ m : ℕ, 280 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 280 = r ^ 2 :=
  ⟨449, 27, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) (hnsq : ¬ ∃ m : ℕ, 281 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 281 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_282 (he : Even 282) (hnsq : ¬ ∃ m : ℕ, 282 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 282 = r ^ 2 :=
  ⟨7, 17, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) (hnsq : ¬ ∃ m : ℕ, 283 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 283 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_284 (he : Even 284) (hnsq : ¬ ∃ m : ℕ, 284 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 284 = r ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) (hnsq : ¬ ∃ m : ℕ, 285 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 285 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_286 (he : Even 286) (hnsq : ¬ ∃ m : ℕ, 286 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 286 = r ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) (hnsq : ¬ ∃ m : ℕ, 287 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 287 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_288 (he : Even 288) (hnsq : ¬ ∃ m : ℕ, 288 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 288 = r ^ 2 :=
  ⟨73, 19, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) (hnsq : ¬ ∃ m : ℕ, 289 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 289 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_290 (he : Even 290) (hnsq : ¬ ∃ m : ℕ, 290 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 290 = r ^ 2 :=
  ⟨71, 19, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) (hnsq : ¬ ∃ m : ℕ, 291 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 291 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_292 (he : Even 292) (hnsq : ¬ ∃ m : ℕ, 292 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 292 = r ^ 2 :=
  ⟨149, 21, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) (hnsq : ¬ ∃ m : ℕ, 293 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 293 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_294 (he : Even 294) (hnsq : ¬ ∃ m : ℕ, 294 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 294 = r ^ 2 :=
  ⟨67, 19, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) (hnsq : ¬ ∃ m : ℕ, 295 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 295 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_296 (he : Even 296) (hnsq : ¬ ∃ m : ℕ, 296 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 296 = r ^ 2 :=
  ⟨233, 23, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) (hnsq : ¬ ∃ m : ℕ, 297 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 297 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_298 (he : Even 298) (hnsq : ¬ ∃ m : ℕ, 298 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 298 = r ^ 2 :=
  ⟨431, 27, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) (hnsq : ¬ ∃ m : ℕ, 299 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 299 = r ^ 2 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_300 (he : Even 300) (hnsq : ¬ ∃ m : ℕ, 300 = m ^ 2) : ∃ p r : ℕ, Nat.Prime p ∧ p + 300 = r ^ 2 :=
  ⟨61, 19, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_0 he hnsq
  · exact exists_1 he hnsq
  · exact exists_2 he hnsq
  · exact exists_3 he hnsq
  · exact exists_4 he hnsq
  · exact exists_5 he hnsq
  · exact exists_6 he hnsq
  · exact exists_7 he hnsq
  · exact exists_8 he hnsq
  · exact exists_9 he hnsq
  · exact exists_10 he hnsq
  · exact exists_11 he hnsq
  · exact exists_12 he hnsq
  · exact exists_13 he hnsq
  · exact exists_14 he hnsq
  · exact exists_15 he hnsq
  · exact exists_16 he hnsq
  · exact exists_17 he hnsq
  · exact exists_18 he hnsq
  · exact exists_19 he hnsq
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_20 he hnsq
  · exact exists_21 he hnsq
  · exact exists_22 he hnsq
  · exact exists_23 he hnsq
  · exact exists_24 he hnsq
  · exact exists_25 he hnsq
  · exact exists_26 he hnsq
  · exact exists_27 he hnsq
  · exact exists_28 he hnsq
  · exact exists_29 he hnsq
  · exact exists_30 he hnsq
  · exact exists_31 he hnsq
  · exact exists_32 he hnsq
  · exact exists_33 he hnsq
  · exact exists_34 he hnsq
  · exact exists_35 he hnsq
  · exact exists_36 he hnsq
  · exact exists_37 he hnsq
  · exact exists_38 he hnsq
  · exact exists_39 he hnsq
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_40 he hnsq
  · exact exists_41 he hnsq
  · exact exists_42 he hnsq
  · exact exists_43 he hnsq
  · exact exists_44 he hnsq
  · exact exists_45 he hnsq
  · exact exists_46 he hnsq
  · exact exists_47 he hnsq
  · exact exists_48 he hnsq
  · exact exists_49 he hnsq
  · exact exists_50 he hnsq
  · exact exists_51 he hnsq
  · exact exists_52 he hnsq
  · exact exists_53 he hnsq
  · exact exists_54 he hnsq
  · exact exists_55 he hnsq
  · exact exists_56 he hnsq
  · exact exists_57 he hnsq
  · exact exists_58 he hnsq
  · exact exists_59 he hnsq
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_60 he hnsq
  · exact exists_61 he hnsq
  · exact exists_62 he hnsq
  · exact exists_63 he hnsq
  · exact exists_64 he hnsq
  · exact exists_65 he hnsq
  · exact exists_66 he hnsq
  · exact exists_67 he hnsq
  · exact exists_68 he hnsq
  · exact exists_69 he hnsq
  · exact exists_70 he hnsq
  · exact exists_71 he hnsq
  · exact exists_72 he hnsq
  · exact exists_73 he hnsq
  · exact exists_74 he hnsq
  · exact exists_75 he hnsq
  · exact exists_76 he hnsq
  · exact exists_77 he hnsq
  · exact exists_78 he hnsq
  · exact exists_79 he hnsq
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_80 he hnsq
  · exact exists_81 he hnsq
  · exact exists_82 he hnsq
  · exact exists_83 he hnsq
  · exact exists_84 he hnsq
  · exact exists_85 he hnsq
  · exact exists_86 he hnsq
  · exact exists_87 he hnsq
  · exact exists_88 he hnsq
  · exact exists_89 he hnsq
  · exact exists_90 he hnsq
  · exact exists_91 he hnsq
  · exact exists_92 he hnsq
  · exact exists_93 he hnsq
  · exact exists_94 he hnsq
  · exact exists_95 he hnsq
  · exact exists_96 he hnsq
  · exact exists_97 he hnsq
  · exact exists_98 he hnsq
  · exact exists_99 he hnsq
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_100 he hnsq
  · exact exists_101 he hnsq
  · exact exists_102 he hnsq
  · exact exists_103 he hnsq
  · exact exists_104 he hnsq
  · exact exists_105 he hnsq
  · exact exists_106 he hnsq
  · exact exists_107 he hnsq
  · exact exists_108 he hnsq
  · exact exists_109 he hnsq
  · exact exists_110 he hnsq
  · exact exists_111 he hnsq
  · exact exists_112 he hnsq
  · exact exists_113 he hnsq
  · exact exists_114 he hnsq
  · exact exists_115 he hnsq
  · exact exists_116 he hnsq
  · exact exists_117 he hnsq
  · exact exists_118 he hnsq
  · exact exists_119 he hnsq
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_120 he hnsq
  · exact exists_121 he hnsq
  · exact exists_122 he hnsq
  · exact exists_123 he hnsq
  · exact exists_124 he hnsq
  · exact exists_125 he hnsq
  · exact exists_126 he hnsq
  · exact exists_127 he hnsq
  · exact exists_128 he hnsq
  · exact exists_129 he hnsq
  · exact exists_130 he hnsq
  · exact exists_131 he hnsq
  · exact exists_132 he hnsq
  · exact exists_133 he hnsq
  · exact exists_134 he hnsq
  · exact exists_135 he hnsq
  · exact exists_136 he hnsq
  · exact exists_137 he hnsq
  · exact exists_138 he hnsq
  · exact exists_139 he hnsq
private theorem exists_block_140_159 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 159) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_140 he hnsq
  · exact exists_141 he hnsq
  · exact exists_142 he hnsq
  · exact exists_143 he hnsq
  · exact exists_144 he hnsq
  · exact exists_145 he hnsq
  · exact exists_146 he hnsq
  · exact exists_147 he hnsq
  · exact exists_148 he hnsq
  · exact exists_149 he hnsq
  · exact exists_150 he hnsq
  · exact exists_151 he hnsq
  · exact exists_152 he hnsq
  · exact exists_153 he hnsq
  · exact exists_154 he hnsq
  · exact exists_155 he hnsq
  · exact exists_156 he hnsq
  · exact exists_157 he hnsq
  · exact exists_158 he hnsq
  · exact exists_159 he hnsq
private theorem exists_block_160_179 (n : ℕ) (hlo : 160 ≤ n) (hhi : n ≤ 179) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_160 he hnsq
  · exact exists_161 he hnsq
  · exact exists_162 he hnsq
  · exact exists_163 he hnsq
  · exact exists_164 he hnsq
  · exact exists_165 he hnsq
  · exact exists_166 he hnsq
  · exact exists_167 he hnsq
  · exact exists_168 he hnsq
  · exact exists_169 he hnsq
  · exact exists_170 he hnsq
  · exact exists_171 he hnsq
  · exact exists_172 he hnsq
  · exact exists_173 he hnsq
  · exact exists_174 he hnsq
  · exact exists_175 he hnsq
  · exact exists_176 he hnsq
  · exact exists_177 he hnsq
  · exact exists_178 he hnsq
  · exact exists_179 he hnsq
private theorem exists_block_180_199 (n : ℕ) (hlo : 180 ≤ n) (hhi : n ≤ 199) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_180 he hnsq
  · exact exists_181 he hnsq
  · exact exists_182 he hnsq
  · exact exists_183 he hnsq
  · exact exists_184 he hnsq
  · exact exists_185 he hnsq
  · exact exists_186 he hnsq
  · exact exists_187 he hnsq
  · exact exists_188 he hnsq
  · exact exists_189 he hnsq
  · exact exists_190 he hnsq
  · exact exists_191 he hnsq
  · exact exists_192 he hnsq
  · exact exists_193 he hnsq
  · exact exists_194 he hnsq
  · exact exists_195 he hnsq
  · exact exists_196 he hnsq
  · exact exists_197 he hnsq
  · exact exists_198 he hnsq
  · exact exists_199 he hnsq
private theorem exists_block_200_219 (n : ℕ) (hlo : 200 ≤ n) (hhi : n ≤ 219) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_200 he hnsq
  · exact exists_201 he hnsq
  · exact exists_202 he hnsq
  · exact exists_203 he hnsq
  · exact exists_204 he hnsq
  · exact exists_205 he hnsq
  · exact exists_206 he hnsq
  · exact exists_207 he hnsq
  · exact exists_208 he hnsq
  · exact exists_209 he hnsq
  · exact exists_210 he hnsq
  · exact exists_211 he hnsq
  · exact exists_212 he hnsq
  · exact exists_213 he hnsq
  · exact exists_214 he hnsq
  · exact exists_215 he hnsq
  · exact exists_216 he hnsq
  · exact exists_217 he hnsq
  · exact exists_218 he hnsq
  · exact exists_219 he hnsq
private theorem exists_block_220_239 (n : ℕ) (hlo : 220 ≤ n) (hhi : n ≤ 239) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_220 he hnsq
  · exact exists_221 he hnsq
  · exact exists_222 he hnsq
  · exact exists_223 he hnsq
  · exact exists_224 he hnsq
  · exact exists_225 he hnsq
  · exact exists_226 he hnsq
  · exact exists_227 he hnsq
  · exact exists_228 he hnsq
  · exact exists_229 he hnsq
  · exact exists_230 he hnsq
  · exact exists_231 he hnsq
  · exact exists_232 he hnsq
  · exact exists_233 he hnsq
  · exact exists_234 he hnsq
  · exact exists_235 he hnsq
  · exact exists_236 he hnsq
  · exact exists_237 he hnsq
  · exact exists_238 he hnsq
  · exact exists_239 he hnsq
private theorem exists_block_240_259 (n : ℕ) (hlo : 240 ≤ n) (hhi : n ≤ 259) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_240 he hnsq
  · exact exists_241 he hnsq
  · exact exists_242 he hnsq
  · exact exists_243 he hnsq
  · exact exists_244 he hnsq
  · exact exists_245 he hnsq
  · exact exists_246 he hnsq
  · exact exists_247 he hnsq
  · exact exists_248 he hnsq
  · exact exists_249 he hnsq
  · exact exists_250 he hnsq
  · exact exists_251 he hnsq
  · exact exists_252 he hnsq
  · exact exists_253 he hnsq
  · exact exists_254 he hnsq
  · exact exists_255 he hnsq
  · exact exists_256 he hnsq
  · exact exists_257 he hnsq
  · exact exists_258 he hnsq
  · exact exists_259 he hnsq
private theorem exists_block_260_279 (n : ℕ) (hlo : 260 ≤ n) (hhi : n ≤ 279) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_260 he hnsq
  · exact exists_261 he hnsq
  · exact exists_262 he hnsq
  · exact exists_263 he hnsq
  · exact exists_264 he hnsq
  · exact exists_265 he hnsq
  · exact exists_266 he hnsq
  · exact exists_267 he hnsq
  · exact exists_268 he hnsq
  · exact exists_269 he hnsq
  · exact exists_270 he hnsq
  · exact exists_271 he hnsq
  · exact exists_272 he hnsq
  · exact exists_273 he hnsq
  · exact exists_274 he hnsq
  · exact exists_275 he hnsq
  · exact exists_276 he hnsq
  · exact exists_277 he hnsq
  · exact exists_278 he hnsq
  · exact exists_279 he hnsq
private theorem exists_block_280_299 (n : ℕ) (hlo : 280 ≤ n) (hhi : n ≤ 299) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_280 he hnsq
  · exact exists_281 he hnsq
  · exact exists_282 he hnsq
  · exact exists_283 he hnsq
  · exact exists_284 he hnsq
  · exact exists_285 he hnsq
  · exact exists_286 he hnsq
  · exact exists_287 he hnsq
  · exact exists_288 he hnsq
  · exact exists_289 he hnsq
  · exact exists_290 he hnsq
  · exact exists_291 he hnsq
  · exact exists_292 he hnsq
  · exact exists_293 he hnsq
  · exact exists_294 he hnsq
  · exact exists_295 he hnsq
  · exact exists_296 he hnsq
  · exact exists_297 he hnsq
  · exact exists_298 he hnsq
  · exact exists_299 he hnsq
private theorem exists_block_300_300 (n : ℕ) (hlo : 300 ≤ n) (hhi : n ≤ 300) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  interval_cases n
  · exact exists_300 he hnsq

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 300) (he : Even n) (hnsq : ¬ ∃ m : ℕ, n = m ^ 2) :
    ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) he hnsq
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) he hnsq
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) he hnsq
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) he hnsq
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) he hnsq
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) he hnsq
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) he hnsq
  rcases Nat.lt_or_ge n 160 with h160 | h160
  · exact exists_block_140_159 n h140 (Nat.lt_succ_iff.mp h160) he hnsq
  rcases Nat.lt_or_ge n 180 with h180 | h180
  · exact exists_block_160_179 n h160 (Nat.lt_succ_iff.mp h180) he hnsq
  rcases Nat.lt_or_ge n 200 with h200 | h200
  · exact exists_block_180_199 n h180 (Nat.lt_succ_iff.mp h200) he hnsq
  rcases Nat.lt_or_ge n 220 with h220 | h220
  · exact exists_block_200_219 n h200 (Nat.lt_succ_iff.mp h220) he hnsq
  rcases Nat.lt_or_ge n 240 with h240 | h240
  · exact exists_block_220_239 n h220 (Nat.lt_succ_iff.mp h240) he hnsq
  rcases Nat.lt_or_ge n 260 with h260 | h260
  · exact exists_block_240_259 n h240 (Nat.lt_succ_iff.mp h260) he hnsq
  rcases Nat.lt_or_ge n 280 with h280 | h280
  · exact exists_block_260_279 n h260 (Nat.lt_succ_iff.mp h280) he hnsq
  rcases Nat.lt_or_ge n 300 with h300 | h300
  · exact exists_block_280_299 n h280 (Nat.lt_succ_iff.mp h300) he hnsq
  exact exists_block_300_300 n h300 hN he hnsq

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → (¬ ∃ m : ℕ, n = m ^ 2) → ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → (¬ ∃ m : ℕ, n = m ^ 2) → ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

theorem H1_holds : H1 := by
  intro n hhi he hnsq
  exact exists_of_range n (Nat.zero_le n) hhi he hnsq

theorem main : H1 → H2 → OMA.R_oeis_a075555_R1.H1 := by
  intro h1 h2 n he hnsq
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h he hnsq
  · exact h1 n h he hnsq

end OMA.R_oeis_a075555_R1_H1_R1
