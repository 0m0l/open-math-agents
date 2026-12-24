import OMAReductions.R_oeis_a282135_R2
import Mathlib

/-
  Explicit sum-of-two-semiprimes witnesses for even N with 24 ≤ N ≤ 350 of H1 of oeis-a282135.R2.
  The leftover is the same statement for even N > 350.
-/

namespace OMA.R_oeis_a282135_R2_H1_R1

private theorem exists_24 (he : Even 24) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 24 :=
  ⟨2, 5, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (he : Even 25) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 25 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_26 (he : Even 26) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 26 :=
  ⟨2, 2, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 27 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_28 (he : Even 28) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 28 :=
  ⟨2, 3, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 29 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_30 (he : Even 30) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 30 :=
  ⟨2, 2, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (he : Even 31) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 31 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_32 (he : Even 32) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 32 :=
  ⟨2, 3, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 33 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_34 (he : Even 34) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 34 :=
  ⟨3, 3, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 35 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_36 (he : Even 36) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 36 :=
  ⟨2, 5, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (he : Even 37) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 37 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_38 (he : Even 38) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 38 :=
  ⟨2, 2, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 39 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_40 (he : Even 40) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 40 :=
  ⟨2, 3, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 41 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_42 (he : Even 42) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 42 :=
  ⟨2, 2, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 43 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_44 (he : Even 44) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 44 :=
  ⟨2, 3, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 45 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_46 (he : Even 46) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 46 :=
  ⟨3, 7, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 47 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_48 (he : Even 48) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 48 :=
  ⟨2, 5, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 49 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_50 (he : Even 50) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 50 :=
  ⟨2, 2, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 51 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_52 (he : Even 52) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 52 :=
  ⟨2, 3, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 53 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_54 (he : Even 54) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 54 :=
  ⟨3, 5, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 55 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_56 (he : Even 56) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 56 :=
  ⟨2, 5, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 57 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_58 (he : Even 58) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 58 :=
  ⟨3, 3, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 59 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_60 (he : Even 60) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 60 :=
  ⟨2, 7, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 61 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_62 (he : Even 62) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 62 :=
  ⟨2, 2, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 63 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_64 (he : Even 64) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 64 :=
  ⟨2, 3, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 65 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_66 (he : Even 66) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 66 :=
  ⟨2, 2, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 67 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_68 (he : Even 68) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 68 :=
  ⟨2, 3, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 69 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_70 (he : Even 70) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 70 :=
  ⟨3, 5, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 71 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_72 (he : Even 72) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 72 :=
  ⟨2, 5, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 73 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_74 (he : Even 74) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 74 :=
  ⟨3, 3, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 75 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_76 (he : Even 76) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 76 :=
  ⟨2, 7, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 77 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_78 (he : Even 78) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 78 :=
  ⟨2, 2, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 79 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_80 (he : Even 80) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 80 :=
  ⟨2, 3, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 81 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_82 (he : Even 82) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 82 :=
  ⟨3, 11, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 83 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_84 (he : Even 84) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 84 :=
  ⟨2, 5, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 85 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_86 (he : Even 86) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 86 :=
  ⟨2, 2, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 87 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_88 (he : Even 88) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 88 :=
  ⟨2, 3, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 89 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_90 (he : Even 90) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 90 :=
  ⟨2, 2, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 91 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_92 (he : Even 92) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 92 :=
  ⟨2, 3, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 93 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_94 (he : Even 94) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 94 :=
  ⟨3, 3, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 95 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_96 (he : Even 96) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 96 :=
  ⟨2, 5, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 97 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_98 (he : Even 98) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 98 :=
  ⟨2, 2, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 99 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_100 (he : Even 100) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 100 :=
  ⟨2, 3, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 101 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_102 (he : Even 102) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 102 :=
  ⟨3, 3, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 103 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_104 (he : Even 104) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 104 :=
  ⟨2, 5, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 105 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_106 (he : Even 106) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 106 :=
  ⟨3, 5, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 107 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_108 (he : Even 108) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 108 :=
  ⟨2, 7, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 109 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_110 (he : Even 110) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 110 :=
  ⟨2, 2, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 111 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_112 (he : Even 112) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 112 :=
  ⟨2, 3, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 113 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_114 (he : Even 114) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 114 :=
  ⟨3, 7, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 115 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_116 (he : Even 116) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 116 :=
  ⟨2, 5, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 117 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_118 (he : Even 118) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 118 :=
  ⟨3, 11, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 119 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_120 (he : Even 120) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 120 :=
  ⟨2, 7, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 121 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_122 (he : Even 122) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 122 :=
  ⟨2, 2, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 123 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_124 (he : Even 124) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 124 :=
  ⟨2, 3, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 125 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_126 (he : Even 126) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 126 :=
  ⟨2, 2, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 127 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_128 (he : Even 128) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 128 :=
  ⟨2, 3, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 129 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_130 (he : Even 130) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 130 :=
  ⟨3, 3, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 131 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_132 (he : Even 132) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 132 :=
  ⟨2, 5, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 133 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_134 (he : Even 134) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 134 :=
  ⟨3, 5, 7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 135 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_136 (he : Even 136) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 136 :=
  ⟨2, 7, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 137 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_138 (he : Even 138) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 138 :=
  ⟨2, 2, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 139 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_140 (he : Even 140) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 140 :=
  ⟨2, 3, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 141 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_142 (he : Even 142) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 142 :=
  ⟨3, 3, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 143 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_144 (he : Even 144) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 144 :=
  ⟨2, 5, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 145 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_146 (he : Even 146) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 146 :=
  ⟨2, 2, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 147 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_148 (he : Even 148) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 148 :=
  ⟨2, 3, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 149 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_150 (he : Even 150) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 150 :=
  ⟨2, 2, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 151 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_152 (he : Even 152) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 152 :=
  ⟨2, 3, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 153 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_154 (he : Even 154) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 154 :=
  ⟨3, 3, 5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 155 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_156 (he : Even 156) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 156 :=
  ⟨2, 5, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 157 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_158 (he : Even 158) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 158 :=
  ⟨3, 5, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 159 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_160 (he : Even 160) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 160 :=
  ⟨2, 7, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 161 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_162 (he : Even 162) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 162 :=
  ⟨2, 2, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 163 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_164 (he : Even 164) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 164 :=
  ⟨2, 3, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 165 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_166 (he : Even 166) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 166 :=
  ⟨3, 7, 5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 167 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_168 (he : Even 168) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 168 :=
  ⟨2, 5, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 169 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_170 (he : Even 170) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 170 :=
  ⟨2, 2, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 171 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_172 (he : Even 172) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 172 :=
  ⟨2, 3, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 173 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_174 (he : Even 174) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 174 :=
  ⟨3, 5, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 175 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_176 (he : Even 176) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 176 :=
  ⟨2, 5, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 177 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_178 (he : Even 178) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 178 :=
  ⟨3, 3, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 179 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_180 (he : Even 180) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 180 :=
  ⟨2, 7, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 181 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_182 (he : Even 182) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 182 :=
  ⟨2, 2, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 183 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_184 (he : Even 184) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 184 :=
  ⟨2, 3, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 185 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_186 (he : Even 186) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 186 :=
  ⟨3, 3, 3, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 187 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_188 (he : Even 188) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 188 :=
  ⟨2, 5, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 189 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_190 (he : Even 190) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 190 :=
  ⟨3, 7, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 191 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_192 (he : Even 192) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 192 :=
  ⟨2, 7, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 193 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_194 (he : Even 194) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 194 :=
  ⟨3, 3, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 195 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_196 (he : Even 196) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 196 :=
  ⟨2, 19, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : Even 197) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 197 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_198 (he : Even 198) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 198 :=
  ⟨2, 2, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 199 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_200 (he : Even 200) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 200 :=
  ⟨2, 3, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (he : Even 201) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 201 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_202 (he : Even 202) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 202 :=
  ⟨3, 5, 11, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 203 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_204 (he : Even 204) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 204 :=
  ⟨2, 5, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 205 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_206 (he : Even 206) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 206 :=
  ⟨2, 2, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 207 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_208 (he : Even 208) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 208 :=
  ⟨2, 3, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 209 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_210 (he : Even 210) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 210 :=
  ⟨2, 2, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 211 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_212 (he : Even 212) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 212 :=
  ⟨2, 3, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 213 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_214 (he : Even 214) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 214 :=
  ⟨3, 3, 5, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 215 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_216 (he : Even 216) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 216 :=
  ⟨2, 5, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 217 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_218 (he : Even 218) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 218 :=
  ⟨2, 2, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 219 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_220 (he : Even 220) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 220 :=
  ⟨2, 3, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 221 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_222 (he : Even 222) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 222 :=
  ⟨2, 2, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 223 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_224 (he : Even 224) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 224 :=
  ⟨2, 3, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 225 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_226 (he : Even 226) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 226 :=
  ⟨3, 3, 7, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 227 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_228 (he : Even 228) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 228 :=
  ⟨2, 5, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 229 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_230 (he : Even 230) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 230 :=
  ⟨2, 2, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 231 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_232 (he : Even 232) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 232 :=
  ⟨2, 3, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 233 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_234 (he : Even 234) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 234 :=
  ⟨3, 5, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 235 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_236 (he : Even 236) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 236 :=
  ⟨2, 5, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 237 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_238 (he : Even 238) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 238 :=
  ⟨3, 7, 7, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 239 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_240 (he : Even 240) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 240 :=
  ⟨2, 7, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 241 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_242 (he : Even 242) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 242 :=
  ⟨3, 7, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 243 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_244 (he : Even 244) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 244 :=
  ⟨2, 13, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 245 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_246 (he : Even 246) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 246 :=
  ⟨3, 3, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 247 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_248 (he : Even 248) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 248 :=
  ⟨2, 11, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 249 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_250 (he : Even 250) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 250 :=
  ⟨3, 5, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 251 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_252 (he : Even 252) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 252 :=
  ⟨2, 13, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 253 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_254 (he : Even 254) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 254 :=
  ⟨3, 11, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 255 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_256 (he : Even 256) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 256 :=
  ⟨2, 19, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 257 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_258 (he : Even 258) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 258 :=
  ⟨2, 2, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 259 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_260 (he : Even 260) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 260 :=
  ⟨2, 3, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 261 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_262 (he : Even 262) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 262 :=
  ⟨3, 3, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 263 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_264 (he : Even 264) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 264 :=
  ⟨2, 5, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 265 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_266 (he : Even 266) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 266 :=
  ⟨2, 2, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 267 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_268 (he : Even 268) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 268 :=
  ⟨2, 3, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 269 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_270 (he : Even 270) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 270 :=
  ⟨3, 7, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 271 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_272 (he : Even 272) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 272 :=
  ⟨2, 5, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 273 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_274 (he : Even 274) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 274 :=
  ⟨3, 3, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 275 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_276 (he : Even 276) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 276 :=
  ⟨2, 7, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 277 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_278 (he : Even 278) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 278 :=
  ⟨2, 2, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 279 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_280 (he : Even 280) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 280 :=
  ⟨2, 3, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 281 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_282 (he : Even 282) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 282 :=
  ⟨2, 2, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 283 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_284 (he : Even 284) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 284 :=
  ⟨2, 3, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 285 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_286 (he : Even 286) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 286 :=
  ⟨3, 7, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 287 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_288 (he : Even 288) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 288 :=
  ⟨2, 5, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 289 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_290 (he : Even 290) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 290 :=
  ⟨3, 23, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 291 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_292 (he : Even 292) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 292 :=
  ⟨2, 7, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 293 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_294 (he : Even 294) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 294 :=
  ⟨3, 19, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 295 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_296 (he : Even 296) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 296 :=
  ⟨2, 11, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 297 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_298 (he : Even 298) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 298 :=
  ⟨3, 3, 17, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 299 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_300 (he : Even 300) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 300 :=
  ⟨2, 11, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 (he : Even 301) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 301 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_302 (he : Even 302) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 302 :=
  ⟨2, 2, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 303 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_304 (he : Even 304) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 304 :=
  ⟨2, 3, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 305 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_306 (he : Even 306) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 306 :=
  ⟨2, 2, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 307 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_308 (he : Even 308) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 308 :=
  ⟨2, 3, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 309 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_310 (he : Even 310) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 310 :=
  ⟨3, 3, 7, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 311 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_312 (he : Even 312) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 312 :=
  ⟨2, 5, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 313 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_314 (he : Even 314) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 314 :=
  ⟨3, 3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 315 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_316 (he : Even 316) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 316 :=
  ⟨2, 7, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 317 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_318 (he : Even 318) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 318 :=
  ⟨2, 2, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 319 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_320 (he : Even 320) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 320 :=
  ⟨2, 3, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 321 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_322 (he : Even 322) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 322 :=
  ⟨3, 7, 7, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 323 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_324 (he : Even 324) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 324 :=
  ⟨2, 5, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 325 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_326 (he : Even 326) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 326 :=
  ⟨3, 7, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 327 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_328 (he : Even 328) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 328 :=
  ⟨2, 7, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 329 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_330 (he : Even 330) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 330 :=
  ⟨2, 2, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 331 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_332 (he : Even 332) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 332 :=
  ⟨2, 3, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 333 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_334 (he : Even 334) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 334 :=
  ⟨3, 5, 11, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 335 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_336 (he : Even 336) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 336 :=
  ⟨2, 5, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 337 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_338 (he : Even 338) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 338 :=
  ⟨2, 2, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 339 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_340 (he : Even 340) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 340 :=
  ⟨2, 3, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 341 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_342 (he : Even 342) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 342 :=
  ⟨3, 5, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 343 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_344 (he : Even 344) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 344 :=
  ⟨2, 5, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 345 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_346 (he : Even 346) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 346 :=
  ⟨3, 17, 5, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 347 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_348 (he : Even 348) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 348 :=
  ⟨2, 7, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 349 :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_350 (he : Even 350) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = 350 :=
  ⟨2, 2, 2, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_24_43 (N : ℕ) (hlo : 24 ≤ N) (hhi : N ≤ 43) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_24 he
  · exact exists_25 he
  · exact exists_26 he
  · exact exists_27 he
  · exact exists_28 he
  · exact exists_29 he
  · exact exists_30 he
  · exact exists_31 he
  · exact exists_32 he
  · exact exists_33 he
  · exact exists_34 he
  · exact exists_35 he
  · exact exists_36 he
  · exact exists_37 he
  · exact exists_38 he
  · exact exists_39 he
  · exact exists_40 he
  · exact exists_41 he
  · exact exists_42 he
  · exact exists_43 he
private theorem exists_block_44_63 (N : ℕ) (hlo : 44 ≤ N) (hhi : N ≤ 63) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_44 he
  · exact exists_45 he
  · exact exists_46 he
  · exact exists_47 he
  · exact exists_48 he
  · exact exists_49 he
  · exact exists_50 he
  · exact exists_51 he
  · exact exists_52 he
  · exact exists_53 he
  · exact exists_54 he
  · exact exists_55 he
  · exact exists_56 he
  · exact exists_57 he
  · exact exists_58 he
  · exact exists_59 he
  · exact exists_60 he
  · exact exists_61 he
  · exact exists_62 he
  · exact exists_63 he
private theorem exists_block_64_83 (N : ℕ) (hlo : 64 ≤ N) (hhi : N ≤ 83) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
  · exact exists_68 he
  · exact exists_69 he
  · exact exists_70 he
  · exact exists_71 he
  · exact exists_72 he
  · exact exists_73 he
  · exact exists_74 he
  · exact exists_75 he
  · exact exists_76 he
  · exact exists_77 he
  · exact exists_78 he
  · exact exists_79 he
  · exact exists_80 he
  · exact exists_81 he
  · exact exists_82 he
  · exact exists_83 he
private theorem exists_block_84_103 (N : ℕ) (hlo : 84 ≤ N) (hhi : N ≤ 103) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
  · exact exists_88 he
  · exact exists_89 he
  · exact exists_90 he
  · exact exists_91 he
  · exact exists_92 he
  · exact exists_93 he
  · exact exists_94 he
  · exact exists_95 he
  · exact exists_96 he
  · exact exists_97 he
  · exact exists_98 he
  · exact exists_99 he
  · exact exists_100 he
  · exact exists_101 he
  · exact exists_102 he
  · exact exists_103 he
private theorem exists_block_104_123 (N : ℕ) (hlo : 104 ≤ N) (hhi : N ≤ 123) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
  · exact exists_108 he
  · exact exists_109 he
  · exact exists_110 he
  · exact exists_111 he
  · exact exists_112 he
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
  · exact exists_120 he
  · exact exists_121 he
  · exact exists_122 he
  · exact exists_123 he
private theorem exists_block_124_143 (N : ℕ) (hlo : 124 ≤ N) (hhi : N ≤ 143) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
  · exact exists_128 he
  · exact exists_129 he
  · exact exists_130 he
  · exact exists_131 he
  · exact exists_132 he
  · exact exists_133 he
  · exact exists_134 he
  · exact exists_135 he
  · exact exists_136 he
  · exact exists_137 he
  · exact exists_138 he
  · exact exists_139 he
  · exact exists_140 he
  · exact exists_141 he
  · exact exists_142 he
  · exact exists_143 he
private theorem exists_block_144_163 (N : ℕ) (hlo : 144 ≤ N) (hhi : N ≤ 163) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
  · exact exists_148 he
  · exact exists_149 he
  · exact exists_150 he
  · exact exists_151 he
  · exact exists_152 he
  · exact exists_153 he
  · exact exists_154 he
  · exact exists_155 he
  · exact exists_156 he
  · exact exists_157 he
  · exact exists_158 he
  · exact exists_159 he
  · exact exists_160 he
  · exact exists_161 he
  · exact exists_162 he
  · exact exists_163 he
private theorem exists_block_164_183 (N : ℕ) (hlo : 164 ≤ N) (hhi : N ≤ 183) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_164 he
  · exact exists_165 he
  · exact exists_166 he
  · exact exists_167 he
  · exact exists_168 he
  · exact exists_169 he
  · exact exists_170 he
  · exact exists_171 he
  · exact exists_172 he
  · exact exists_173 he
  · exact exists_174 he
  · exact exists_175 he
  · exact exists_176 he
  · exact exists_177 he
  · exact exists_178 he
  · exact exists_179 he
  · exact exists_180 he
  · exact exists_181 he
  · exact exists_182 he
  · exact exists_183 he
private theorem exists_block_184_203 (N : ℕ) (hlo : 184 ≤ N) (hhi : N ≤ 203) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_184 he
  · exact exists_185 he
  · exact exists_186 he
  · exact exists_187 he
  · exact exists_188 he
  · exact exists_189 he
  · exact exists_190 he
  · exact exists_191 he
  · exact exists_192 he
  · exact exists_193 he
  · exact exists_194 he
  · exact exists_195 he
  · exact exists_196 he
  · exact exists_197 he
  · exact exists_198 he
  · exact exists_199 he
  · exact exists_200 he
  · exact exists_201 he
  · exact exists_202 he
  · exact exists_203 he
private theorem exists_block_204_223 (N : ℕ) (hlo : 204 ≤ N) (hhi : N ≤ 223) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_204 he
  · exact exists_205 he
  · exact exists_206 he
  · exact exists_207 he
  · exact exists_208 he
  · exact exists_209 he
  · exact exists_210 he
  · exact exists_211 he
  · exact exists_212 he
  · exact exists_213 he
  · exact exists_214 he
  · exact exists_215 he
  · exact exists_216 he
  · exact exists_217 he
  · exact exists_218 he
  · exact exists_219 he
  · exact exists_220 he
  · exact exists_221 he
  · exact exists_222 he
  · exact exists_223 he
private theorem exists_block_224_243 (N : ℕ) (hlo : 224 ≤ N) (hhi : N ≤ 243) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
  · exact exists_228 he
  · exact exists_229 he
  · exact exists_230 he
  · exact exists_231 he
  · exact exists_232 he
  · exact exists_233 he
  · exact exists_234 he
  · exact exists_235 he
  · exact exists_236 he
  · exact exists_237 he
  · exact exists_238 he
  · exact exists_239 he
  · exact exists_240 he
  · exact exists_241 he
  · exact exists_242 he
  · exact exists_243 he
private theorem exists_block_244_263 (N : ℕ) (hlo : 244 ≤ N) (hhi : N ≤ 263) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
  · exact exists_248 he
  · exact exists_249 he
  · exact exists_250 he
  · exact exists_251 he
  · exact exists_252 he
  · exact exists_253 he
  · exact exists_254 he
  · exact exists_255 he
  · exact exists_256 he
  · exact exists_257 he
  · exact exists_258 he
  · exact exists_259 he
  · exact exists_260 he
  · exact exists_261 he
  · exact exists_262 he
  · exact exists_263 he
private theorem exists_block_264_283 (N : ℕ) (hlo : 264 ≤ N) (hhi : N ≤ 283) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
  · exact exists_268 he
  · exact exists_269 he
  · exact exists_270 he
  · exact exists_271 he
  · exact exists_272 he
  · exact exists_273 he
  · exact exists_274 he
  · exact exists_275 he
  · exact exists_276 he
  · exact exists_277 he
  · exact exists_278 he
  · exact exists_279 he
  · exact exists_280 he
  · exact exists_281 he
  · exact exists_282 he
  · exact exists_283 he
private theorem exists_block_284_303 (N : ℕ) (hlo : 284 ≤ N) (hhi : N ≤ 303) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
  · exact exists_288 he
  · exact exists_289 he
  · exact exists_290 he
  · exact exists_291 he
  · exact exists_292 he
  · exact exists_293 he
  · exact exists_294 he
  · exact exists_295 he
  · exact exists_296 he
  · exact exists_297 he
  · exact exists_298 he
  · exact exists_299 he
  · exact exists_300 he
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
private theorem exists_block_304_323 (N : ℕ) (hlo : 304 ≤ N) (hhi : N ≤ 323) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
private theorem exists_block_324_343 (N : ℕ) (hlo : 324 ≤ N) (hhi : N ≤ 343) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
private theorem exists_block_344_350 (N : ℕ) (hlo : 344 ≤ N) (hhi : N ≤ 350) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  interval_cases N
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he

private theorem exists_of_range (N : ℕ) (hlo : 24 ≤ N) (hN : N ≤ 350) (he : Even N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N := by
  rcases Nat.lt_or_ge N 44 with h44 | h44
  · exact exists_block_24_43 N hlo (Nat.lt_succ_iff.mp h44) he
  rcases Nat.lt_or_ge N 64 with h64 | h64
  · exact exists_block_44_63 N h44 (Nat.lt_succ_iff.mp h64) he
  rcases Nat.lt_or_ge N 84 with h84 | h84
  · exact exists_block_64_83 N h64 (Nat.lt_succ_iff.mp h84) he
  rcases Nat.lt_or_ge N 104 with h104 | h104
  · exact exists_block_84_103 N h84 (Nat.lt_succ_iff.mp h104) he
  rcases Nat.lt_or_ge N 124 with h124 | h124
  · exact exists_block_104_123 N h104 (Nat.lt_succ_iff.mp h124) he
  rcases Nat.lt_or_ge N 144 with h144 | h144
  · exact exists_block_124_143 N h124 (Nat.lt_succ_iff.mp h144) he
  rcases Nat.lt_or_ge N 164 with h164 | h164
  · exact exists_block_144_163 N h144 (Nat.lt_succ_iff.mp h164) he
  rcases Nat.lt_or_ge N 184 with h184 | h184
  · exact exists_block_164_183 N h164 (Nat.lt_succ_iff.mp h184) he
  rcases Nat.lt_or_ge N 204 with h204 | h204
  · exact exists_block_184_203 N h184 (Nat.lt_succ_iff.mp h204) he
  rcases Nat.lt_or_ge N 224 with h224 | h224
  · exact exists_block_204_223 N h204 (Nat.lt_succ_iff.mp h224) he
  rcases Nat.lt_or_ge N 244 with h244 | h244
  · exact exists_block_224_243 N h224 (Nat.lt_succ_iff.mp h244) he
  rcases Nat.lt_or_ge N 264 with h264 | h264
  · exact exists_block_244_263 N h244 (Nat.lt_succ_iff.mp h264) he
  rcases Nat.lt_or_ge N 284 with h284 | h284
  · exact exists_block_264_283 N h264 (Nat.lt_succ_iff.mp h284) he
  rcases Nat.lt_or_ge N 304 with h304 | h304
  · exact exists_block_284_303 N h284 (Nat.lt_succ_iff.mp h304) he
  rcases Nat.lt_or_ge N 324 with h324 | h324
  · exact exists_block_304_323 N h304 (Nat.lt_succ_iff.mp h324) he
  rcases Nat.lt_or_ge N 344 with h344 | h344
  · exact exists_block_324_343 N h324 (Nat.lt_succ_iff.mp h344) he
  exact exists_block_344_350 N h344 hN he

def H1 : Prop :=
  ∀ N : ℕ, Even N → 24 ≤ N → N ≤ 350 → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N

def H2 : Prop :=
  ∀ N : ℕ, Even N → 350 < N → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N

theorem H1_holds : H1 := by
  intro N he hlo hhi
  exact exists_of_range N hlo hhi he

theorem main : H1 → H2 → OMA.R_oeis_a282135_R2.H1 := by
  intro h1 h2 N he hlo
  rcases Nat.lt_or_ge 350 N with h | h
  · exact h2 N he h
  · exact h1 N he hlo h

end OMA.R_oeis_a282135_R2_H1_R1
