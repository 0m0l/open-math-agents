import OMAReductions.R_oeis_a053728_R1
import Mathlib

/-
  Every q with 5 ≤ q ≤ 154: if q is prime, 2q = r + s with distinct primes r, s.
  The leftover is every q > 154.
-/

namespace OMA.R_oeis_a053728_R1_H2_R1

private theorem exists_5 (hp : Nat.Prime 5) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 5 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 6 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 7 :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 8 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 9 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 10 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 11 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 12 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 13 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 14 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 15 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 16 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 17 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 18 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 19 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 20 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 21 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 22 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 23 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 24 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 25 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 26 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 27 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 28 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 29 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 30 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 31 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 32 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 33 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 34 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 35 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 36 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 37 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 38 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 39 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 40 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 41 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 42 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 43 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 44 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 45 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 46 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 47 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 48 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 49 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 50 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 51 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 52 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 53 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 54 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 55 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 56 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 57 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 58 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 59 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 60 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 61 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 62 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 63 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 64 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 65 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 66 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 67 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 68 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 69 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 70 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 71 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 72 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 73 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 74 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 75 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 76 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 77 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 78 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 79 :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 80 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 81 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 82 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 83 :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 84 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 85 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 86 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 87 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 88 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 89 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 90 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 91 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 92 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 93 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 94 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 95 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 96 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 97 :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 98 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 99 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 100 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 101 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 103 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 107 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 109 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 113 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 127 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 137 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 139 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 151 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * 154 :=
  absurd hp (by norm_num)
private theorem exists_block_5_24 (q : ℕ) (hlo : 5 ≤ q) (hhi : q ≤ 24) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_5 hp
  · exact exists_6 hp
  · exact exists_7 hp
  · exact exists_8 hp
  · exact exists_9 hp
  · exact exists_10 hp
  · exact exists_11 hp
  · exact exists_12 hp
  · exact exists_13 hp
  · exact exists_14 hp
  · exact exists_15 hp
  · exact exists_16 hp
  · exact exists_17 hp
  · exact exists_18 hp
  · exact exists_19 hp
  · exact exists_20 hp
  · exact exists_21 hp
  · exact exists_22 hp
  · exact exists_23 hp
  · exact exists_24 hp
private theorem exists_block_25_44 (q : ℕ) (hlo : 25 ≤ q) (hhi : q ≤ 44) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_25 hp
  · exact exists_26 hp
  · exact exists_27 hp
  · exact exists_28 hp
  · exact exists_29 hp
  · exact exists_30 hp
  · exact exists_31 hp
  · exact exists_32 hp
  · exact exists_33 hp
  · exact exists_34 hp
  · exact exists_35 hp
  · exact exists_36 hp
  · exact exists_37 hp
  · exact exists_38 hp
  · exact exists_39 hp
  · exact exists_40 hp
  · exact exists_41 hp
  · exact exists_42 hp
  · exact exists_43 hp
  · exact exists_44 hp
private theorem exists_block_45_64 (q : ℕ) (hlo : 45 ≤ q) (hhi : q ≤ 64) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_45 hp
  · exact exists_46 hp
  · exact exists_47 hp
  · exact exists_48 hp
  · exact exists_49 hp
  · exact exists_50 hp
  · exact exists_51 hp
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
  · exact exists_61 hp
  · exact exists_62 hp
  · exact exists_63 hp
  · exact exists_64 hp
private theorem exists_block_65_84 (q : ℕ) (hlo : 65 ≤ q) (hhi : q ≤ 84) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
  · exact exists_71 hp
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
  · exact exists_81 hp
  · exact exists_82 hp
  · exact exists_83 hp
  · exact exists_84 hp
private theorem exists_block_85_104 (q : ℕ) (hlo : 85 ≤ q) (hhi : q ≤ 104) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
  · exact exists_91 hp
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
  · exact exists_104 hp
private theorem exists_block_105_124 (q : ℕ) (hlo : 105 ≤ q) (hhi : q ≤ 124) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
  · exact exists_111 hp
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
  · exact exists_124 hp
private theorem exists_block_125_144 (q : ℕ) (hlo : 125 ≤ q) (hhi : q ≤ 144) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
  · exact exists_131 hp
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
  · exact exists_144 hp
private theorem exists_block_145_154 (q : ℕ) (hlo : 145 ≤ q) (hhi : q ≤ 154) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  interval_cases q
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp
  · exact exists_151 hp
  · exact exists_152 hp
  · exact exists_153 hp
  · exact exists_154 hp

private theorem exists_of_range (q : ℕ) (hn : 4 < q) (hN : q ≤ 154) (hp : q.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q := by
  rcases Nat.lt_or_ge q 25 with h25 | h25
  · exact exists_block_5_24 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h25) hp
  rcases Nat.lt_or_ge q 45 with h45 | h45
  · exact exists_block_25_44 q h25 (Nat.lt_succ_iff.mp h45) hp
  rcases Nat.lt_or_ge q 65 with h65 | h65
  · exact exists_block_45_64 q h45 (Nat.lt_succ_iff.mp h65) hp
  rcases Nat.lt_or_ge q 85 with h85 | h85
  · exact exists_block_65_84 q h65 (Nat.lt_succ_iff.mp h85) hp
  rcases Nat.lt_or_ge q 105 with h105 | h105
  · exact exists_block_85_104 q h85 (Nat.lt_succ_iff.mp h105) hp
  rcases Nat.lt_or_ge q 125 with h125 | h125
  · exact exists_block_105_124 q h105 (Nat.lt_succ_iff.mp h125) hp
  rcases Nat.lt_or_ge q 145 with h145 | h145
  · exact exists_block_125_144 q h125 (Nat.lt_succ_iff.mp h145) hp
  exact exists_block_145_154 q h145 hN hp

def H1 : Prop :=
  ∀ q : ℕ, 5 ≤ q → q ≤ 154 → q.Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

def H2 : Prop :=
  ∀ q : ℕ, 154 < q → q.Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

theorem H1_holds : H1 := by
  intro q hn hN hp
  exact exists_of_range q hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a053728_R1.H2 := by
  intro h1 h2 q hp hl
  rcases Nat.lt_or_ge 154 q with h | h
  · exact h2 q h hp
  · exact h1 q hl h hp

end OMA.R_oeis_a053728_R1_H2_R1
