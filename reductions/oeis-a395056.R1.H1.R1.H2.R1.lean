import OMAReductions.R_oeis_a395056_R1_H1_R1
import Mathlib

/-
  Explicit Goldbach witnesses for primes p with 4 ≤ p ≤ 600 of H2 of oeis-a395056.R1.H1.R1.
  The leftover is the same statement for primes p > 600.
-/

namespace OMA.R_oeis_a395056_R1_H1_R1_H2_R1

private theorem exists_4 (hp : Nat.Prime 4) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 4 :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 5 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 6 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 7 :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 8 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 9 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 10 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 11 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 12 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 13 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 14 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 15 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 16 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 17 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 18 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 19 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 20 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 21 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 22 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 23 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 24 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 25 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 26 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 27 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 28 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 29 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 30 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 31 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 32 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 33 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 34 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 35 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 36 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 37 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 38 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 39 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 40 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 41 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 42 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 43 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 44 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 45 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 46 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 47 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 48 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 49 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 50 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 51 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 52 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 53 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 54 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 55 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 56 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 57 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 58 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 59 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 60 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 61 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 62 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 63 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 64 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 65 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 66 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 67 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 68 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 69 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 70 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 71 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 72 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 73 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 74 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 75 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 76 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 77 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 78 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 79 :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 80 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 81 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 82 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 83 :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 84 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 85 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 86 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 87 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 88 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 89 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 90 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 91 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 92 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 93 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 94 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 95 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 96 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 97 :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 98 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 99 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 100 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 101 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 103 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 107 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 109 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 113 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 127 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 137 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 139 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 151 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 154 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 155 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 156 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 157 :=
  ⟨3, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 158 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 159 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 160 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 161 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 162 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 163 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 164 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 165 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 166 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 167 :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 168 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 169 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 170 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 171 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 172 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 173 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 174 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 175 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 176 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 177 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 178 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 179 :=
  ⟨5, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 180 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 181 :=
  ⟨3, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 182 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 183 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 184 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 185 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 186 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 187 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 188 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 189 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 190 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 191 :=
  ⟨3, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 192 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 193 :=
  ⟨3, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 194 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 195 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 196 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 197 :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 198 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 199 :=
  ⟨19, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 200 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 201 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 202 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 203 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 204 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 205 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 206 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 207 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 208 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 209 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 210 :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 211 :=
  ⟨3, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 212 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 213 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 214 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 215 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 216 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 217 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 218 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 219 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 220 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 221 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 222 :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 223 :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 224 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 225 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 226 :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 227 :=
  ⟨5, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 228 :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 229 :=
  ⟨19, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 230 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 231 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 232 :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 233 :=
  ⟨3, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 234 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 235 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 236 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 237 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 238 :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 239 :=
  ⟨11, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 240 :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 241 :=
  ⟨3, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hp : Nat.Prime 242) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 242 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 243 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 244 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 245 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 246 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 247 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 248 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 249 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 250 :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 251 :=
  ⟨3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 252 :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 253 :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 254 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 255 :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 256 :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 257 :=
  ⟨5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 258 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 259 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 260 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 261 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 262 :=
  absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 263 :=
  ⟨3, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 264 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 265 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 266 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 267 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 268 :=
  absurd hp (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 269 :=
  ⟨17, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 270 :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 271 :=
  ⟨19, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hp : Nat.Prime 272) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 272 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 273 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 274 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 275 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 276 :=
  absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 277 :=
  ⟨7, 547, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 278 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 279 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 280 :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 281 :=
  ⟨5, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 282 :=
  absurd hp (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 283 :=
  ⟨3, 563, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hp : Nat.Prime 284) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 284 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 285 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 286 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 287 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 288 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 289 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 290 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 291 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 292 :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 293 :=
  ⟨17, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 294 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 295 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 296 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 297 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 298 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 299 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 300 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 301 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 302 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 303 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 304 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 305 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 306 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 307 :=
  ⟨7, 607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 308 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 309 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 310 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 311 :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 312 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 313 :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 314 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 315 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 316 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 317 :=
  ⟨3, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 318 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 319 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 320 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 321 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 322 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 323 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 324 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 325 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 326 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 327 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 328 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 329 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 330 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 331 :=
  ⟨3, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 332 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 333 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 334 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 335 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 336 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 337 :=
  ⟨13, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 338 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 339 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 340 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 341 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 342 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 343 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 344 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 345 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 346 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 347 :=
  ⟨3, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 348 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 349 :=
  ⟨7, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 350 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 351 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 352 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 353 :=
  ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 354 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 355 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 356 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 357 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 358 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 359 :=
  ⟨17, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 360 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 361 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 362 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 363 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 364 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 365 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 366 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 367 :=
  ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 368 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 369 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 370 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 371 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 372 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 373 :=
  ⟨3, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 374 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 375 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 376 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 377 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 378 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 379 :=
  ⟨7, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 380 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 381 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 382 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 383 :=
  ⟨5, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 384 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 385 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 386 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 387 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 388 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 389 :=
  ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 390 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 391 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 392 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 393 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 394 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 395 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 396 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 397 :=
  ⟨7, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 398 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 399 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 400 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 401 :=
  ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 402 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 403 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 404 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 405 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 406 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 407 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 408 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 409 :=
  ⟨7, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 410 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 411 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 412 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 413 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 414 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 415 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 416 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 417 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 418 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 419 :=
  ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 420 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 421 :=
  ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 422 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 423 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 424 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 425 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 426 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 427 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 428 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 429 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 430 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 431 :=
  ⟨3, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 432 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 433 :=
  ⟨3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 434 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 435 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 436 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 437 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 438 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 439 :=
  ⟨19, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 440 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 441 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 442 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 443 :=
  ⟨3, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 444 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 445 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 446 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 447 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 448 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 449 :=
  ⟨11, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 450 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 451 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 452 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 453 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 454 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 455 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 456 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 457 :=
  ⟨3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 458 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 459 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 460 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 461 :=
  ⟨3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 462 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 463 :=
  ⟨7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 464 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 465 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 466 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 467 :=
  ⟨5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 468 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 469 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 470 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 471 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 472 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 473 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 474 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 475 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 476 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 477 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 478 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 479 :=
  ⟨5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 480 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 481 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 482 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 483 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 484 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 485 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 486 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 487 :=
  ⟨3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 488 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 489 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 490 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 491 :=
  ⟨5, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 492 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 493 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 494 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 495 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 496 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 497 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 498 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 499 :=
  ⟨7, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 500 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 501 :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 502 :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 503 :=
  ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 504 :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 505 :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 506 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 507 :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 508 :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 509 :=
  ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 510 :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 511 :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 512 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 513 :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 514 :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 515 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 516 :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 517 :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 518 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 519 :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 520 :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 521 :=
  ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 522 :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 523 :=
  ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 524 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 525 :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 526 :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 527 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 528 :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 529 :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 530 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 531 :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 532 :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 533 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 534 :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 535 :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 536 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 537 :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 538 :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 539 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 540 :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 541 :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 542 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 543 :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 544 :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 545 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 546 :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 547 :=
  ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 548 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 549 :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 550 :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 551 :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 552 :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 553 :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 554 :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 555 :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 556 :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 557 :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 558 :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 559 :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 560 :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 561 :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 562 :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 563 :=
  ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 564 :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 565 :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 566 :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 567 :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 568 :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 569 :=
  ⟨29, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 570 :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 571 :=
  ⟨13, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 572 :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 573 :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 574 :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 575 :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 576 :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 577 :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 578 :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 579 :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 580 :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 581 :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 582 :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 583 :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 584 :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 585 :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 586 :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 587 :=
  ⟨3, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 588 :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 589 :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 590 :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 591 :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 592 :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 593 :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 594 :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 595 :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 596 :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 597 :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 598 :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 599 :=
  ⟨5, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * 600 :=
  absurd hp (by norm_num)
private theorem exists_block_4_23 (p : ℕ) (hlo : 4 ≤ p) (hhi : p ≤ 23) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_4 hp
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
private theorem exists_block_24_43 (p : ℕ) (hlo : 24 ≤ p) (hhi : p ≤ 43) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_24 hp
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
private theorem exists_block_44_63 (p : ℕ) (hlo : 44 ≤ p) (hhi : p ≤ 63) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_44 hp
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
private theorem exists_block_64_83 (p : ℕ) (hlo : 64 ≤ p) (hhi : p ≤ 83) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_64 hp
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
private theorem exists_block_84_103 (p : ℕ) (hlo : 84 ≤ p) (hhi : p ≤ 103) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_84 hp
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
private theorem exists_block_104_123 (p : ℕ) (hlo : 104 ≤ p) (hhi : p ≤ 123) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_104 hp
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
private theorem exists_block_124_143 (p : ℕ) (hlo : 124 ≤ p) (hhi : p ≤ 143) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_124 hp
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
private theorem exists_block_144_163 (p : ℕ) (hlo : 144 ≤ p) (hhi : p ≤ 163) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_144 hp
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
  · exact exists_155 hp
  · exact exists_156 hp
  · exact exists_157 hp
  · exact exists_158 hp
  · exact exists_159 hp
  · exact exists_160 hp
  · exact exists_161 hp
  · exact exists_162 hp
  · exact exists_163 hp
private theorem exists_block_164_183 (p : ℕ) (hlo : 164 ≤ p) (hhi : p ≤ 183) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_164 hp
  · exact exists_165 hp
  · exact exists_166 hp
  · exact exists_167 hp
  · exact exists_168 hp
  · exact exists_169 hp
  · exact exists_170 hp
  · exact exists_171 hp
  · exact exists_172 hp
  · exact exists_173 hp
  · exact exists_174 hp
  · exact exists_175 hp
  · exact exists_176 hp
  · exact exists_177 hp
  · exact exists_178 hp
  · exact exists_179 hp
  · exact exists_180 hp
  · exact exists_181 hp
  · exact exists_182 hp
  · exact exists_183 hp
private theorem exists_block_184_203 (p : ℕ) (hlo : 184 ≤ p) (hhi : p ≤ 203) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_184 hp
  · exact exists_185 hp
  · exact exists_186 hp
  · exact exists_187 hp
  · exact exists_188 hp
  · exact exists_189 hp
  · exact exists_190 hp
  · exact exists_191 hp
  · exact exists_192 hp
  · exact exists_193 hp
  · exact exists_194 hp
  · exact exists_195 hp
  · exact exists_196 hp
  · exact exists_197 hp
  · exact exists_198 hp
  · exact exists_199 hp
  · exact exists_200 hp
  · exact exists_201 hp
  · exact exists_202 hp
  · exact exists_203 hp
private theorem exists_block_204_223 (p : ℕ) (hlo : 204 ≤ p) (hhi : p ≤ 223) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_204 hp
  · exact exists_205 hp
  · exact exists_206 hp
  · exact exists_207 hp
  · exact exists_208 hp
  · exact exists_209 hp
  · exact exists_210 hp
  · exact exists_211 hp
  · exact exists_212 hp
  · exact exists_213 hp
  · exact exists_214 hp
  · exact exists_215 hp
  · exact exists_216 hp
  · exact exists_217 hp
  · exact exists_218 hp
  · exact exists_219 hp
  · exact exists_220 hp
  · exact exists_221 hp
  · exact exists_222 hp
  · exact exists_223 hp
private theorem exists_block_224_243 (p : ℕ) (hlo : 224 ≤ p) (hhi : p ≤ 243) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_224 hp
  · exact exists_225 hp
  · exact exists_226 hp
  · exact exists_227 hp
  · exact exists_228 hp
  · exact exists_229 hp
  · exact exists_230 hp
  · exact exists_231 hp
  · exact exists_232 hp
  · exact exists_233 hp
  · exact exists_234 hp
  · exact exists_235 hp
  · exact exists_236 hp
  · exact exists_237 hp
  · exact exists_238 hp
  · exact exists_239 hp
  · exact exists_240 hp
  · exact exists_241 hp
  · exact exists_242 hp
  · exact exists_243 hp
private theorem exists_block_244_263 (p : ℕ) (hlo : 244 ≤ p) (hhi : p ≤ 263) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_244 hp
  · exact exists_245 hp
  · exact exists_246 hp
  · exact exists_247 hp
  · exact exists_248 hp
  · exact exists_249 hp
  · exact exists_250 hp
  · exact exists_251 hp
  · exact exists_252 hp
  · exact exists_253 hp
  · exact exists_254 hp
  · exact exists_255 hp
  · exact exists_256 hp
  · exact exists_257 hp
  · exact exists_258 hp
  · exact exists_259 hp
  · exact exists_260 hp
  · exact exists_261 hp
  · exact exists_262 hp
  · exact exists_263 hp
private theorem exists_block_264_283 (p : ℕ) (hlo : 264 ≤ p) (hhi : p ≤ 283) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_264 hp
  · exact exists_265 hp
  · exact exists_266 hp
  · exact exists_267 hp
  · exact exists_268 hp
  · exact exists_269 hp
  · exact exists_270 hp
  · exact exists_271 hp
  · exact exists_272 hp
  · exact exists_273 hp
  · exact exists_274 hp
  · exact exists_275 hp
  · exact exists_276 hp
  · exact exists_277 hp
  · exact exists_278 hp
  · exact exists_279 hp
  · exact exists_280 hp
  · exact exists_281 hp
  · exact exists_282 hp
  · exact exists_283 hp
private theorem exists_block_284_303 (p : ℕ) (hlo : 284 ≤ p) (hhi : p ≤ 303) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_284 hp
  · exact exists_285 hp
  · exact exists_286 hp
  · exact exists_287 hp
  · exact exists_288 hp
  · exact exists_289 hp
  · exact exists_290 hp
  · exact exists_291 hp
  · exact exists_292 hp
  · exact exists_293 hp
  · exact exists_294 hp
  · exact exists_295 hp
  · exact exists_296 hp
  · exact exists_297 hp
  · exact exists_298 hp
  · exact exists_299 hp
  · exact exists_300 hp
  · exact exists_301 hp
  · exact exists_302 hp
  · exact exists_303 hp
private theorem exists_block_304_323 (p : ℕ) (hlo : 304 ≤ p) (hhi : p ≤ 323) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_304 hp
  · exact exists_305 hp
  · exact exists_306 hp
  · exact exists_307 hp
  · exact exists_308 hp
  · exact exists_309 hp
  · exact exists_310 hp
  · exact exists_311 hp
  · exact exists_312 hp
  · exact exists_313 hp
  · exact exists_314 hp
  · exact exists_315 hp
  · exact exists_316 hp
  · exact exists_317 hp
  · exact exists_318 hp
  · exact exists_319 hp
  · exact exists_320 hp
  · exact exists_321 hp
  · exact exists_322 hp
  · exact exists_323 hp
private theorem exists_block_324_343 (p : ℕ) (hlo : 324 ≤ p) (hhi : p ≤ 343) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_324 hp
  · exact exists_325 hp
  · exact exists_326 hp
  · exact exists_327 hp
  · exact exists_328 hp
  · exact exists_329 hp
  · exact exists_330 hp
  · exact exists_331 hp
  · exact exists_332 hp
  · exact exists_333 hp
  · exact exists_334 hp
  · exact exists_335 hp
  · exact exists_336 hp
  · exact exists_337 hp
  · exact exists_338 hp
  · exact exists_339 hp
  · exact exists_340 hp
  · exact exists_341 hp
  · exact exists_342 hp
  · exact exists_343 hp
private theorem exists_block_344_363 (p : ℕ) (hlo : 344 ≤ p) (hhi : p ≤ 363) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_344 hp
  · exact exists_345 hp
  · exact exists_346 hp
  · exact exists_347 hp
  · exact exists_348 hp
  · exact exists_349 hp
  · exact exists_350 hp
  · exact exists_351 hp
  · exact exists_352 hp
  · exact exists_353 hp
  · exact exists_354 hp
  · exact exists_355 hp
  · exact exists_356 hp
  · exact exists_357 hp
  · exact exists_358 hp
  · exact exists_359 hp
  · exact exists_360 hp
  · exact exists_361 hp
  · exact exists_362 hp
  · exact exists_363 hp
private theorem exists_block_364_383 (p : ℕ) (hlo : 364 ≤ p) (hhi : p ≤ 383) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_364 hp
  · exact exists_365 hp
  · exact exists_366 hp
  · exact exists_367 hp
  · exact exists_368 hp
  · exact exists_369 hp
  · exact exists_370 hp
  · exact exists_371 hp
  · exact exists_372 hp
  · exact exists_373 hp
  · exact exists_374 hp
  · exact exists_375 hp
  · exact exists_376 hp
  · exact exists_377 hp
  · exact exists_378 hp
  · exact exists_379 hp
  · exact exists_380 hp
  · exact exists_381 hp
  · exact exists_382 hp
  · exact exists_383 hp
private theorem exists_block_384_403 (p : ℕ) (hlo : 384 ≤ p) (hhi : p ≤ 403) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_384 hp
  · exact exists_385 hp
  · exact exists_386 hp
  · exact exists_387 hp
  · exact exists_388 hp
  · exact exists_389 hp
  · exact exists_390 hp
  · exact exists_391 hp
  · exact exists_392 hp
  · exact exists_393 hp
  · exact exists_394 hp
  · exact exists_395 hp
  · exact exists_396 hp
  · exact exists_397 hp
  · exact exists_398 hp
  · exact exists_399 hp
  · exact exists_400 hp
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
private theorem exists_block_404_423 (p : ℕ) (hlo : 404 ≤ p) (hhi : p ≤ 423) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
private theorem exists_block_424_443 (p : ℕ) (hlo : 424 ≤ p) (hhi : p ≤ 443) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
private theorem exists_block_444_463 (p : ℕ) (hlo : 444 ≤ p) (hhi : p ≤ 463) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
private theorem exists_block_464_483 (p : ℕ) (hlo : 464 ≤ p) (hhi : p ≤ 483) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
private theorem exists_block_484_503 (p : ℕ) (hlo : 484 ≤ p) (hhi : p ≤ 503) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
private theorem exists_block_504_523 (p : ℕ) (hlo : 504 ≤ p) (hhi : p ≤ 523) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
private theorem exists_block_524_543 (p : ℕ) (hlo : 524 ≤ p) (hhi : p ≤ 543) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
private theorem exists_block_544_563 (p : ℕ) (hlo : 544 ≤ p) (hhi : p ≤ 563) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp
  · exact exists_551 hp
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
private theorem exists_block_564_583 (p : ℕ) (hlo : 564 ≤ p) (hhi : p ≤ 583) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
  · exact exists_571 hp
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
private theorem exists_block_584_600 (p : ℕ) (hlo : 584 ≤ p) (hhi : p ≤ 600) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  interval_cases p
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
  · exact exists_591 hp
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp

private theorem exists_of_range (p : ℕ) (hlo : 4 ≤ p) (hN : p ≤ 600) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  rcases Nat.lt_or_ge p 24 with h24 | h24
  · exact exists_block_4_23 p hlo (Nat.lt_succ_iff.mp h24) hp
  rcases Nat.lt_or_ge p 44 with h44 | h44
  · exact exists_block_24_43 p h24 (Nat.lt_succ_iff.mp h44) hp
  rcases Nat.lt_or_ge p 64 with h64 | h64
  · exact exists_block_44_63 p h44 (Nat.lt_succ_iff.mp h64) hp
  rcases Nat.lt_or_ge p 84 with h84 | h84
  · exact exists_block_64_83 p h64 (Nat.lt_succ_iff.mp h84) hp
  rcases Nat.lt_or_ge p 104 with h104 | h104
  · exact exists_block_84_103 p h84 (Nat.lt_succ_iff.mp h104) hp
  rcases Nat.lt_or_ge p 124 with h124 | h124
  · exact exists_block_104_123 p h104 (Nat.lt_succ_iff.mp h124) hp
  rcases Nat.lt_or_ge p 144 with h144 | h144
  · exact exists_block_124_143 p h124 (Nat.lt_succ_iff.mp h144) hp
  rcases Nat.lt_or_ge p 164 with h164 | h164
  · exact exists_block_144_163 p h144 (Nat.lt_succ_iff.mp h164) hp
  rcases Nat.lt_or_ge p 184 with h184 | h184
  · exact exists_block_164_183 p h164 (Nat.lt_succ_iff.mp h184) hp
  rcases Nat.lt_or_ge p 204 with h204 | h204
  · exact exists_block_184_203 p h184 (Nat.lt_succ_iff.mp h204) hp
  rcases Nat.lt_or_ge p 224 with h224 | h224
  · exact exists_block_204_223 p h204 (Nat.lt_succ_iff.mp h224) hp
  rcases Nat.lt_or_ge p 244 with h244 | h244
  · exact exists_block_224_243 p h224 (Nat.lt_succ_iff.mp h244) hp
  rcases Nat.lt_or_ge p 264 with h264 | h264
  · exact exists_block_244_263 p h244 (Nat.lt_succ_iff.mp h264) hp
  rcases Nat.lt_or_ge p 284 with h284 | h284
  · exact exists_block_264_283 p h264 (Nat.lt_succ_iff.mp h284) hp
  rcases Nat.lt_or_ge p 304 with h304 | h304
  · exact exists_block_284_303 p h284 (Nat.lt_succ_iff.mp h304) hp
  rcases Nat.lt_or_ge p 324 with h324 | h324
  · exact exists_block_304_323 p h304 (Nat.lt_succ_iff.mp h324) hp
  rcases Nat.lt_or_ge p 344 with h344 | h344
  · exact exists_block_324_343 p h324 (Nat.lt_succ_iff.mp h344) hp
  rcases Nat.lt_or_ge p 364 with h364 | h364
  · exact exists_block_344_363 p h344 (Nat.lt_succ_iff.mp h364) hp
  rcases Nat.lt_or_ge p 384 with h384 | h384
  · exact exists_block_364_383 p h364 (Nat.lt_succ_iff.mp h384) hp
  rcases Nat.lt_or_ge p 404 with h404 | h404
  · exact exists_block_384_403 p h384 (Nat.lt_succ_iff.mp h404) hp
  rcases Nat.lt_or_ge p 424 with h424 | h424
  · exact exists_block_404_423 p h404 (Nat.lt_succ_iff.mp h424) hp
  rcases Nat.lt_or_ge p 444 with h444 | h444
  · exact exists_block_424_443 p h424 (Nat.lt_succ_iff.mp h444) hp
  rcases Nat.lt_or_ge p 464 with h464 | h464
  · exact exists_block_444_463 p h444 (Nat.lt_succ_iff.mp h464) hp
  rcases Nat.lt_or_ge p 484 with h484 | h484
  · exact exists_block_464_483 p h464 (Nat.lt_succ_iff.mp h484) hp
  rcases Nat.lt_or_ge p 504 with h504 | h504
  · exact exists_block_484_503 p h484 (Nat.lt_succ_iff.mp h504) hp
  rcases Nat.lt_or_ge p 524 with h524 | h524
  · exact exists_block_504_523 p h504 (Nat.lt_succ_iff.mp h524) hp
  rcases Nat.lt_or_ge p 544 with h544 | h544
  · exact exists_block_524_543 p h524 (Nat.lt_succ_iff.mp h544) hp
  rcases Nat.lt_or_ge p 564 with h564 | h564
  · exact exists_block_544_563 p h544 (Nat.lt_succ_iff.mp h564) hp
  rcases Nat.lt_or_ge p 584 with h584 | h584
  · exact exists_block_564_583 p h564 (Nat.lt_succ_iff.mp h584) hp
  exact exists_block_584_600 p h584 hN hp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 ≤ 2 * p → p ≤ 600 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 600 < p → 2 * p ≤ 4000000000000000000 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p

theorem H1_holds : H1 := by
  intro p hp hlo hhi
  exact exists_of_range p (by omega) hhi hp

theorem main : H1 → H2 → OMA.R_oeis_a395056_R1_H1_R1.H2 := by
  intro h1 h2 p hp hlo hhi
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p hp h hhi
  · exact h1 p hp hlo h

end OMA.R_oeis_a395056_R1_H1_R1_H2_R1
