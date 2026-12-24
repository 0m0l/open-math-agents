import OMAReductions.R_oeis_a248568_R1
import Mathlib

/-
  Explicit Goldbach witnesses for primes p ≤ 500 of H2 of oeis-a248568.R1.
  The leftover is the same statement for primes p > 500.
-/

namespace OMA.R_oeis_a248568_R1_H2_R1

private theorem exists_0 (hp : Nat.Prime 0) (hnp : ¬ (2 * 0 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 0 :=
  absurd hp (by norm_num)
private theorem exists_1 (hp : Nat.Prime 1) (hnp : ¬ (2 * 1 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1 :=
  absurd hp (by norm_num)
private theorem exists_2 (hp : Nat.Prime 2) (hnp : ¬ (2 * 2 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 2 :=
  absurd (by norm_num) hnp
private theorem exists_3 (hp : Nat.Prime 3) (hnp : ¬ (2 * 3 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 3 :=
  absurd (by norm_num) hnp
private theorem exists_4 (hp : Nat.Prime 4) (hnp : ¬ (2 * 4 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 4 :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) (hnp : ¬ (2 * 5 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 5 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) (hnp : ¬ (2 * 6 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 6 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (hnp : ¬ (2 * 7 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 7 :=
  absurd (by norm_num) hnp
private theorem exists_8 (hp : Nat.Prime 8) (hnp : ¬ (2 * 8 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 8 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (hnp : ¬ (2 * 9 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 9 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (hnp : ¬ (2 * 10 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 10 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (hnp : ¬ (2 * 11 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 11 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) (hnp : ¬ (2 * 12 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 12 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (hnp : ¬ (2 * 13 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 13 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) (hnp : ¬ (2 * 14 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 14 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (hnp : ¬ (2 * 15 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 15 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (hnp : ¬ (2 * 16 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 16 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (hnp : ¬ (2 * 17 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 17 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) (hnp : ¬ (2 * 18 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 18 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (hnp : ¬ (2 * 19 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 19 :=
  absurd (by norm_num) hnp
private theorem exists_20 (hp : Nat.Prime 20) (hnp : ¬ (2 * 20 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 20 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (hnp : ¬ (2 * 21 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 21 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (hnp : ¬ (2 * 22 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 22 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (hnp : ¬ (2 * 23 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 23 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) (hnp : ¬ (2 * 24 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 24 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (hnp : ¬ (2 * 25 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 25 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (hnp : ¬ (2 * 26 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 26 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (hnp : ¬ (2 * 27 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 27 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (hnp : ¬ (2 * 28 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 28 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (hnp : ¬ (2 * 29 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 29 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) (hnp : ¬ (2 * 30 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 30 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (hnp : ¬ (2 * 31 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 31 :=
  absurd (by norm_num) hnp
private theorem exists_32 (hp : Nat.Prime 32) (hnp : ¬ (2 * 32 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 32 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (hnp : ¬ (2 * 33 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 33 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (hnp : ¬ (2 * 34 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 34 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (hnp : ¬ (2 * 35 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 35 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (hnp : ¬ (2 * 36 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 36 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (hnp : ¬ (2 * 37 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 37 :=
  absurd (by norm_num) hnp
private theorem exists_38 (hp : Nat.Prime 38) (hnp : ¬ (2 * 38 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 38 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (hnp : ¬ (2 * 39 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 39 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (hnp : ¬ (2 * 40 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 40 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (hnp : ¬ (2 * 41 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 41 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) (hnp : ¬ (2 * 42 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 42 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (hnp : ¬ (2 * 43 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 43 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) (hnp : ¬ (2 * 44 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 44 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (hnp : ¬ (2 * 45 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 45 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (hnp : ¬ (2 * 46 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 46 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (hnp : ¬ (2 * 47 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 47 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (hnp : ¬ (2 * 48 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 48 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (hnp : ¬ (2 * 49 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 49 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (hnp : ¬ (2 * 50 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 50 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (hnp : ¬ (2 * 51 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 51 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (hnp : ¬ (2 * 52 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 52 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (hnp : ¬ (2 * 53 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 53 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) (hnp : ¬ (2 * 54 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 54 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (hnp : ¬ (2 * 55 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 55 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (hnp : ¬ (2 * 56 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 56 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (hnp : ¬ (2 * 57 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 57 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (hnp : ¬ (2 * 58 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 58 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (hnp : ¬ (2 * 59 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 59 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (hnp : ¬ (2 * 60 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 60 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (hnp : ¬ (2 * 61 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 61 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) (hnp : ¬ (2 * 62 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 62 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (hnp : ¬ (2 * 63 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 63 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (hnp : ¬ (2 * 64 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 64 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (hnp : ¬ (2 * 65 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 65 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (hnp : ¬ (2 * 66 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 66 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (hnp : ¬ (2 * 67 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 67 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) (hnp : ¬ (2 * 68 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 68 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (hnp : ¬ (2 * 69 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 69 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (hnp : ¬ (2 * 70 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 70 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (hnp : ¬ (2 * 71 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 71 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (hnp : ¬ (2 * 72 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 72 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (hnp : ¬ (2 * 73 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 73 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) (hnp : ¬ (2 * 74 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 74 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (hnp : ¬ (2 * 75 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 75 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (hnp : ¬ (2 * 76 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 76 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (hnp : ¬ (2 * 77 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 77 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (hnp : ¬ (2 * 78 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 78 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (hnp : ¬ (2 * 79 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 79 :=
  absurd (by norm_num) hnp
private theorem exists_80 (hp : Nat.Prime 80) (hnp : ¬ (2 * 80 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 80 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (hnp : ¬ (2 * 81 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 81 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (hnp : ¬ (2 * 82 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 82 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (hnp : ¬ (2 * 83 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 83 :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) (hnp : ¬ (2 * 84 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 84 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (hnp : ¬ (2 * 85 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 85 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (hnp : ¬ (2 * 86 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 86 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (hnp : ¬ (2 * 87 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 87 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (hnp : ¬ (2 * 88 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 88 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (hnp : ¬ (2 * 89 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 89 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (hnp : ¬ (2 * 90 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 90 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (hnp : ¬ (2 * 91 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 91 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (hnp : ¬ (2 * 92 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 92 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (hnp : ¬ (2 * 93 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 93 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (hnp : ¬ (2 * 94 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 94 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (hnp : ¬ (2 * 95 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 95 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (hnp : ¬ (2 * 96 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 96 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (hnp : ¬ (2 * 97 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 97 :=
  absurd (by norm_num) hnp
private theorem exists_98 (hp : Nat.Prime 98) (hnp : ¬ (2 * 98 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 98 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (hnp : ¬ (2 * 99 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 99 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (hnp : ¬ (2 * 100 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 100 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (hnp : ¬ (2 * 101 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 101 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (hnp : ¬ (2 * 102 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (hnp : ¬ (2 * 103 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 103 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) (hnp : ¬ (2 * 104 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (hnp : ¬ (2 * 105 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (hnp : ¬ (2 * 106 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (hnp : ¬ (2 * 107 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 107 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (hnp : ¬ (2 * 108 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (hnp : ¬ (2 * 109 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 109 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) (hnp : ¬ (2 * 110 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (hnp : ¬ (2 * 111 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (hnp : ¬ (2 * 112 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (hnp : ¬ (2 * 113 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 113 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) (hnp : ¬ (2 * 114 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (hnp : ¬ (2 * 115 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (hnp : ¬ (2 * 116 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (hnp : ¬ (2 * 117 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (hnp : ¬ (2 * 118 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (hnp : ¬ (2 * 119 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (hnp : ¬ (2 * 120 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (hnp : ¬ (2 * 121 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (hnp : ¬ (2 * 122 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (hnp : ¬ (2 * 123 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (hnp : ¬ (2 * 124 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (hnp : ¬ (2 * 125 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (hnp : ¬ (2 * 126 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (hnp : ¬ (2 * 127 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 127 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) (hnp : ¬ (2 * 128 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (hnp : ¬ (2 * 129 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (hnp : ¬ (2 * 130 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (hnp : ¬ (2 * 131 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (hnp : ¬ (2 * 132 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (hnp : ¬ (2 * 133 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (hnp : ¬ (2 * 134 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (hnp : ¬ (2 * 135 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (hnp : ¬ (2 * 136 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (hnp : ¬ (2 * 137 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 137 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (hnp : ¬ (2 * 138 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (hnp : ¬ (2 * 139 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 139 :=
  absurd (by norm_num) hnp
private theorem exists_140 (hp : Nat.Prime 140) (hnp : ¬ (2 * 140 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (hnp : ¬ (2 * 141 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (hnp : ¬ (2 * 142 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (hnp : ¬ (2 * 143 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (hnp : ¬ (2 * 144 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (hnp : ¬ (2 * 145 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (hnp : ¬ (2 * 146 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (hnp : ¬ (2 * 147 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (hnp : ¬ (2 * 148 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (hnp : ¬ (2 * 149 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (hnp : ¬ (2 * 150 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (hnp : ¬ (2 * 151 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 151 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) (hnp : ¬ (2 * 152 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (hnp : ¬ (2 * 153 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (hnp : ¬ (2 * 154 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 154 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (hnp : ¬ (2 * 155 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 155 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (hnp : ¬ (2 * 156 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 156 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) (hnp : ¬ (2 * 157 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 157 :=
  absurd (by norm_num) hnp
private theorem exists_158 (hp : Nat.Prime 158) (hnp : ¬ (2 * 158 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 158 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (hnp : ¬ (2 * 159 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 159 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (hnp : ¬ (2 * 160 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 160 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (hnp : ¬ (2 * 161 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 161 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (hnp : ¬ (2 * 162 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 162 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) (hnp : ¬ (2 * 163 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 163 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) (hnp : ¬ (2 * 164 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 164 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (hnp : ¬ (2 * 165 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 165 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (hnp : ¬ (2 * 166 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 166 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) (hnp : ¬ (2 * 167 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 167 :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) (hnp : ¬ (2 * 168 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 168 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (hnp : ¬ (2 * 169 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 169 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (hnp : ¬ (2 * 170 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 170 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (hnp : ¬ (2 * 171 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 171 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (hnp : ¬ (2 * 172 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 172 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) (hnp : ¬ (2 * 173 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 173 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (hnp : ¬ (2 * 174 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 174 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (hnp : ¬ (2 * 175 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 175 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (hnp : ¬ (2 * 176 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 176 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (hnp : ¬ (2 * 177 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 177 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (hnp : ¬ (2 * 178 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 178 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) (hnp : ¬ (2 * 179 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 179 :=
  ⟨5, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) (hnp : ¬ (2 * 180 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 180 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) (hnp : ¬ (2 * 181 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 181 :=
  ⟨3, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) (hnp : ¬ (2 * 182 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 182 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (hnp : ¬ (2 * 183 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 183 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (hnp : ¬ (2 * 184 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 184 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (hnp : ¬ (2 * 185 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 185 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (hnp : ¬ (2 * 186 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 186 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (hnp : ¬ (2 * 187 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 187 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (hnp : ¬ (2 * 188 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 188 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (hnp : ¬ (2 * 189 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 189 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (hnp : ¬ (2 * 190 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 190 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) (hnp : ¬ (2 * 191 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 191 :=
  ⟨3, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) (hnp : ¬ (2 * 192 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 192 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) (hnp : ¬ (2 * 193 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 193 :=
  ⟨3, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) (hnp : ¬ (2 * 194 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 194 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (hnp : ¬ (2 * 195 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 195 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (hnp : ¬ (2 * 196 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 196 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) (hnp : ¬ (2 * 197 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 197 :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (hnp : ¬ (2 * 198 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 198 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) (hnp : ¬ (2 * 199 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 199 :=
  absurd (by norm_num) hnp
private theorem exists_200 (hp : Nat.Prime 200) (hnp : ¬ (2 * 200 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 200 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) (hnp : ¬ (2 * 201 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 201 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) (hnp : ¬ (2 * 202 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 202 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) (hnp : ¬ (2 * 203 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 203 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) (hnp : ¬ (2 * 204 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 204 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) (hnp : ¬ (2 * 205 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 205 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) (hnp : ¬ (2 * 206 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 206 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) (hnp : ¬ (2 * 207 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 207 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) (hnp : ¬ (2 * 208 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 208 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) (hnp : ¬ (2 * 209 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 209 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) (hnp : ¬ (2 * 210 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 210 :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) (hnp : ¬ (2 * 211 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 211 :=
  absurd (by norm_num) hnp
private theorem exists_212 (hp : Nat.Prime 212) (hnp : ¬ (2 * 212 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 212 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) (hnp : ¬ (2 * 213 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 213 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) (hnp : ¬ (2 * 214 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 214 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) (hnp : ¬ (2 * 215 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 215 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) (hnp : ¬ (2 * 216 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 216 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) (hnp : ¬ (2 * 217 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 217 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) (hnp : ¬ (2 * 218 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 218 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) (hnp : ¬ (2 * 219 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 219 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) (hnp : ¬ (2 * 220 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 220 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) (hnp : ¬ (2 * 221 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 221 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) (hnp : ¬ (2 * 222 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 222 :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) (hnp : ¬ (2 * 223 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 223 :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) (hnp : ¬ (2 * 224 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 224 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) (hnp : ¬ (2 * 225 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 225 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) (hnp : ¬ (2 * 226 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 226 :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) (hnp : ¬ (2 * 227 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 227 :=
  ⟨5, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) (hnp : ¬ (2 * 228 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 228 :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) (hnp : ¬ (2 * 229 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 229 :=
  absurd (by norm_num) hnp
private theorem exists_230 (hp : Nat.Prime 230) (hnp : ¬ (2 * 230 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 230 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) (hnp : ¬ (2 * 231 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 231 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) (hnp : ¬ (2 * 232 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 232 :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) (hnp : ¬ (2 * 233 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 233 :=
  ⟨3, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) (hnp : ¬ (2 * 234 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 234 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) (hnp : ¬ (2 * 235 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 235 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) (hnp : ¬ (2 * 236 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 236 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) (hnp : ¬ (2 * 237 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 237 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) (hnp : ¬ (2 * 238 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 238 :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) (hnp : ¬ (2 * 239 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 239 :=
  ⟨11, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) (hnp : ¬ (2 * 240 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 240 :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) (hnp : ¬ (2 * 241 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 241 :=
  ⟨3, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hp : Nat.Prime 242) (hnp : ¬ (2 * 242 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 242 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) (hnp : ¬ (2 * 243 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 243 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) (hnp : ¬ (2 * 244 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 244 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) (hnp : ¬ (2 * 245 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 245 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) (hnp : ¬ (2 * 246 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 246 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) (hnp : ¬ (2 * 247 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 247 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) (hnp : ¬ (2 * 248 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 248 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) (hnp : ¬ (2 * 249 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 249 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) (hnp : ¬ (2 * 250 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 250 :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) (hnp : ¬ (2 * 251 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 251 :=
  ⟨3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) (hnp : ¬ (2 * 252 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 252 :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) (hnp : ¬ (2 * 253 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 253 :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) (hnp : ¬ (2 * 254 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 254 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) (hnp : ¬ (2 * 255 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 255 :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) (hnp : ¬ (2 * 256 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 256 :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) (hnp : ¬ (2 * 257 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 257 :=
  ⟨5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) (hnp : ¬ (2 * 258 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 258 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) (hnp : ¬ (2 * 259 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 259 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) (hnp : ¬ (2 * 260 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 260 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) (hnp : ¬ (2 * 261 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 261 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) (hnp : ¬ (2 * 262 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 262 :=
  absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) (hnp : ¬ (2 * 263 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 263 :=
  ⟨3, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) (hnp : ¬ (2 * 264 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 264 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) (hnp : ¬ (2 * 265 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 265 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) (hnp : ¬ (2 * 266 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 266 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) (hnp : ¬ (2 * 267 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 267 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) (hnp : ¬ (2 * 268 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 268 :=
  absurd hp (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) (hnp : ¬ (2 * 269 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 269 :=
  ⟨17, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) (hnp : ¬ (2 * 270 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 270 :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) (hnp : ¬ (2 * 271 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 271 :=
  absurd (by norm_num) hnp
private theorem exists_272 (hp : Nat.Prime 272) (hnp : ¬ (2 * 272 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 272 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) (hnp : ¬ (2 * 273 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 273 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) (hnp : ¬ (2 * 274 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 274 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) (hnp : ¬ (2 * 275 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 275 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) (hnp : ¬ (2 * 276 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 276 :=
  absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) (hnp : ¬ (2 * 277 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 277 :=
  ⟨7, 547, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) (hnp : ¬ (2 * 278 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 278 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) (hnp : ¬ (2 * 279 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 279 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) (hnp : ¬ (2 * 280 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 280 :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) (hnp : ¬ (2 * 281 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 281 :=
  ⟨5, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) (hnp : ¬ (2 * 282 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 282 :=
  absurd hp (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) (hnp : ¬ (2 * 283 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 283 :=
  ⟨3, 563, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hp : Nat.Prime 284) (hnp : ¬ (2 * 284 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 284 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) (hnp : ¬ (2 * 285 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 285 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) (hnp : ¬ (2 * 286 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 286 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) (hnp : ¬ (2 * 287 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 287 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) (hnp : ¬ (2 * 288 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 288 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) (hnp : ¬ (2 * 289 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 289 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) (hnp : ¬ (2 * 290 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 290 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) (hnp : ¬ (2 * 291 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 291 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) (hnp : ¬ (2 * 292 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 292 :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) (hnp : ¬ (2 * 293 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 293 :=
  ⟨17, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) (hnp : ¬ (2 * 294 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 294 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) (hnp : ¬ (2 * 295 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 295 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) (hnp : ¬ (2 * 296 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 296 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) (hnp : ¬ (2 * 297 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 297 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) (hnp : ¬ (2 * 298 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 298 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) (hnp : ¬ (2 * 299 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 299 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) (hnp : ¬ (2 * 300 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 300 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) (hnp : ¬ (2 * 301 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 301 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (hnp : ¬ (2 * 302 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 302 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) (hnp : ¬ (2 * 303 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 303 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) (hnp : ¬ (2 * 304 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 304 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) (hnp : ¬ (2 * 305 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 305 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (hnp : ¬ (2 * 306 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 306 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) (hnp : ¬ (2 * 307 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 307 :=
  absurd (by norm_num) hnp
private theorem exists_308 (hp : Nat.Prime 308) (hnp : ¬ (2 * 308 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 308 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) (hnp : ¬ (2 * 309 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 309 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (hnp : ¬ (2 * 310 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 310 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) (hnp : ¬ (2 * 311 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 311 :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) (hnp : ¬ (2 * 312 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 312 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) (hnp : ¬ (2 * 313 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 313 :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) (hnp : ¬ (2 * 314 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 314 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) (hnp : ¬ (2 * 315 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 315 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) (hnp : ¬ (2 * 316 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 316 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) (hnp : ¬ (2 * 317 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 317 :=
  ⟨3, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) (hnp : ¬ (2 * 318 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 318 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) (hnp : ¬ (2 * 319 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 319 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) (hnp : ¬ (2 * 320 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 320 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) (hnp : ¬ (2 * 321 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 321 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (hnp : ¬ (2 * 322 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 322 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) (hnp : ¬ (2 * 323 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 323 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) (hnp : ¬ (2 * 324 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 324 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) (hnp : ¬ (2 * 325 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 325 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (hnp : ¬ (2 * 326 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 326 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) (hnp : ¬ (2 * 327 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 327 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) (hnp : ¬ (2 * 328 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 328 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) (hnp : ¬ (2 * 329 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 329 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (hnp : ¬ (2 * 330 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 330 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) (hnp : ¬ (2 * 331 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 331 :=
  absurd (by norm_num) hnp
private theorem exists_332 (hp : Nat.Prime 332) (hnp : ¬ (2 * 332 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 332 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) (hnp : ¬ (2 * 333 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 333 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (hnp : ¬ (2 * 334 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 334 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) (hnp : ¬ (2 * 335 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 335 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) (hnp : ¬ (2 * 336 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 336 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) (hnp : ¬ (2 * 337 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 337 :=
  absurd (by norm_num) hnp
private theorem exists_338 (hp : Nat.Prime 338) (hnp : ¬ (2 * 338 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 338 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) (hnp : ¬ (2 * 339 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 339 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) (hnp : ¬ (2 * 340 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 340 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) (hnp : ¬ (2 * 341 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 341 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (hnp : ¬ (2 * 342 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 342 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) (hnp : ¬ (2 * 343 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 343 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) (hnp : ¬ (2 * 344 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 344 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) (hnp : ¬ (2 * 345 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 345 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (hnp : ¬ (2 * 346 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 346 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) (hnp : ¬ (2 * 347 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 347 :=
  ⟨3, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) (hnp : ¬ (2 * 348 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 348 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) (hnp : ¬ (2 * 349 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 349 :=
  ⟨7, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) (hnp : ¬ (2 * 350 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 350 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) (hnp : ¬ (2 * 351 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 351 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) (hnp : ¬ (2 * 352 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 352 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) (hnp : ¬ (2 * 353 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 353 :=
  ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) (hnp : ¬ (2 * 354 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 354 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) (hnp : ¬ (2 * 355 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 355 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) (hnp : ¬ (2 * 356 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 356 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) (hnp : ¬ (2 * 357 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 357 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (hnp : ¬ (2 * 358 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 358 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) (hnp : ¬ (2 * 359 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 359 :=
  ⟨17, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) (hnp : ¬ (2 * 360 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 360 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) (hnp : ¬ (2 * 361 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 361 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (hnp : ¬ (2 * 362 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 362 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) (hnp : ¬ (2 * 363 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 363 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) (hnp : ¬ (2 * 364 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 364 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) (hnp : ¬ (2 * 365 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 365 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (hnp : ¬ (2 * 366 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 366 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) (hnp : ¬ (2 * 367 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 367 :=
  absurd (by norm_num) hnp
private theorem exists_368 (hp : Nat.Prime 368) (hnp : ¬ (2 * 368 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 368 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) (hnp : ¬ (2 * 369 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 369 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (hnp : ¬ (2 * 370 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 370 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) (hnp : ¬ (2 * 371 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 371 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) (hnp : ¬ (2 * 372 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 372 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) (hnp : ¬ (2 * 373 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 373 :=
  ⟨3, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) (hnp : ¬ (2 * 374 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 374 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) (hnp : ¬ (2 * 375 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 375 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) (hnp : ¬ (2 * 376 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 376 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) (hnp : ¬ (2 * 377 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 377 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (hnp : ¬ (2 * 378 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 378 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) (hnp : ¬ (2 * 379 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 379 :=
  absurd (by norm_num) hnp
private theorem exists_380 (hp : Nat.Prime 380) (hnp : ¬ (2 * 380 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 380 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) (hnp : ¬ (2 * 381 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 381 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (hnp : ¬ (2 * 382 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 382 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) (hnp : ¬ (2 * 383 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 383 :=
  ⟨5, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) (hnp : ¬ (2 * 384 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 384 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) (hnp : ¬ (2 * 385 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 385 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (hnp : ¬ (2 * 386 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 386 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) (hnp : ¬ (2 * 387 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 387 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) (hnp : ¬ (2 * 388 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 388 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) (hnp : ¬ (2 * 389 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 389 :=
  ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) (hnp : ¬ (2 * 390 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 390 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) (hnp : ¬ (2 * 391 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 391 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) (hnp : ¬ (2 * 392 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 392 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) (hnp : ¬ (2 * 393 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 393 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (hnp : ¬ (2 * 394 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 394 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) (hnp : ¬ (2 * 395 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 395 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) (hnp : ¬ (2 * 396 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 396 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) (hnp : ¬ (2 * 397 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 397 :=
  ⟨7, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) (hnp : ¬ (2 * 398 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 398 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) (hnp : ¬ (2 * 399 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 399 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) (hnp : ¬ (2 * 400 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 400 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) (hnp : ¬ (2 * 401 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 401 :=
  ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) (hnp : ¬ (2 * 402 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 402 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) (hnp : ¬ (2 * 403 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 403 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) (hnp : ¬ (2 * 404 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 404 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) (hnp : ¬ (2 * 405 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 405 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) (hnp : ¬ (2 * 406 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 406 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) (hnp : ¬ (2 * 407 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 407 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) (hnp : ¬ (2 * 408 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 408 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) (hnp : ¬ (2 * 409 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 409 :=
  ⟨7, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) (hnp : ¬ (2 * 410 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 410 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) (hnp : ¬ (2 * 411 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 411 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) (hnp : ¬ (2 * 412 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 412 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) (hnp : ¬ (2 * 413 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 413 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) (hnp : ¬ (2 * 414 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 414 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) (hnp : ¬ (2 * 415 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 415 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) (hnp : ¬ (2 * 416 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 416 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) (hnp : ¬ (2 * 417 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 417 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) (hnp : ¬ (2 * 418 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 418 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) (hnp : ¬ (2 * 419 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 419 :=
  ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) (hnp : ¬ (2 * 420 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 420 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) (hnp : ¬ (2 * 421 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 421 :=
  ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) (hnp : ¬ (2 * 422 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 422 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) (hnp : ¬ (2 * 423 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 423 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) (hnp : ¬ (2 * 424 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 424 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) (hnp : ¬ (2 * 425 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 425 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) (hnp : ¬ (2 * 426 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 426 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) (hnp : ¬ (2 * 427 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 427 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) (hnp : ¬ (2 * 428 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 428 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) (hnp : ¬ (2 * 429 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 429 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) (hnp : ¬ (2 * 430 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 430 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) (hnp : ¬ (2 * 431 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 431 :=
  ⟨3, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) (hnp : ¬ (2 * 432 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 432 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) (hnp : ¬ (2 * 433 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 433 :=
  ⟨3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) (hnp : ¬ (2 * 434 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 434 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) (hnp : ¬ (2 * 435 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 435 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) (hnp : ¬ (2 * 436 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 436 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) (hnp : ¬ (2 * 437 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 437 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) (hnp : ¬ (2 * 438 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 438 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) (hnp : ¬ (2 * 439 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 439 :=
  absurd (by norm_num) hnp
private theorem exists_440 (hp : Nat.Prime 440) (hnp : ¬ (2 * 440 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 440 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) (hnp : ¬ (2 * 441 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 441 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) (hnp : ¬ (2 * 442 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 442 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) (hnp : ¬ (2 * 443 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 443 :=
  ⟨3, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) (hnp : ¬ (2 * 444 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 444 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) (hnp : ¬ (2 * 445 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 445 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) (hnp : ¬ (2 * 446 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 446 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) (hnp : ¬ (2 * 447 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 447 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) (hnp : ¬ (2 * 448 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 448 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) (hnp : ¬ (2 * 449 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 449 :=
  ⟨11, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) (hnp : ¬ (2 * 450 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 450 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) (hnp : ¬ (2 * 451 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 451 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) (hnp : ¬ (2 * 452 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 452 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) (hnp : ¬ (2 * 453 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 453 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) (hnp : ¬ (2 * 454 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 454 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) (hnp : ¬ (2 * 455 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 455 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) (hnp : ¬ (2 * 456 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 456 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) (hnp : ¬ (2 * 457 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 457 :=
  ⟨3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) (hnp : ¬ (2 * 458 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 458 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) (hnp : ¬ (2 * 459 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 459 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) (hnp : ¬ (2 * 460 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 460 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) (hnp : ¬ (2 * 461 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 461 :=
  ⟨3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) (hnp : ¬ (2 * 462 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 462 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) (hnp : ¬ (2 * 463 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 463 :=
  ⟨7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) (hnp : ¬ (2 * 464 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 464 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) (hnp : ¬ (2 * 465 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 465 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) (hnp : ¬ (2 * 466 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 466 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) (hnp : ¬ (2 * 467 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 467 :=
  ⟨5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) (hnp : ¬ (2 * 468 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 468 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) (hnp : ¬ (2 * 469 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 469 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) (hnp : ¬ (2 * 470 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 470 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) (hnp : ¬ (2 * 471 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 471 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) (hnp : ¬ (2 * 472 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 472 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) (hnp : ¬ (2 * 473 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 473 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) (hnp : ¬ (2 * 474 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 474 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) (hnp : ¬ (2 * 475 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 475 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) (hnp : ¬ (2 * 476 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 476 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) (hnp : ¬ (2 * 477 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 477 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) (hnp : ¬ (2 * 478 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 478 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) (hnp : ¬ (2 * 479 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 479 :=
  ⟨5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) (hnp : ¬ (2 * 480 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 480 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) (hnp : ¬ (2 * 481 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 481 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) (hnp : ¬ (2 * 482 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 482 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) (hnp : ¬ (2 * 483 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 483 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) (hnp : ¬ (2 * 484 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 484 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) (hnp : ¬ (2 * 485 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 485 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) (hnp : ¬ (2 * 486 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 486 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) (hnp : ¬ (2 * 487 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 487 :=
  ⟨3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) (hnp : ¬ (2 * 488 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 488 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) (hnp : ¬ (2 * 489 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 489 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) (hnp : ¬ (2 * 490 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 490 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) (hnp : ¬ (2 * 491 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 491 :=
  ⟨5, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) (hnp : ¬ (2 * 492 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 492 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) (hnp : ¬ (2 * 493 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 493 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) (hnp : ¬ (2 * 494 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 494 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) (hnp : ¬ (2 * 495 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 495 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) (hnp : ¬ (2 * 496 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 496 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) (hnp : ¬ (2 * 497 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 497 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) (hnp : ¬ (2 * 498 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 498 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) (hnp : ¬ (2 * 499 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 499 :=
  absurd (by norm_num) hnp
private theorem exists_500 (hp : Nat.Prime 500) (hnp : ¬ (2 * 500 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 500 :=
  absurd hp (by norm_num)
private theorem exists_block_0_19 (p : ℕ) (hlo : 0 ≤ p) (hhi : p ≤ 19) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_0 hp hnp
  · exact exists_1 hp hnp
  · exact exists_2 hp hnp
  · exact exists_3 hp hnp
  · exact exists_4 hp hnp
  · exact exists_5 hp hnp
  · exact exists_6 hp hnp
  · exact exists_7 hp hnp
  · exact exists_8 hp hnp
  · exact exists_9 hp hnp
  · exact exists_10 hp hnp
  · exact exists_11 hp hnp
  · exact exists_12 hp hnp
  · exact exists_13 hp hnp
  · exact exists_14 hp hnp
  · exact exists_15 hp hnp
  · exact exists_16 hp hnp
  · exact exists_17 hp hnp
  · exact exists_18 hp hnp
  · exact exists_19 hp hnp
private theorem exists_block_20_39 (p : ℕ) (hlo : 20 ≤ p) (hhi : p ≤ 39) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_20 hp hnp
  · exact exists_21 hp hnp
  · exact exists_22 hp hnp
  · exact exists_23 hp hnp
  · exact exists_24 hp hnp
  · exact exists_25 hp hnp
  · exact exists_26 hp hnp
  · exact exists_27 hp hnp
  · exact exists_28 hp hnp
  · exact exists_29 hp hnp
  · exact exists_30 hp hnp
  · exact exists_31 hp hnp
  · exact exists_32 hp hnp
  · exact exists_33 hp hnp
  · exact exists_34 hp hnp
  · exact exists_35 hp hnp
  · exact exists_36 hp hnp
  · exact exists_37 hp hnp
  · exact exists_38 hp hnp
  · exact exists_39 hp hnp
private theorem exists_block_40_59 (p : ℕ) (hlo : 40 ≤ p) (hhi : p ≤ 59) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_40 hp hnp
  · exact exists_41 hp hnp
  · exact exists_42 hp hnp
  · exact exists_43 hp hnp
  · exact exists_44 hp hnp
  · exact exists_45 hp hnp
  · exact exists_46 hp hnp
  · exact exists_47 hp hnp
  · exact exists_48 hp hnp
  · exact exists_49 hp hnp
  · exact exists_50 hp hnp
  · exact exists_51 hp hnp
  · exact exists_52 hp hnp
  · exact exists_53 hp hnp
  · exact exists_54 hp hnp
  · exact exists_55 hp hnp
  · exact exists_56 hp hnp
  · exact exists_57 hp hnp
  · exact exists_58 hp hnp
  · exact exists_59 hp hnp
private theorem exists_block_60_79 (p : ℕ) (hlo : 60 ≤ p) (hhi : p ≤ 79) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_60 hp hnp
  · exact exists_61 hp hnp
  · exact exists_62 hp hnp
  · exact exists_63 hp hnp
  · exact exists_64 hp hnp
  · exact exists_65 hp hnp
  · exact exists_66 hp hnp
  · exact exists_67 hp hnp
  · exact exists_68 hp hnp
  · exact exists_69 hp hnp
  · exact exists_70 hp hnp
  · exact exists_71 hp hnp
  · exact exists_72 hp hnp
  · exact exists_73 hp hnp
  · exact exists_74 hp hnp
  · exact exists_75 hp hnp
  · exact exists_76 hp hnp
  · exact exists_77 hp hnp
  · exact exists_78 hp hnp
  · exact exists_79 hp hnp
private theorem exists_block_80_99 (p : ℕ) (hlo : 80 ≤ p) (hhi : p ≤ 99) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_80 hp hnp
  · exact exists_81 hp hnp
  · exact exists_82 hp hnp
  · exact exists_83 hp hnp
  · exact exists_84 hp hnp
  · exact exists_85 hp hnp
  · exact exists_86 hp hnp
  · exact exists_87 hp hnp
  · exact exists_88 hp hnp
  · exact exists_89 hp hnp
  · exact exists_90 hp hnp
  · exact exists_91 hp hnp
  · exact exists_92 hp hnp
  · exact exists_93 hp hnp
  · exact exists_94 hp hnp
  · exact exists_95 hp hnp
  · exact exists_96 hp hnp
  · exact exists_97 hp hnp
  · exact exists_98 hp hnp
  · exact exists_99 hp hnp
private theorem exists_block_100_119 (p : ℕ) (hlo : 100 ≤ p) (hhi : p ≤ 119) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_100 hp hnp
  · exact exists_101 hp hnp
  · exact exists_102 hp hnp
  · exact exists_103 hp hnp
  · exact exists_104 hp hnp
  · exact exists_105 hp hnp
  · exact exists_106 hp hnp
  · exact exists_107 hp hnp
  · exact exists_108 hp hnp
  · exact exists_109 hp hnp
  · exact exists_110 hp hnp
  · exact exists_111 hp hnp
  · exact exists_112 hp hnp
  · exact exists_113 hp hnp
  · exact exists_114 hp hnp
  · exact exists_115 hp hnp
  · exact exists_116 hp hnp
  · exact exists_117 hp hnp
  · exact exists_118 hp hnp
  · exact exists_119 hp hnp
private theorem exists_block_120_139 (p : ℕ) (hlo : 120 ≤ p) (hhi : p ≤ 139) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_120 hp hnp
  · exact exists_121 hp hnp
  · exact exists_122 hp hnp
  · exact exists_123 hp hnp
  · exact exists_124 hp hnp
  · exact exists_125 hp hnp
  · exact exists_126 hp hnp
  · exact exists_127 hp hnp
  · exact exists_128 hp hnp
  · exact exists_129 hp hnp
  · exact exists_130 hp hnp
  · exact exists_131 hp hnp
  · exact exists_132 hp hnp
  · exact exists_133 hp hnp
  · exact exists_134 hp hnp
  · exact exists_135 hp hnp
  · exact exists_136 hp hnp
  · exact exists_137 hp hnp
  · exact exists_138 hp hnp
  · exact exists_139 hp hnp
private theorem exists_block_140_159 (p : ℕ) (hlo : 140 ≤ p) (hhi : p ≤ 159) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_140 hp hnp
  · exact exists_141 hp hnp
  · exact exists_142 hp hnp
  · exact exists_143 hp hnp
  · exact exists_144 hp hnp
  · exact exists_145 hp hnp
  · exact exists_146 hp hnp
  · exact exists_147 hp hnp
  · exact exists_148 hp hnp
  · exact exists_149 hp hnp
  · exact exists_150 hp hnp
  · exact exists_151 hp hnp
  · exact exists_152 hp hnp
  · exact exists_153 hp hnp
  · exact exists_154 hp hnp
  · exact exists_155 hp hnp
  · exact exists_156 hp hnp
  · exact exists_157 hp hnp
  · exact exists_158 hp hnp
  · exact exists_159 hp hnp
private theorem exists_block_160_179 (p : ℕ) (hlo : 160 ≤ p) (hhi : p ≤ 179) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_160 hp hnp
  · exact exists_161 hp hnp
  · exact exists_162 hp hnp
  · exact exists_163 hp hnp
  · exact exists_164 hp hnp
  · exact exists_165 hp hnp
  · exact exists_166 hp hnp
  · exact exists_167 hp hnp
  · exact exists_168 hp hnp
  · exact exists_169 hp hnp
  · exact exists_170 hp hnp
  · exact exists_171 hp hnp
  · exact exists_172 hp hnp
  · exact exists_173 hp hnp
  · exact exists_174 hp hnp
  · exact exists_175 hp hnp
  · exact exists_176 hp hnp
  · exact exists_177 hp hnp
  · exact exists_178 hp hnp
  · exact exists_179 hp hnp
private theorem exists_block_180_199 (p : ℕ) (hlo : 180 ≤ p) (hhi : p ≤ 199) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_180 hp hnp
  · exact exists_181 hp hnp
  · exact exists_182 hp hnp
  · exact exists_183 hp hnp
  · exact exists_184 hp hnp
  · exact exists_185 hp hnp
  · exact exists_186 hp hnp
  · exact exists_187 hp hnp
  · exact exists_188 hp hnp
  · exact exists_189 hp hnp
  · exact exists_190 hp hnp
  · exact exists_191 hp hnp
  · exact exists_192 hp hnp
  · exact exists_193 hp hnp
  · exact exists_194 hp hnp
  · exact exists_195 hp hnp
  · exact exists_196 hp hnp
  · exact exists_197 hp hnp
  · exact exists_198 hp hnp
  · exact exists_199 hp hnp
private theorem exists_block_200_219 (p : ℕ) (hlo : 200 ≤ p) (hhi : p ≤ 219) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_200 hp hnp
  · exact exists_201 hp hnp
  · exact exists_202 hp hnp
  · exact exists_203 hp hnp
  · exact exists_204 hp hnp
  · exact exists_205 hp hnp
  · exact exists_206 hp hnp
  · exact exists_207 hp hnp
  · exact exists_208 hp hnp
  · exact exists_209 hp hnp
  · exact exists_210 hp hnp
  · exact exists_211 hp hnp
  · exact exists_212 hp hnp
  · exact exists_213 hp hnp
  · exact exists_214 hp hnp
  · exact exists_215 hp hnp
  · exact exists_216 hp hnp
  · exact exists_217 hp hnp
  · exact exists_218 hp hnp
  · exact exists_219 hp hnp
private theorem exists_block_220_239 (p : ℕ) (hlo : 220 ≤ p) (hhi : p ≤ 239) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_220 hp hnp
  · exact exists_221 hp hnp
  · exact exists_222 hp hnp
  · exact exists_223 hp hnp
  · exact exists_224 hp hnp
  · exact exists_225 hp hnp
  · exact exists_226 hp hnp
  · exact exists_227 hp hnp
  · exact exists_228 hp hnp
  · exact exists_229 hp hnp
  · exact exists_230 hp hnp
  · exact exists_231 hp hnp
  · exact exists_232 hp hnp
  · exact exists_233 hp hnp
  · exact exists_234 hp hnp
  · exact exists_235 hp hnp
  · exact exists_236 hp hnp
  · exact exists_237 hp hnp
  · exact exists_238 hp hnp
  · exact exists_239 hp hnp
private theorem exists_block_240_259 (p : ℕ) (hlo : 240 ≤ p) (hhi : p ≤ 259) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_240 hp hnp
  · exact exists_241 hp hnp
  · exact exists_242 hp hnp
  · exact exists_243 hp hnp
  · exact exists_244 hp hnp
  · exact exists_245 hp hnp
  · exact exists_246 hp hnp
  · exact exists_247 hp hnp
  · exact exists_248 hp hnp
  · exact exists_249 hp hnp
  · exact exists_250 hp hnp
  · exact exists_251 hp hnp
  · exact exists_252 hp hnp
  · exact exists_253 hp hnp
  · exact exists_254 hp hnp
  · exact exists_255 hp hnp
  · exact exists_256 hp hnp
  · exact exists_257 hp hnp
  · exact exists_258 hp hnp
  · exact exists_259 hp hnp
private theorem exists_block_260_279 (p : ℕ) (hlo : 260 ≤ p) (hhi : p ≤ 279) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_260 hp hnp
  · exact exists_261 hp hnp
  · exact exists_262 hp hnp
  · exact exists_263 hp hnp
  · exact exists_264 hp hnp
  · exact exists_265 hp hnp
  · exact exists_266 hp hnp
  · exact exists_267 hp hnp
  · exact exists_268 hp hnp
  · exact exists_269 hp hnp
  · exact exists_270 hp hnp
  · exact exists_271 hp hnp
  · exact exists_272 hp hnp
  · exact exists_273 hp hnp
  · exact exists_274 hp hnp
  · exact exists_275 hp hnp
  · exact exists_276 hp hnp
  · exact exists_277 hp hnp
  · exact exists_278 hp hnp
  · exact exists_279 hp hnp
private theorem exists_block_280_299 (p : ℕ) (hlo : 280 ≤ p) (hhi : p ≤ 299) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_280 hp hnp
  · exact exists_281 hp hnp
  · exact exists_282 hp hnp
  · exact exists_283 hp hnp
  · exact exists_284 hp hnp
  · exact exists_285 hp hnp
  · exact exists_286 hp hnp
  · exact exists_287 hp hnp
  · exact exists_288 hp hnp
  · exact exists_289 hp hnp
  · exact exists_290 hp hnp
  · exact exists_291 hp hnp
  · exact exists_292 hp hnp
  · exact exists_293 hp hnp
  · exact exists_294 hp hnp
  · exact exists_295 hp hnp
  · exact exists_296 hp hnp
  · exact exists_297 hp hnp
  · exact exists_298 hp hnp
  · exact exists_299 hp hnp
private theorem exists_block_300_319 (p : ℕ) (hlo : 300 ≤ p) (hhi : p ≤ 319) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_300 hp hnp
  · exact exists_301 hp hnp
  · exact exists_302 hp hnp
  · exact exists_303 hp hnp
  · exact exists_304 hp hnp
  · exact exists_305 hp hnp
  · exact exists_306 hp hnp
  · exact exists_307 hp hnp
  · exact exists_308 hp hnp
  · exact exists_309 hp hnp
  · exact exists_310 hp hnp
  · exact exists_311 hp hnp
  · exact exists_312 hp hnp
  · exact exists_313 hp hnp
  · exact exists_314 hp hnp
  · exact exists_315 hp hnp
  · exact exists_316 hp hnp
  · exact exists_317 hp hnp
  · exact exists_318 hp hnp
  · exact exists_319 hp hnp
private theorem exists_block_320_339 (p : ℕ) (hlo : 320 ≤ p) (hhi : p ≤ 339) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_320 hp hnp
  · exact exists_321 hp hnp
  · exact exists_322 hp hnp
  · exact exists_323 hp hnp
  · exact exists_324 hp hnp
  · exact exists_325 hp hnp
  · exact exists_326 hp hnp
  · exact exists_327 hp hnp
  · exact exists_328 hp hnp
  · exact exists_329 hp hnp
  · exact exists_330 hp hnp
  · exact exists_331 hp hnp
  · exact exists_332 hp hnp
  · exact exists_333 hp hnp
  · exact exists_334 hp hnp
  · exact exists_335 hp hnp
  · exact exists_336 hp hnp
  · exact exists_337 hp hnp
  · exact exists_338 hp hnp
  · exact exists_339 hp hnp
private theorem exists_block_340_359 (p : ℕ) (hlo : 340 ≤ p) (hhi : p ≤ 359) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_340 hp hnp
  · exact exists_341 hp hnp
  · exact exists_342 hp hnp
  · exact exists_343 hp hnp
  · exact exists_344 hp hnp
  · exact exists_345 hp hnp
  · exact exists_346 hp hnp
  · exact exists_347 hp hnp
  · exact exists_348 hp hnp
  · exact exists_349 hp hnp
  · exact exists_350 hp hnp
  · exact exists_351 hp hnp
  · exact exists_352 hp hnp
  · exact exists_353 hp hnp
  · exact exists_354 hp hnp
  · exact exists_355 hp hnp
  · exact exists_356 hp hnp
  · exact exists_357 hp hnp
  · exact exists_358 hp hnp
  · exact exists_359 hp hnp
private theorem exists_block_360_379 (p : ℕ) (hlo : 360 ≤ p) (hhi : p ≤ 379) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_360 hp hnp
  · exact exists_361 hp hnp
  · exact exists_362 hp hnp
  · exact exists_363 hp hnp
  · exact exists_364 hp hnp
  · exact exists_365 hp hnp
  · exact exists_366 hp hnp
  · exact exists_367 hp hnp
  · exact exists_368 hp hnp
  · exact exists_369 hp hnp
  · exact exists_370 hp hnp
  · exact exists_371 hp hnp
  · exact exists_372 hp hnp
  · exact exists_373 hp hnp
  · exact exists_374 hp hnp
  · exact exists_375 hp hnp
  · exact exists_376 hp hnp
  · exact exists_377 hp hnp
  · exact exists_378 hp hnp
  · exact exists_379 hp hnp
private theorem exists_block_380_399 (p : ℕ) (hlo : 380 ≤ p) (hhi : p ≤ 399) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_380 hp hnp
  · exact exists_381 hp hnp
  · exact exists_382 hp hnp
  · exact exists_383 hp hnp
  · exact exists_384 hp hnp
  · exact exists_385 hp hnp
  · exact exists_386 hp hnp
  · exact exists_387 hp hnp
  · exact exists_388 hp hnp
  · exact exists_389 hp hnp
  · exact exists_390 hp hnp
  · exact exists_391 hp hnp
  · exact exists_392 hp hnp
  · exact exists_393 hp hnp
  · exact exists_394 hp hnp
  · exact exists_395 hp hnp
  · exact exists_396 hp hnp
  · exact exists_397 hp hnp
  · exact exists_398 hp hnp
  · exact exists_399 hp hnp
private theorem exists_block_400_419 (p : ℕ) (hlo : 400 ≤ p) (hhi : p ≤ 419) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_400 hp hnp
  · exact exists_401 hp hnp
  · exact exists_402 hp hnp
  · exact exists_403 hp hnp
  · exact exists_404 hp hnp
  · exact exists_405 hp hnp
  · exact exists_406 hp hnp
  · exact exists_407 hp hnp
  · exact exists_408 hp hnp
  · exact exists_409 hp hnp
  · exact exists_410 hp hnp
  · exact exists_411 hp hnp
  · exact exists_412 hp hnp
  · exact exists_413 hp hnp
  · exact exists_414 hp hnp
  · exact exists_415 hp hnp
  · exact exists_416 hp hnp
  · exact exists_417 hp hnp
  · exact exists_418 hp hnp
  · exact exists_419 hp hnp
private theorem exists_block_420_439 (p : ℕ) (hlo : 420 ≤ p) (hhi : p ≤ 439) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_420 hp hnp
  · exact exists_421 hp hnp
  · exact exists_422 hp hnp
  · exact exists_423 hp hnp
  · exact exists_424 hp hnp
  · exact exists_425 hp hnp
  · exact exists_426 hp hnp
  · exact exists_427 hp hnp
  · exact exists_428 hp hnp
  · exact exists_429 hp hnp
  · exact exists_430 hp hnp
  · exact exists_431 hp hnp
  · exact exists_432 hp hnp
  · exact exists_433 hp hnp
  · exact exists_434 hp hnp
  · exact exists_435 hp hnp
  · exact exists_436 hp hnp
  · exact exists_437 hp hnp
  · exact exists_438 hp hnp
  · exact exists_439 hp hnp
private theorem exists_block_440_459 (p : ℕ) (hlo : 440 ≤ p) (hhi : p ≤ 459) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_440 hp hnp
  · exact exists_441 hp hnp
  · exact exists_442 hp hnp
  · exact exists_443 hp hnp
  · exact exists_444 hp hnp
  · exact exists_445 hp hnp
  · exact exists_446 hp hnp
  · exact exists_447 hp hnp
  · exact exists_448 hp hnp
  · exact exists_449 hp hnp
  · exact exists_450 hp hnp
  · exact exists_451 hp hnp
  · exact exists_452 hp hnp
  · exact exists_453 hp hnp
  · exact exists_454 hp hnp
  · exact exists_455 hp hnp
  · exact exists_456 hp hnp
  · exact exists_457 hp hnp
  · exact exists_458 hp hnp
  · exact exists_459 hp hnp
private theorem exists_block_460_479 (p : ℕ) (hlo : 460 ≤ p) (hhi : p ≤ 479) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_460 hp hnp
  · exact exists_461 hp hnp
  · exact exists_462 hp hnp
  · exact exists_463 hp hnp
  · exact exists_464 hp hnp
  · exact exists_465 hp hnp
  · exact exists_466 hp hnp
  · exact exists_467 hp hnp
  · exact exists_468 hp hnp
  · exact exists_469 hp hnp
  · exact exists_470 hp hnp
  · exact exists_471 hp hnp
  · exact exists_472 hp hnp
  · exact exists_473 hp hnp
  · exact exists_474 hp hnp
  · exact exists_475 hp hnp
  · exact exists_476 hp hnp
  · exact exists_477 hp hnp
  · exact exists_478 hp hnp
  · exact exists_479 hp hnp
private theorem exists_block_480_499 (p : ℕ) (hlo : 480 ≤ p) (hhi : p ≤ 499) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_480 hp hnp
  · exact exists_481 hp hnp
  · exact exists_482 hp hnp
  · exact exists_483 hp hnp
  · exact exists_484 hp hnp
  · exact exists_485 hp hnp
  · exact exists_486 hp hnp
  · exact exists_487 hp hnp
  · exact exists_488 hp hnp
  · exact exists_489 hp hnp
  · exact exists_490 hp hnp
  · exact exists_491 hp hnp
  · exact exists_492 hp hnp
  · exact exists_493 hp hnp
  · exact exists_494 hp hnp
  · exact exists_495 hp hnp
  · exact exists_496 hp hnp
  · exact exists_497 hp hnp
  · exact exists_498 hp hnp
  · exact exists_499 hp hnp
private theorem exists_block_500_500 (p : ℕ) (hlo : 500 ≤ p) (hhi : p ≤ 500) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_500 hp hnp

private theorem exists_of_range (p : ℕ) (hlo : 0 ≤ p) (hN : p ≤ 500) (hp : Nat.Prime p) (hnp : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  rcases Nat.lt_or_ge p 20 with h20 | h20
  · exact exists_block_0_19 p hlo (Nat.lt_succ_iff.mp h20) hp hnp
  rcases Nat.lt_or_ge p 40 with h40 | h40
  · exact exists_block_20_39 p h20 (Nat.lt_succ_iff.mp h40) hp hnp
  rcases Nat.lt_or_ge p 60 with h60 | h60
  · exact exists_block_40_59 p h40 (Nat.lt_succ_iff.mp h60) hp hnp
  rcases Nat.lt_or_ge p 80 with h80 | h80
  · exact exists_block_60_79 p h60 (Nat.lt_succ_iff.mp h80) hp hnp
  rcases Nat.lt_or_ge p 100 with h100 | h100
  · exact exists_block_80_99 p h80 (Nat.lt_succ_iff.mp h100) hp hnp
  rcases Nat.lt_or_ge p 120 with h120 | h120
  · exact exists_block_100_119 p h100 (Nat.lt_succ_iff.mp h120) hp hnp
  rcases Nat.lt_or_ge p 140 with h140 | h140
  · exact exists_block_120_139 p h120 (Nat.lt_succ_iff.mp h140) hp hnp
  rcases Nat.lt_or_ge p 160 with h160 | h160
  · exact exists_block_140_159 p h140 (Nat.lt_succ_iff.mp h160) hp hnp
  rcases Nat.lt_or_ge p 180 with h180 | h180
  · exact exists_block_160_179 p h160 (Nat.lt_succ_iff.mp h180) hp hnp
  rcases Nat.lt_or_ge p 200 with h200 | h200
  · exact exists_block_180_199 p h180 (Nat.lt_succ_iff.mp h200) hp hnp
  rcases Nat.lt_or_ge p 220 with h220 | h220
  · exact exists_block_200_219 p h200 (Nat.lt_succ_iff.mp h220) hp hnp
  rcases Nat.lt_or_ge p 240 with h240 | h240
  · exact exists_block_220_239 p h220 (Nat.lt_succ_iff.mp h240) hp hnp
  rcases Nat.lt_or_ge p 260 with h260 | h260
  · exact exists_block_240_259 p h240 (Nat.lt_succ_iff.mp h260) hp hnp
  rcases Nat.lt_or_ge p 280 with h280 | h280
  · exact exists_block_260_279 p h260 (Nat.lt_succ_iff.mp h280) hp hnp
  rcases Nat.lt_or_ge p 300 with h300 | h300
  · exact exists_block_280_299 p h280 (Nat.lt_succ_iff.mp h300) hp hnp
  rcases Nat.lt_or_ge p 320 with h320 | h320
  · exact exists_block_300_319 p h300 (Nat.lt_succ_iff.mp h320) hp hnp
  rcases Nat.lt_or_ge p 340 with h340 | h340
  · exact exists_block_320_339 p h320 (Nat.lt_succ_iff.mp h340) hp hnp
  rcases Nat.lt_or_ge p 360 with h360 | h360
  · exact exists_block_340_359 p h340 (Nat.lt_succ_iff.mp h360) hp hnp
  rcases Nat.lt_or_ge p 380 with h380 | h380
  · exact exists_block_360_379 p h360 (Nat.lt_succ_iff.mp h380) hp hnp
  rcases Nat.lt_or_ge p 400 with h400 | h400
  · exact exists_block_380_399 p h380 (Nat.lt_succ_iff.mp h400) hp hnp
  rcases Nat.lt_or_ge p 420 with h420 | h420
  · exact exists_block_400_419 p h400 (Nat.lt_succ_iff.mp h420) hp hnp
  rcases Nat.lt_or_ge p 440 with h440 | h440
  · exact exists_block_420_439 p h420 (Nat.lt_succ_iff.mp h440) hp hnp
  rcases Nat.lt_or_ge p 460 with h460 | h460
  · exact exists_block_440_459 p h440 (Nat.lt_succ_iff.mp h460) hp hnp
  rcases Nat.lt_or_ge p 480 with h480 | h480
  · exact exists_block_460_479 p h460 (Nat.lt_succ_iff.mp h480) hp hnp
  rcases Nat.lt_or_ge p 500 with h500 | h500
  · exact exists_block_480_499 p h480 (Nat.lt_succ_iff.mp h500) hp hnp
  exact exists_block_500_500 p h500 hN hp hnp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 500 → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 500 < p → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem H1_holds : H1 := by
  intro p hp hhi hnp
  exact exists_of_range p (Nat.zero_le p) hhi hp hnp

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1.H2 := by
  intro h1 h2 p hp hnp
  rcases Nat.lt_or_ge 500 p with h | h
  · exact h2 p hp h hnp
  · exact h1 p hp h hnp

end OMA.R_oeis_a248568_R1_H2_R1
