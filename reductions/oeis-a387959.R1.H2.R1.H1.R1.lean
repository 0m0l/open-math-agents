import OMAReductions.R_oeis_a387959_R1_H2_R1
import Mathlib

/-
  Every r with 3 ≤ r ≤ 152: if r is prime, 2r + 2 = p + q with primes p < q < 2r.
  The leftover is every r > 152.
-/

namespace OMA.R_oeis_a387959_R1_H2_R1_H1_R1

private theorem exists_3 (hp : Nat.Prime 3) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 3 ∧ p + q = 2 * 3 + 2 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hp : Nat.Prime 4) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 4 ∧ p + q = 2 * 4 + 2 :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 5 ∧ p + q = 2 * 5 + 2 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 6 ∧ p + q = 2 * 6 + 2 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 7 ∧ p + q = 2 * 7 + 2 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 8 ∧ p + q = 2 * 8 + 2 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 9 ∧ p + q = 2 * 9 + 2 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 10 ∧ p + q = 2 * 10 + 2 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 11 ∧ p + q = 2 * 11 + 2 :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 12 ∧ p + q = 2 * 12 + 2 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 13 ∧ p + q = 2 * 13 + 2 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 14 ∧ p + q = 2 * 14 + 2 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 15 ∧ p + q = 2 * 15 + 2 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 16 ∧ p + q = 2 * 16 + 2 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 17 ∧ p + q = 2 * 17 + 2 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 18 ∧ p + q = 2 * 18 + 2 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 19 ∧ p + q = 2 * 19 + 2 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 20 ∧ p + q = 2 * 20 + 2 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 21 ∧ p + q = 2 * 21 + 2 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 22 ∧ p + q = 2 * 22 + 2 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 23 ∧ p + q = 2 * 23 + 2 :=
  ⟨5, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 24 ∧ p + q = 2 * 24 + 2 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 25 ∧ p + q = 2 * 25 + 2 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 26 ∧ p + q = 2 * 26 + 2 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 27 ∧ p + q = 2 * 27 + 2 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 28 ∧ p + q = 2 * 28 + 2 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 29 ∧ p + q = 2 * 29 + 2 :=
  ⟨7, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 30 ∧ p + q = 2 * 30 + 2 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 31 ∧ p + q = 2 * 31 + 2 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 32 ∧ p + q = 2 * 32 + 2 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 33 ∧ p + q = 2 * 33 + 2 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 34 ∧ p + q = 2 * 34 + 2 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 35 ∧ p + q = 2 * 35 + 2 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 36 ∧ p + q = 2 * 36 + 2 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 37 ∧ p + q = 2 * 37 + 2 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 38 ∧ p + q = 2 * 38 + 2 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 39 ∧ p + q = 2 * 39 + 2 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 40 ∧ p + q = 2 * 40 + 2 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 41 ∧ p + q = 2 * 41 + 2 :=
  ⟨5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 42 ∧ p + q = 2 * 42 + 2 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 43 ∧ p + q = 2 * 43 + 2 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 44 ∧ p + q = 2 * 44 + 2 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 45 ∧ p + q = 2 * 45 + 2 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 46 ∧ p + q = 2 * 46 + 2 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 47 ∧ p + q = 2 * 47 + 2 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 48 ∧ p + q = 2 * 48 + 2 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 49 ∧ p + q = 2 * 49 + 2 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 50 ∧ p + q = 2 * 50 + 2 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 51 ∧ p + q = 2 * 51 + 2 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 52 ∧ p + q = 2 * 52 + 2 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 53 ∧ p + q = 2 * 53 + 2 :=
  ⟨5, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 54 ∧ p + q = 2 * 54 + 2 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 55 ∧ p + q = 2 * 55 + 2 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 56 ∧ p + q = 2 * 56 + 2 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 57 ∧ p + q = 2 * 57 + 2 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 58 ∧ p + q = 2 * 58 + 2 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 59 ∧ p + q = 2 * 59 + 2 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 60 ∧ p + q = 2 * 60 + 2 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 61 ∧ p + q = 2 * 61 + 2 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 62 ∧ p + q = 2 * 62 + 2 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 63 ∧ p + q = 2 * 63 + 2 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 64 ∧ p + q = 2 * 64 + 2 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 65 ∧ p + q = 2 * 65 + 2 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 66 ∧ p + q = 2 * 66 + 2 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 67 ∧ p + q = 2 * 67 + 2 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 68 ∧ p + q = 2 * 68 + 2 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 69 ∧ p + q = 2 * 69 + 2 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 70 ∧ p + q = 2 * 70 + 2 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 71 ∧ p + q = 2 * 71 + 2 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 72 ∧ p + q = 2 * 72 + 2 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 73 ∧ p + q = 2 * 73 + 2 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 74 ∧ p + q = 2 * 74 + 2 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 75 ∧ p + q = 2 * 75 + 2 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 76 ∧ p + q = 2 * 76 + 2 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 77 ∧ p + q = 2 * 77 + 2 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 78 ∧ p + q = 2 * 78 + 2 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 79 ∧ p + q = 2 * 79 + 2 :=
  ⟨3, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 80 ∧ p + q = 2 * 80 + 2 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 81 ∧ p + q = 2 * 81 + 2 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 82 ∧ p + q = 2 * 82 + 2 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 83 ∧ p + q = 2 * 83 + 2 :=
  ⟨5, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 84 ∧ p + q = 2 * 84 + 2 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 85 ∧ p + q = 2 * 85 + 2 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 86 ∧ p + q = 2 * 86 + 2 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 87 ∧ p + q = 2 * 87 + 2 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 88 ∧ p + q = 2 * 88 + 2 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 89 ∧ p + q = 2 * 89 + 2 :=
  ⟨7, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 90 ∧ p + q = 2 * 90 + 2 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 91 ∧ p + q = 2 * 91 + 2 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 92 ∧ p + q = 2 * 92 + 2 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 93 ∧ p + q = 2 * 93 + 2 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 94 ∧ p + q = 2 * 94 + 2 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 95 ∧ p + q = 2 * 95 + 2 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 96 ∧ p + q = 2 * 96 + 2 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 97 ∧ p + q = 2 * 97 + 2 :=
  ⟨3, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 98 ∧ p + q = 2 * 98 + 2 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 99 ∧ p + q = 2 * 99 + 2 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 100 ∧ p + q = 2 * 100 + 2 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 101 ∧ p + q = 2 * 101 + 2 :=
  ⟨5, 199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 102 ∧ p + q = 2 * 102 + 2 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 103 ∧ p + q = 2 * 103 + 2 :=
  ⟨11, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 104 ∧ p + q = 2 * 104 + 2 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 105 ∧ p + q = 2 * 105 + 2 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 106 ∧ p + q = 2 * 106 + 2 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 107 ∧ p + q = 2 * 107 + 2 :=
  ⟨5, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 108 ∧ p + q = 2 * 108 + 2 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 109 ∧ p + q = 2 * 109 + 2 :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 110 ∧ p + q = 2 * 110 + 2 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 111 ∧ p + q = 2 * 111 + 2 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 112 ∧ p + q = 2 * 112 + 2 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 113 ∧ p + q = 2 * 113 + 2 :=
  ⟨5, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 114 ∧ p + q = 2 * 114 + 2 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 115 ∧ p + q = 2 * 115 + 2 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 116 ∧ p + q = 2 * 116 + 2 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 117 ∧ p + q = 2 * 117 + 2 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 118 ∧ p + q = 2 * 118 + 2 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 119 ∧ p + q = 2 * 119 + 2 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 120 ∧ p + q = 2 * 120 + 2 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 121 ∧ p + q = 2 * 121 + 2 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 122 ∧ p + q = 2 * 122 + 2 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 123 ∧ p + q = 2 * 123 + 2 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 124 ∧ p + q = 2 * 124 + 2 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 125 ∧ p + q = 2 * 125 + 2 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 126 ∧ p + q = 2 * 126 + 2 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 127 ∧ p + q = 2 * 127 + 2 :=
  ⟨5, 251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 128 ∧ p + q = 2 * 128 + 2 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 129 ∧ p + q = 2 * 129 + 2 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 130 ∧ p + q = 2 * 130 + 2 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 131 ∧ p + q = 2 * 131 + 2 :=
  ⟨7, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 132 ∧ p + q = 2 * 132 + 2 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 133 ∧ p + q = 2 * 133 + 2 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 134 ∧ p + q = 2 * 134 + 2 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 135 ∧ p + q = 2 * 135 + 2 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 136 ∧ p + q = 2 * 136 + 2 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 137 ∧ p + q = 2 * 137 + 2 :=
  ⟨5, 271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 138 ∧ p + q = 2 * 138 + 2 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 139 ∧ p + q = 2 * 139 + 2 :=
  ⟨3, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 140 ∧ p + q = 2 * 140 + 2 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 141 ∧ p + q = 2 * 141 + 2 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 142 ∧ p + q = 2 * 142 + 2 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 143 ∧ p + q = 2 * 143 + 2 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 144 ∧ p + q = 2 * 144 + 2 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 145 ∧ p + q = 2 * 145 + 2 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 146 ∧ p + q = 2 * 146 + 2 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 147 ∧ p + q = 2 * 147 + 2 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 148 ∧ p + q = 2 * 148 + 2 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 149 ∧ p + q = 2 * 149 + 2 :=
  ⟨7, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 150 ∧ p + q = 2 * 150 + 2 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 151 ∧ p + q = 2 * 151 + 2 :=
  ⟨11, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 152 ∧ p + q = 2 * 152 + 2 :=
  absurd hp (by norm_num)
private theorem exists_block_3_22 (r : ℕ) (hlo : 3 ≤ r) (hhi : r ≤ 22) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_3 hp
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
private theorem exists_block_23_42 (r : ℕ) (hlo : 23 ≤ r) (hhi : r ≤ 42) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_23 hp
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
private theorem exists_block_43_62 (r : ℕ) (hlo : 43 ≤ r) (hhi : r ≤ 62) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_43 hp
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
private theorem exists_block_63_82 (r : ℕ) (hlo : 63 ≤ r) (hhi : r ≤ 82) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_63 hp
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
private theorem exists_block_83_102 (r : ℕ) (hlo : 83 ≤ r) (hhi : r ≤ 102) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_83 hp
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
private theorem exists_block_103_122 (r : ℕ) (hlo : 103 ≤ r) (hhi : r ≤ 122) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_103 hp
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
private theorem exists_block_123_142 (r : ℕ) (hlo : 123 ≤ r) (hhi : r ≤ 142) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_123 hp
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
private theorem exists_block_143_152 (r : ℕ) (hlo : 143 ≤ r) (hhi : r ≤ 152) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_143 hp
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp
  · exact exists_151 hp
  · exact exists_152 hp

private theorem exists_of_range (r : ℕ) (hn : 2 < r) (hN : r ≤ 152) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  rcases Nat.lt_or_ge r 23 with h23 | h23
  · exact exists_block_3_22 r (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h23) hp
  rcases Nat.lt_or_ge r 43 with h43 | h43
  · exact exists_block_23_42 r h23 (Nat.lt_succ_iff.mp h43) hp
  rcases Nat.lt_or_ge r 63 with h63 | h63
  · exact exists_block_43_62 r h43 (Nat.lt_succ_iff.mp h63) hp
  rcases Nat.lt_or_ge r 83 with h83 | h83
  · exact exists_block_63_82 r h63 (Nat.lt_succ_iff.mp h83) hp
  rcases Nat.lt_or_ge r 103 with h103 | h103
  · exact exists_block_83_102 r h83 (Nat.lt_succ_iff.mp h103) hp
  rcases Nat.lt_or_ge r 123 with h123 | h123
  · exact exists_block_103_122 r h103 (Nat.lt_succ_iff.mp h123) hp
  rcases Nat.lt_or_ge r 143 with h143 | h143
  · exact exists_block_123_142 r h123 (Nat.lt_succ_iff.mp h143) hp
  exact exists_block_143_152 r h143 hN hp

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 152 → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

def H2 : Prop :=
  ∀ r : ℕ, 152 < r → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

theorem H1_holds : H1 := by
  intro r hn hN hp
  exact exists_of_range r hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1_H2_R1.H1 := by
  intro h1 h2 r hp hl
  rcases Nat.lt_or_ge 152 r with h | h
  · exact h2 r h hp
  · exact h1 r hl h hp

end OMA.R_oeis_a387959_R1_H2_R1_H1_R1
