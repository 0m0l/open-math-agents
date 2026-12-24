import OMAReductions.R_oeis_a187563_R1
import Mathlib

/-
  Explicit twin-prime witnesses for primes p with 3 ≤ p ≤ 200 of H3 of oeis-a187563.R1.
  The leftover is the same statement for primes p > 200.
-/

namespace OMA.R_oeis_a187563_R1_H3_R1

private theorem exists_3 (hp : Nat.Prime 3) : ∃ q : ℕ, 3 < q ∧ q + 2 < 3 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hp : Nat.Prime 4) : ∃ q : ℕ, 4 < q ∧ q + 2 < 4 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) : ∃ q : ℕ, 5 < q ∧ q + 2 < 5 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) : ∃ q : ℕ, 6 < q ∧ q + 2 < 6 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) : ∃ q : ℕ, 7 < q ∧ q + 2 < 7 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) : ∃ q : ℕ, 8 < q ∧ q + 2 < 8 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) : ∃ q : ℕ, 9 < q ∧ q + 2 < 9 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) : ∃ q : ℕ, 10 < q ∧ q + 2 < 10 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) : ∃ q : ℕ, 11 < q ∧ q + 2 < 11 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) : ∃ q : ℕ, 12 < q ∧ q + 2 < 12 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) : ∃ q : ℕ, 13 < q ∧ q + 2 < 13 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) : ∃ q : ℕ, 14 < q ∧ q + 2 < 14 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) : ∃ q : ℕ, 15 < q ∧ q + 2 < 15 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) : ∃ q : ℕ, 16 < q ∧ q + 2 < 16 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) : ∃ q : ℕ, 17 < q ∧ q + 2 < 17 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) : ∃ q : ℕ, 18 < q ∧ q + 2 < 18 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) : ∃ q : ℕ, 19 < q ∧ q + 2 < 19 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) : ∃ q : ℕ, 20 < q ∧ q + 2 < 20 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) : ∃ q : ℕ, 21 < q ∧ q + 2 < 21 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) : ∃ q : ℕ, 22 < q ∧ q + 2 < 22 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) : ∃ q : ℕ, 23 < q ∧ q + 2 < 23 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) : ∃ q : ℕ, 24 < q ∧ q + 2 < 24 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) : ∃ q : ℕ, 25 < q ∧ q + 2 < 25 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) : ∃ q : ℕ, 26 < q ∧ q + 2 < 26 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) : ∃ q : ℕ, 27 < q ∧ q + 2 < 27 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) : ∃ q : ℕ, 28 < q ∧ q + 2 < 28 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) : ∃ q : ℕ, 29 < q ∧ q + 2 < 29 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) : ∃ q : ℕ, 30 < q ∧ q + 2 < 30 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) : ∃ q : ℕ, 31 < q ∧ q + 2 < 31 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) : ∃ q : ℕ, 32 < q ∧ q + 2 < 32 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ q : ℕ, 33 < q ∧ q + 2 < 33 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ q : ℕ, 34 < q ∧ q + 2 < 34 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ q : ℕ, 35 < q ∧ q + 2 < 35 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ q : ℕ, 36 < q ∧ q + 2 < 36 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ q : ℕ, 37 < q ∧ q + 2 < 37 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ q : ℕ, 38 < q ∧ q + 2 < 38 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ q : ℕ, 39 < q ∧ q + 2 < 39 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ q : ℕ, 40 < q ∧ q + 2 < 40 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ q : ℕ, 41 < q ∧ q + 2 < 41 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ q : ℕ, 42 < q ∧ q + 2 < 42 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ q : ℕ, 43 < q ∧ q + 2 < 43 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ q : ℕ, 44 < q ∧ q + 2 < 44 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ q : ℕ, 45 < q ∧ q + 2 < 45 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ q : ℕ, 46 < q ∧ q + 2 < 46 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ q : ℕ, 47 < q ∧ q + 2 < 47 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ q : ℕ, 48 < q ∧ q + 2 < 48 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ q : ℕ, 49 < q ∧ q + 2 < 49 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ q : ℕ, 50 < q ∧ q + 2 < 50 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ q : ℕ, 51 < q ∧ q + 2 < 51 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ q : ℕ, 52 < q ∧ q + 2 < 52 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ q : ℕ, 53 < q ∧ q + 2 < 53 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ q : ℕ, 54 < q ∧ q + 2 < 54 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ q : ℕ, 55 < q ∧ q + 2 < 55 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ q : ℕ, 56 < q ∧ q + 2 < 56 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ q : ℕ, 57 < q ∧ q + 2 < 57 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ q : ℕ, 58 < q ∧ q + 2 < 58 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ q : ℕ, 59 < q ∧ q + 2 < 59 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ q : ℕ, 60 < q ∧ q + 2 < 60 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ q : ℕ, 61 < q ∧ q + 2 < 61 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ q : ℕ, 62 < q ∧ q + 2 < 62 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ q : ℕ, 63 < q ∧ q + 2 < 63 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ q : ℕ, 64 < q ∧ q + 2 < 64 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ q : ℕ, 65 < q ∧ q + 2 < 65 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ q : ℕ, 66 < q ∧ q + 2 < 66 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ q : ℕ, 67 < q ∧ q + 2 < 67 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ q : ℕ, 68 < q ∧ q + 2 < 68 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ q : ℕ, 69 < q ∧ q + 2 < 69 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ q : ℕ, 70 < q ∧ q + 2 < 70 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ q : ℕ, 71 < q ∧ q + 2 < 71 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ q : ℕ, 72 < q ∧ q + 2 < 72 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ q : ℕ, 73 < q ∧ q + 2 < 73 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ q : ℕ, 74 < q ∧ q + 2 < 74 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ q : ℕ, 75 < q ∧ q + 2 < 75 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ q : ℕ, 76 < q ∧ q + 2 < 76 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ q : ℕ, 77 < q ∧ q + 2 < 77 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ q : ℕ, 78 < q ∧ q + 2 < 78 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ q : ℕ, 79 < q ∧ q + 2 < 79 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ q : ℕ, 80 < q ∧ q + 2 < 80 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ q : ℕ, 81 < q ∧ q + 2 < 81 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ q : ℕ, 82 < q ∧ q + 2 < 82 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ q : ℕ, 83 < q ∧ q + 2 < 83 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ q : ℕ, 84 < q ∧ q + 2 < 84 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ q : ℕ, 85 < q ∧ q + 2 < 85 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ q : ℕ, 86 < q ∧ q + 2 < 86 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ q : ℕ, 87 < q ∧ q + 2 < 87 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ q : ℕ, 88 < q ∧ q + 2 < 88 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ q : ℕ, 89 < q ∧ q + 2 < 89 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ q : ℕ, 90 < q ∧ q + 2 < 90 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ q : ℕ, 91 < q ∧ q + 2 < 91 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ q : ℕ, 92 < q ∧ q + 2 < 92 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ q : ℕ, 93 < q ∧ q + 2 < 93 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ q : ℕ, 94 < q ∧ q + 2 < 94 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ q : ℕ, 95 < q ∧ q + 2 < 95 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ q : ℕ, 96 < q ∧ q + 2 < 96 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ q : ℕ, 97 < q ∧ q + 2 < 97 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ q : ℕ, 98 < q ∧ q + 2 < 98 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ q : ℕ, 99 < q ∧ q + 2 < 99 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ q : ℕ, 100 < q ∧ q + 2 < 100 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ q : ℕ, 101 < q ∧ q + 2 < 101 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ q : ℕ, 102 < q ∧ q + 2 < 102 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ q : ℕ, 103 < q ∧ q + 2 < 103 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ q : ℕ, 104 < q ∧ q + 2 < 104 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ q : ℕ, 105 < q ∧ q + 2 < 105 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ q : ℕ, 106 < q ∧ q + 2 < 106 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ q : ℕ, 107 < q ∧ q + 2 < 107 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ q : ℕ, 108 < q ∧ q + 2 < 108 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ q : ℕ, 109 < q ∧ q + 2 < 109 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ q : ℕ, 110 < q ∧ q + 2 < 110 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ q : ℕ, 111 < q ∧ q + 2 < 111 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ q : ℕ, 112 < q ∧ q + 2 < 112 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ q : ℕ, 113 < q ∧ q + 2 < 113 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ q : ℕ, 114 < q ∧ q + 2 < 114 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ q : ℕ, 115 < q ∧ q + 2 < 115 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ q : ℕ, 116 < q ∧ q + 2 < 116 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ q : ℕ, 117 < q ∧ q + 2 < 117 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ q : ℕ, 118 < q ∧ q + 2 < 118 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ q : ℕ, 119 < q ∧ q + 2 < 119 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ q : ℕ, 120 < q ∧ q + 2 < 120 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ q : ℕ, 121 < q ∧ q + 2 < 121 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ q : ℕ, 122 < q ∧ q + 2 < 122 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ q : ℕ, 123 < q ∧ q + 2 < 123 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ q : ℕ, 124 < q ∧ q + 2 < 124 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ q : ℕ, 125 < q ∧ q + 2 < 125 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ q : ℕ, 126 < q ∧ q + 2 < 126 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ q : ℕ, 127 < q ∧ q + 2 < 127 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ q : ℕ, 128 < q ∧ q + 2 < 128 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ q : ℕ, 129 < q ∧ q + 2 < 129 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ q : ℕ, 130 < q ∧ q + 2 < 130 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ q : ℕ, 131 < q ∧ q + 2 < 131 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ q : ℕ, 132 < q ∧ q + 2 < 132 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ q : ℕ, 133 < q ∧ q + 2 < 133 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ q : ℕ, 134 < q ∧ q + 2 < 134 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ q : ℕ, 135 < q ∧ q + 2 < 135 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ q : ℕ, 136 < q ∧ q + 2 < 136 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ q : ℕ, 137 < q ∧ q + 2 < 137 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ q : ℕ, 138 < q ∧ q + 2 < 138 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ q : ℕ, 139 < q ∧ q + 2 < 139 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ q : ℕ, 140 < q ∧ q + 2 < 140 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ q : ℕ, 141 < q ∧ q + 2 < 141 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ q : ℕ, 142 < q ∧ q + 2 < 142 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ q : ℕ, 143 < q ∧ q + 2 < 143 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ q : ℕ, 144 < q ∧ q + 2 < 144 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ q : ℕ, 145 < q ∧ q + 2 < 145 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ q : ℕ, 146 < q ∧ q + 2 < 146 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ q : ℕ, 147 < q ∧ q + 2 < 147 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ q : ℕ, 148 < q ∧ q + 2 < 148 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ q : ℕ, 149 < q ∧ q + 2 < 149 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ q : ℕ, 150 < q ∧ q + 2 < 150 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ q : ℕ, 151 < q ∧ q + 2 < 151 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ q : ℕ, 152 < q ∧ q + 2 < 152 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ q : ℕ, 153 < q ∧ q + 2 < 153 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ q : ℕ, 154 < q ∧ q + 2 < 154 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ q : ℕ, 155 < q ∧ q + 2 < 155 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ q : ℕ, 156 < q ∧ q + 2 < 156 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ q : ℕ, 157 < q ∧ q + 2 < 157 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ q : ℕ, 158 < q ∧ q + 2 < 158 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ q : ℕ, 159 < q ∧ q + 2 < 159 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ q : ℕ, 160 < q ∧ q + 2 < 160 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ q : ℕ, 161 < q ∧ q + 2 < 161 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ q : ℕ, 162 < q ∧ q + 2 < 162 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ q : ℕ, 163 < q ∧ q + 2 < 163 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ q : ℕ, 164 < q ∧ q + 2 < 164 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ q : ℕ, 165 < q ∧ q + 2 < 165 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ q : ℕ, 166 < q ∧ q + 2 < 166 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ q : ℕ, 167 < q ∧ q + 2 < 167 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ q : ℕ, 168 < q ∧ q + 2 < 168 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ q : ℕ, 169 < q ∧ q + 2 < 169 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ q : ℕ, 170 < q ∧ q + 2 < 170 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ q : ℕ, 171 < q ∧ q + 2 < 171 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ q : ℕ, 172 < q ∧ q + 2 < 172 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ q : ℕ, 173 < q ∧ q + 2 < 173 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) : ∃ q : ℕ, 174 < q ∧ q + 2 < 174 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) : ∃ q : ℕ, 175 < q ∧ q + 2 < 175 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) : ∃ q : ℕ, 176 < q ∧ q + 2 < 176 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) : ∃ q : ℕ, 177 < q ∧ q + 2 < 177 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) : ∃ q : ℕ, 178 < q ∧ q + 2 < 178 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) : ∃ q : ℕ, 179 < q ∧ q + 2 < 179 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) : ∃ q : ℕ, 180 < q ∧ q + 2 < 180 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) : ∃ q : ℕ, 181 < q ∧ q + 2 < 181 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) : ∃ q : ℕ, 182 < q ∧ q + 2 < 182 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) : ∃ q : ℕ, 183 < q ∧ q + 2 < 183 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) : ∃ q : ℕ, 184 < q ∧ q + 2 < 184 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) : ∃ q : ℕ, 185 < q ∧ q + 2 < 185 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) : ∃ q : ℕ, 186 < q ∧ q + 2 < 186 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) : ∃ q : ℕ, 187 < q ∧ q + 2 < 187 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) : ∃ q : ℕ, 188 < q ∧ q + 2 < 188 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) : ∃ q : ℕ, 189 < q ∧ q + 2 < 189 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) : ∃ q : ℕ, 190 < q ∧ q + 2 < 190 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) : ∃ q : ℕ, 191 < q ∧ q + 2 < 191 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) : ∃ q : ℕ, 192 < q ∧ q + 2 < 192 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) : ∃ q : ℕ, 193 < q ∧ q + 2 < 193 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) : ∃ q : ℕ, 194 < q ∧ q + 2 < 194 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) : ∃ q : ℕ, 195 < q ∧ q + 2 < 195 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) : ∃ q : ℕ, 196 < q ∧ q + 2 < 196 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) : ∃ q : ℕ, 197 < q ∧ q + 2 < 197 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) : ∃ q : ℕ, 198 < q ∧ q + 2 < 198 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) : ∃ q : ℕ, 199 < q ∧ q + 2 < 199 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) : ∃ q : ℕ, 200 < q ∧ q + 2 < 200 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_3_22 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 22) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_23_42 (p : ℕ) (hlo : 23 ≤ p) (hhi : p ≤ 42) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_43_62 (p : ℕ) (hlo : 43 ≤ p) (hhi : p ≤ 62) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_63_82 (p : ℕ) (hlo : 63 ≤ p) (hhi : p ≤ 82) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_83_102 (p : ℕ) (hlo : 83 ≤ p) (hhi : p ≤ 102) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_103_122 (p : ℕ) (hlo : 103 ≤ p) (hhi : p ≤ 122) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_123_142 (p : ℕ) (hlo : 123 ≤ p) (hhi : p ≤ 142) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_143_162 (p : ℕ) (hlo : 143 ≤ p) (hhi : p ≤ 162) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem exists_block_163_182 (p : ℕ) (hlo : 163 ≤ p) (hhi : p ≤ 182) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
  · exact exists_163 hp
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
private theorem exists_block_183_200 (p : ℕ) (hlo : 183 ≤ p) (hhi : p ≤ 200) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
  · exact exists_183 hp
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

private theorem exists_of_range (p : ℕ) (hlo : 3 ≤ p) (hN : p ≤ 200) (hp : Nat.Prime p) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  rcases Nat.lt_or_ge p 23 with h23 | h23
  · exact exists_block_3_22 p hlo (Nat.lt_succ_iff.mp h23) hp
  rcases Nat.lt_or_ge p 43 with h43 | h43
  · exact exists_block_23_42 p h23 (Nat.lt_succ_iff.mp h43) hp
  rcases Nat.lt_or_ge p 63 with h63 | h63
  · exact exists_block_43_62 p h43 (Nat.lt_succ_iff.mp h63) hp
  rcases Nat.lt_or_ge p 83 with h83 | h83
  · exact exists_block_63_82 p h63 (Nat.lt_succ_iff.mp h83) hp
  rcases Nat.lt_or_ge p 103 with h103 | h103
  · exact exists_block_83_102 p h83 (Nat.lt_succ_iff.mp h103) hp
  rcases Nat.lt_or_ge p 123 with h123 | h123
  · exact exists_block_103_122 p h103 (Nat.lt_succ_iff.mp h123) hp
  rcases Nat.lt_or_ge p 143 with h143 | h143
  · exact exists_block_123_142 p h123 (Nat.lt_succ_iff.mp h143) hp
  rcases Nat.lt_or_ge p 163 with h163 | h163
  · exact exists_block_143_162 p h143 (Nat.lt_succ_iff.mp h163) hp
  rcases Nat.lt_or_ge p 183 with h183 | h183
  · exact exists_block_163_182 p h163 (Nat.lt_succ_iff.mp h183) hp
  exact exists_block_183_200 p h183 hN hp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 200 → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 200 < p → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

theorem H1_holds : H1 := by
  intro p hp hlo hhi
  exact exists_of_range p hlo hhi hp

theorem main : H1 → H2 → OMA.R_oeis_a187563_R1.H3 := by
  intro h1 h2 p hp hlo
  rcases Nat.lt_or_ge 200 p with h | h
  · exact h2 p hp h
  · exact h1 p hp hlo h

end OMA.R_oeis_a187563_R1_H3_R1
