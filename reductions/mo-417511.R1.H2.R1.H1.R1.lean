import OMAReductions.R_mo_417511_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for odd primes q with 3 ≤ q ≤ 200 of H1 of mo-417511.R1.H2.R1.
  The leftover is the same statement for odd primes q > 200.
-/

namespace OMA.R_mo_417511_R1_H2_R1_H1_R1

private theorem exists_3 (hp : Nat.Prime 3) (ho : Odd 3) : ∃ p : ℕ, p.Prime ∧ 3 ^ 2 - 3 < p ∧ p < 3 ^ 2 :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hp : Nat.Prime 4) (ho : Odd 4) : ∃ p : ℕ, p.Prime ∧ 4 ^ 2 - 4 < p ∧ p < 4 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_5 (hp : Nat.Prime 5) (ho : Odd 5) : ∃ p : ℕ, p.Prime ∧ 5 ^ 2 - 5 < p ∧ p < 5 ^ 2 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hp : Nat.Prime 6) (ho : Odd 6) : ∃ p : ℕ, p.Prime ∧ 6 ^ 2 - 6 < p ∧ p < 6 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (ho : Odd 7) : ∃ p : ℕ, p.Prime ∧ 7 ^ 2 - 7 < p ∧ p < 7 ^ 2 :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hp : Nat.Prime 8) (ho : Odd 8) : ∃ p : ℕ, p.Prime ∧ 8 ^ 2 - 8 < p ∧ p < 8 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (ho : Odd 9) : ∃ p : ℕ, p.Prime ∧ 9 ^ 2 - 9 < p ∧ p < 9 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (ho : Odd 10) : ∃ p : ℕ, p.Prime ∧ 10 ^ 2 - 10 < p ∧ p < 10 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (ho : Odd 11) : ∃ p : ℕ, p.Prime ∧ 11 ^ 2 - 11 < p ∧ p < 11 ^ 2 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) (ho : Odd 12) : ∃ p : ℕ, p.Prime ∧ 12 ^ 2 - 12 < p ∧ p < 12 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (ho : Odd 13) : ∃ p : ℕ, p.Prime ∧ 13 ^ 2 - 13 < p ∧ p < 13 ^ 2 :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hp : Nat.Prime 14) (ho : Odd 14) : ∃ p : ℕ, p.Prime ∧ 14 ^ 2 - 14 < p ∧ p < 14 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (ho : Odd 15) : ∃ p : ℕ, p.Prime ∧ 15 ^ 2 - 15 < p ∧ p < 15 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (ho : Odd 16) : ∃ p : ℕ, p.Prime ∧ 16 ^ 2 - 16 < p ∧ p < 16 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (ho : Odd 17) : ∃ p : ℕ, p.Prime ∧ 17 ^ 2 - 17 < p ∧ p < 17 ^ 2 :=
  ⟨277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) (ho : Odd 18) : ∃ p : ℕ, p.Prime ∧ 18 ^ 2 - 18 < p ∧ p < 18 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (ho : Odd 19) : ∃ p : ℕ, p.Prime ∧ 19 ^ 2 - 19 < p ∧ p < 19 ^ 2 :=
  ⟨347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) (ho : Odd 20) : ∃ p : ℕ, p.Prime ∧ 20 ^ 2 - 20 < p ∧ p < 20 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (ho : Odd 21) : ∃ p : ℕ, p.Prime ∧ 21 ^ 2 - 21 < p ∧ p < 21 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (ho : Odd 22) : ∃ p : ℕ, p.Prime ∧ 22 ^ 2 - 22 < p ∧ p < 22 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (ho : Odd 23) : ∃ p : ℕ, p.Prime ∧ 23 ^ 2 - 23 < p ∧ p < 23 ^ 2 :=
  ⟨509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) (ho : Odd 24) : ∃ p : ℕ, p.Prime ∧ 24 ^ 2 - 24 < p ∧ p < 24 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (ho : Odd 25) : ∃ p : ℕ, p.Prime ∧ 25 ^ 2 - 25 < p ∧ p < 25 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (ho : Odd 26) : ∃ p : ℕ, p.Prime ∧ 26 ^ 2 - 26 < p ∧ p < 26 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (ho : Odd 27) : ∃ p : ℕ, p.Prime ∧ 27 ^ 2 - 27 < p ∧ p < 27 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (ho : Odd 28) : ∃ p : ℕ, p.Prime ∧ 28 ^ 2 - 28 < p ∧ p < 28 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (ho : Odd 29) : ∃ p : ℕ, p.Prime ∧ 29 ^ 2 - 29 < p ∧ p < 29 ^ 2 :=
  ⟨821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) (ho : Odd 30) : ∃ p : ℕ, p.Prime ∧ 30 ^ 2 - 30 < p ∧ p < 30 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (ho : Odd 31) : ∃ p : ℕ, p.Prime ∧ 31 ^ 2 - 31 < p ∧ p < 31 ^ 2 :=
  ⟨937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) (ho : Odd 32) : ∃ p : ℕ, p.Prime ∧ 32 ^ 2 - 32 < p ∧ p < 32 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (ho : Odd 33) : ∃ p : ℕ, p.Prime ∧ 33 ^ 2 - 33 < p ∧ p < 33 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (ho : Odd 34) : ∃ p : ℕ, p.Prime ∧ 34 ^ 2 - 34 < p ∧ p < 34 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (ho : Odd 35) : ∃ p : ℕ, p.Prime ∧ 35 ^ 2 - 35 < p ∧ p < 35 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (ho : Odd 36) : ∃ p : ℕ, p.Prime ∧ 36 ^ 2 - 36 < p ∧ p < 36 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (ho : Odd 37) : ∃ p : ℕ, p.Prime ∧ 37 ^ 2 - 37 < p ∧ p < 37 ^ 2 :=
  ⟨1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) (ho : Odd 38) : ∃ p : ℕ, p.Prime ∧ 38 ^ 2 - 38 < p ∧ p < 38 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (ho : Odd 39) : ∃ p : ℕ, p.Prime ∧ 39 ^ 2 - 39 < p ∧ p < 39 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (ho : Odd 40) : ∃ p : ℕ, p.Prime ∧ 40 ^ 2 - 40 < p ∧ p < 40 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (ho : Odd 41) : ∃ p : ℕ, p.Prime ∧ 41 ^ 2 - 41 < p ∧ p < 41 ^ 2 :=
  ⟨1657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) (ho : Odd 42) : ∃ p : ℕ, p.Prime ∧ 42 ^ 2 - 42 < p ∧ p < 42 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (ho : Odd 43) : ∃ p : ℕ, p.Prime ∧ 43 ^ 2 - 43 < p ∧ p < 43 ^ 2 :=
  ⟨1811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) (ho : Odd 44) : ∃ p : ℕ, p.Prime ∧ 44 ^ 2 - 44 < p ∧ p < 44 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (ho : Odd 45) : ∃ p : ℕ, p.Prime ∧ 45 ^ 2 - 45 < p ∧ p < 45 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (ho : Odd 46) : ∃ p : ℕ, p.Prime ∧ 46 ^ 2 - 46 < p ∧ p < 46 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (ho : Odd 47) : ∃ p : ℕ, p.Prime ∧ 47 ^ 2 - 47 < p ∧ p < 47 ^ 2 :=
  ⟨2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (ho : Odd 48) : ∃ p : ℕ, p.Prime ∧ 48 ^ 2 - 48 < p ∧ p < 48 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (ho : Odd 49) : ∃ p : ℕ, p.Prime ∧ 49 ^ 2 - 49 < p ∧ p < 49 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (ho : Odd 50) : ∃ p : ℕ, p.Prime ∧ 50 ^ 2 - 50 < p ∧ p < 50 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (ho : Odd 51) : ∃ p : ℕ, p.Prime ∧ 51 ^ 2 - 51 < p ∧ p < 51 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (ho : Odd 52) : ∃ p : ℕ, p.Prime ∧ 52 ^ 2 - 52 < p ∧ p < 52 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (ho : Odd 53) : ∃ p : ℕ, p.Prime ∧ 53 ^ 2 - 53 < p ∧ p < 53 ^ 2 :=
  ⟨2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) (ho : Odd 54) : ∃ p : ℕ, p.Prime ∧ 54 ^ 2 - 54 < p ∧ p < 54 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (ho : Odd 55) : ∃ p : ℕ, p.Prime ∧ 55 ^ 2 - 55 < p ∧ p < 55 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (ho : Odd 56) : ∃ p : ℕ, p.Prime ∧ 56 ^ 2 - 56 < p ∧ p < 56 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (ho : Odd 57) : ∃ p : ℕ, p.Prime ∧ 57 ^ 2 - 57 < p ∧ p < 57 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (ho : Odd 58) : ∃ p : ℕ, p.Prime ∧ 58 ^ 2 - 58 < p ∧ p < 58 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (ho : Odd 59) : ∃ p : ℕ, p.Prime ∧ 59 ^ 2 - 59 < p ∧ p < 59 ^ 2 :=
  ⟨3433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (ho : Odd 60) : ∃ p : ℕ, p.Prime ∧ 60 ^ 2 - 60 < p ∧ p < 60 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (ho : Odd 61) : ∃ p : ℕ, p.Prime ∧ 61 ^ 2 - 61 < p ∧ p < 61 ^ 2 :=
  ⟨3671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) (ho : Odd 62) : ∃ p : ℕ, p.Prime ∧ 62 ^ 2 - 62 < p ∧ p < 62 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (ho : Odd 63) : ∃ p : ℕ, p.Prime ∧ 63 ^ 2 - 63 < p ∧ p < 63 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (ho : Odd 64) : ∃ p : ℕ, p.Prime ∧ 64 ^ 2 - 64 < p ∧ p < 64 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (ho : Odd 65) : ∃ p : ℕ, p.Prime ∧ 65 ^ 2 - 65 < p ∧ p < 65 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (ho : Odd 66) : ∃ p : ℕ, p.Prime ∧ 66 ^ 2 - 66 < p ∧ p < 66 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (ho : Odd 67) : ∃ p : ℕ, p.Prime ∧ 67 ^ 2 - 67 < p ∧ p < 67 ^ 2 :=
  ⟨4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) (ho : Odd 68) : ∃ p : ℕ, p.Prime ∧ 68 ^ 2 - 68 < p ∧ p < 68 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (ho : Odd 69) : ∃ p : ℕ, p.Prime ∧ 69 ^ 2 - 69 < p ∧ p < 69 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (ho : Odd 70) : ∃ p : ℕ, p.Prime ∧ 70 ^ 2 - 70 < p ∧ p < 70 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (ho : Odd 71) : ∃ p : ℕ, p.Prime ∧ 71 ^ 2 - 71 < p ∧ p < 71 ^ 2 :=
  ⟨4973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (ho : Odd 72) : ∃ p : ℕ, p.Prime ∧ 72 ^ 2 - 72 < p ∧ p < 72 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (ho : Odd 73) : ∃ p : ℕ, p.Prime ∧ 73 ^ 2 - 73 < p ∧ p < 73 ^ 2 :=
  ⟨5261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) (ho : Odd 74) : ∃ p : ℕ, p.Prime ∧ 74 ^ 2 - 74 < p ∧ p < 74 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (ho : Odd 75) : ∃ p : ℕ, p.Prime ∧ 75 ^ 2 - 75 < p ∧ p < 75 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (ho : Odd 76) : ∃ p : ℕ, p.Prime ∧ 76 ^ 2 - 76 < p ∧ p < 76 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (ho : Odd 77) : ∃ p : ℕ, p.Prime ∧ 77 ^ 2 - 77 < p ∧ p < 77 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (ho : Odd 78) : ∃ p : ℕ, p.Prime ∧ 78 ^ 2 - 78 < p ∧ p < 78 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (ho : Odd 79) : ∃ p : ℕ, p.Prime ∧ 79 ^ 2 - 79 < p ∧ p < 79 ^ 2 :=
  ⟨6163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) (ho : Odd 80) : ∃ p : ℕ, p.Prime ∧ 80 ^ 2 - 80 < p ∧ p < 80 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (ho : Odd 81) : ∃ p : ℕ, p.Prime ∧ 81 ^ 2 - 81 < p ∧ p < 81 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (ho : Odd 82) : ∃ p : ℕ, p.Prime ∧ 82 ^ 2 - 82 < p ∧ p < 82 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (ho : Odd 83) : ∃ p : ℕ, p.Prime ∧ 83 ^ 2 - 83 < p ∧ p < 83 ^ 2 :=
  ⟨6823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) (ho : Odd 84) : ∃ p : ℕ, p.Prime ∧ 84 ^ 2 - 84 < p ∧ p < 84 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (ho : Odd 85) : ∃ p : ℕ, p.Prime ∧ 85 ^ 2 - 85 < p ∧ p < 85 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (ho : Odd 86) : ∃ p : ℕ, p.Prime ∧ 86 ^ 2 - 86 < p ∧ p < 86 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (ho : Odd 87) : ∃ p : ℕ, p.Prime ∧ 87 ^ 2 - 87 < p ∧ p < 87 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (ho : Odd 88) : ∃ p : ℕ, p.Prime ∧ 88 ^ 2 - 88 < p ∧ p < 88 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (ho : Odd 89) : ∃ p : ℕ, p.Prime ∧ 89 ^ 2 - 89 < p ∧ p < 89 ^ 2 :=
  ⟨7841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (ho : Odd 90) : ∃ p : ℕ, p.Prime ∧ 90 ^ 2 - 90 < p ∧ p < 90 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (ho : Odd 91) : ∃ p : ℕ, p.Prime ∧ 91 ^ 2 - 91 < p ∧ p < 91 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (ho : Odd 92) : ∃ p : ℕ, p.Prime ∧ 92 ^ 2 - 92 < p ∧ p < 92 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (ho : Odd 93) : ∃ p : ℕ, p.Prime ∧ 93 ^ 2 - 93 < p ∧ p < 93 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (ho : Odd 94) : ∃ p : ℕ, p.Prime ∧ 94 ^ 2 - 94 < p ∧ p < 94 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (ho : Odd 95) : ∃ p : ℕ, p.Prime ∧ 95 ^ 2 - 95 < p ∧ p < 95 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (ho : Odd 96) : ∃ p : ℕ, p.Prime ∧ 96 ^ 2 - 96 < p ∧ p < 96 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (ho : Odd 97) : ∃ p : ℕ, p.Prime ∧ 97 ^ 2 - 97 < p ∧ p < 97 ^ 2 :=
  ⟨9319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) (ho : Odd 98) : ∃ p : ℕ, p.Prime ∧ 98 ^ 2 - 98 < p ∧ p < 98 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (ho : Odd 99) : ∃ p : ℕ, p.Prime ∧ 99 ^ 2 - 99 < p ∧ p < 99 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (ho : Odd 100) : ∃ p : ℕ, p.Prime ∧ 100 ^ 2 - 100 < p ∧ p < 100 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (ho : Odd 101) : ∃ p : ℕ, p.Prime ∧ 101 ^ 2 - 101 < p ∧ p < 101 ^ 2 :=
  ⟨10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (ho : Odd 102) : ∃ p : ℕ, p.Prime ∧ 102 ^ 2 - 102 < p ∧ p < 102 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (ho : Odd 103) : ∃ p : ℕ, p.Prime ∧ 103 ^ 2 - 103 < p ∧ p < 103 ^ 2 :=
  ⟨10513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) (ho : Odd 104) : ∃ p : ℕ, p.Prime ∧ 104 ^ 2 - 104 < p ∧ p < 104 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (ho : Odd 105) : ∃ p : ℕ, p.Prime ∧ 105 ^ 2 - 105 < p ∧ p < 105 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (ho : Odd 106) : ∃ p : ℕ, p.Prime ∧ 106 ^ 2 - 106 < p ∧ p < 106 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (ho : Odd 107) : ∃ p : ℕ, p.Prime ∧ 107 ^ 2 - 107 < p ∧ p < 107 ^ 2 :=
  ⟨11351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (ho : Odd 108) : ∃ p : ℕ, p.Prime ∧ 108 ^ 2 - 108 < p ∧ p < 108 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (ho : Odd 109) : ∃ p : ℕ, p.Prime ∧ 109 ^ 2 - 109 < p ∧ p < 109 ^ 2 :=
  ⟨11777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) (ho : Odd 110) : ∃ p : ℕ, p.Prime ∧ 110 ^ 2 - 110 < p ∧ p < 110 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (ho : Odd 111) : ∃ p : ℕ, p.Prime ∧ 111 ^ 2 - 111 < p ∧ p < 111 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (ho : Odd 112) : ∃ p : ℕ, p.Prime ∧ 112 ^ 2 - 112 < p ∧ p < 112 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (ho : Odd 113) : ∃ p : ℕ, p.Prime ∧ 113 ^ 2 - 113 < p ∧ p < 113 ^ 2 :=
  ⟨12659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) (ho : Odd 114) : ∃ p : ℕ, p.Prime ∧ 114 ^ 2 - 114 < p ∧ p < 114 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (ho : Odd 115) : ∃ p : ℕ, p.Prime ∧ 115 ^ 2 - 115 < p ∧ p < 115 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (ho : Odd 116) : ∃ p : ℕ, p.Prime ∧ 116 ^ 2 - 116 < p ∧ p < 116 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (ho : Odd 117) : ∃ p : ℕ, p.Prime ∧ 117 ^ 2 - 117 < p ∧ p < 117 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (ho : Odd 118) : ∃ p : ℕ, p.Prime ∧ 118 ^ 2 - 118 < p ∧ p < 118 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (ho : Odd 119) : ∃ p : ℕ, p.Prime ∧ 119 ^ 2 - 119 < p ∧ p < 119 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (ho : Odd 120) : ∃ p : ℕ, p.Prime ∧ 120 ^ 2 - 120 < p ∧ p < 120 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (ho : Odd 121) : ∃ p : ℕ, p.Prime ∧ 121 ^ 2 - 121 < p ∧ p < 121 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (ho : Odd 122) : ∃ p : ℕ, p.Prime ∧ 122 ^ 2 - 122 < p ∧ p < 122 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (ho : Odd 123) : ∃ p : ℕ, p.Prime ∧ 123 ^ 2 - 123 < p ∧ p < 123 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (ho : Odd 124) : ∃ p : ℕ, p.Prime ∧ 124 ^ 2 - 124 < p ∧ p < 124 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (ho : Odd 125) : ∃ p : ℕ, p.Prime ∧ 125 ^ 2 - 125 < p ∧ p < 125 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (ho : Odd 126) : ∃ p : ℕ, p.Prime ∧ 126 ^ 2 - 126 < p ∧ p < 126 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (ho : Odd 127) : ∃ p : ℕ, p.Prime ∧ 127 ^ 2 - 127 < p ∧ p < 127 ^ 2 :=
  ⟨16007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) (ho : Odd 128) : ∃ p : ℕ, p.Prime ∧ 128 ^ 2 - 128 < p ∧ p < 128 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (ho : Odd 129) : ∃ p : ℕ, p.Prime ∧ 129 ^ 2 - 129 < p ∧ p < 129 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (ho : Odd 130) : ∃ p : ℕ, p.Prime ∧ 130 ^ 2 - 130 < p ∧ p < 130 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (ho : Odd 131) : ∃ p : ℕ, p.Prime ∧ 131 ^ 2 - 131 < p ∧ p < 131 ^ 2 :=
  ⟨17033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (ho : Odd 132) : ∃ p : ℕ, p.Prime ∧ 132 ^ 2 - 132 < p ∧ p < 132 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (ho : Odd 133) : ∃ p : ℕ, p.Prime ∧ 133 ^ 2 - 133 < p ∧ p < 133 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (ho : Odd 134) : ∃ p : ℕ, p.Prime ∧ 134 ^ 2 - 134 < p ∧ p < 134 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (ho : Odd 135) : ∃ p : ℕ, p.Prime ∧ 135 ^ 2 - 135 < p ∧ p < 135 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (ho : Odd 136) : ∃ p : ℕ, p.Prime ∧ 136 ^ 2 - 136 < p ∧ p < 136 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (ho : Odd 137) : ∃ p : ℕ, p.Prime ∧ 137 ^ 2 - 137 < p ∧ p < 137 ^ 2 :=
  ⟨18637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (ho : Odd 138) : ∃ p : ℕ, p.Prime ∧ 138 ^ 2 - 138 < p ∧ p < 138 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (ho : Odd 139) : ∃ p : ℕ, p.Prime ∧ 139 ^ 2 - 139 < p ∧ p < 139 ^ 2 :=
  ⟨19183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) (ho : Odd 140) : ∃ p : ℕ, p.Prime ∧ 140 ^ 2 - 140 < p ∧ p < 140 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (ho : Odd 141) : ∃ p : ℕ, p.Prime ∧ 141 ^ 2 - 141 < p ∧ p < 141 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (ho : Odd 142) : ∃ p : ℕ, p.Prime ∧ 142 ^ 2 - 142 < p ∧ p < 142 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (ho : Odd 143) : ∃ p : ℕ, p.Prime ∧ 143 ^ 2 - 143 < p ∧ p < 143 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (ho : Odd 144) : ∃ p : ℕ, p.Prime ∧ 144 ^ 2 - 144 < p ∧ p < 144 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (ho : Odd 145) : ∃ p : ℕ, p.Prime ∧ 145 ^ 2 - 145 < p ∧ p < 145 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (ho : Odd 146) : ∃ p : ℕ, p.Prime ∧ 146 ^ 2 - 146 < p ∧ p < 146 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (ho : Odd 147) : ∃ p : ℕ, p.Prime ∧ 147 ^ 2 - 147 < p ∧ p < 147 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (ho : Odd 148) : ∃ p : ℕ, p.Prime ∧ 148 ^ 2 - 148 < p ∧ p < 148 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (ho : Odd 149) : ∃ p : ℕ, p.Prime ∧ 149 ^ 2 - 149 < p ∧ p < 149 ^ 2 :=
  ⟨22063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (ho : Odd 150) : ∃ p : ℕ, p.Prime ∧ 150 ^ 2 - 150 < p ∧ p < 150 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (ho : Odd 151) : ∃ p : ℕ, p.Prime ∧ 151 ^ 2 - 151 < p ∧ p < 151 ^ 2 :=
  ⟨22651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) (ho : Odd 152) : ∃ p : ℕ, p.Prime ∧ 152 ^ 2 - 152 < p ∧ p < 152 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (ho : Odd 153) : ∃ p : ℕ, p.Prime ∧ 153 ^ 2 - 153 < p ∧ p < 153 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (ho : Odd 154) : ∃ p : ℕ, p.Prime ∧ 154 ^ 2 - 154 < p ∧ p < 154 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (ho : Odd 155) : ∃ p : ℕ, p.Prime ∧ 155 ^ 2 - 155 < p ∧ p < 155 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (ho : Odd 156) : ∃ p : ℕ, p.Prime ∧ 156 ^ 2 - 156 < p ∧ p < 156 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) (ho : Odd 157) : ∃ p : ℕ, p.Prime ∧ 157 ^ 2 - 157 < p ∧ p < 157 ^ 2 :=
  ⟨24499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) (ho : Odd 158) : ∃ p : ℕ, p.Prime ∧ 158 ^ 2 - 158 < p ∧ p < 158 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (ho : Odd 159) : ∃ p : ℕ, p.Prime ∧ 159 ^ 2 - 159 < p ∧ p < 159 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (ho : Odd 160) : ∃ p : ℕ, p.Prime ∧ 160 ^ 2 - 160 < p ∧ p < 160 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (ho : Odd 161) : ∃ p : ℕ, p.Prime ∧ 161 ^ 2 - 161 < p ∧ p < 161 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (ho : Odd 162) : ∃ p : ℕ, p.Prime ∧ 162 ^ 2 - 162 < p ∧ p < 162 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) (ho : Odd 163) : ∃ p : ℕ, p.Prime ∧ 163 ^ 2 - 163 < p ∧ p < 163 ^ 2 :=
  ⟨26407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) (ho : Odd 164) : ∃ p : ℕ, p.Prime ∧ 164 ^ 2 - 164 < p ∧ p < 164 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (ho : Odd 165) : ∃ p : ℕ, p.Prime ∧ 165 ^ 2 - 165 < p ∧ p < 165 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (ho : Odd 166) : ∃ p : ℕ, p.Prime ∧ 166 ^ 2 - 166 < p ∧ p < 166 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) (ho : Odd 167) : ∃ p : ℕ, p.Prime ∧ 167 ^ 2 - 167 < p ∧ p < 167 ^ 2 :=
  ⟨27733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) (ho : Odd 168) : ∃ p : ℕ, p.Prime ∧ 168 ^ 2 - 168 < p ∧ p < 168 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (ho : Odd 169) : ∃ p : ℕ, p.Prime ∧ 169 ^ 2 - 169 < p ∧ p < 169 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (ho : Odd 170) : ∃ p : ℕ, p.Prime ∧ 170 ^ 2 - 170 < p ∧ p < 170 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (ho : Odd 171) : ∃ p : ℕ, p.Prime ∧ 171 ^ 2 - 171 < p ∧ p < 171 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (ho : Odd 172) : ∃ p : ℕ, p.Prime ∧ 172 ^ 2 - 172 < p ∧ p < 172 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) (ho : Odd 173) : ∃ p : ℕ, p.Prime ∧ 173 ^ 2 - 173 < p ∧ p < 173 ^ 2 :=
  ⟨29759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (ho : Odd 174) : ∃ p : ℕ, p.Prime ∧ 174 ^ 2 - 174 < p ∧ p < 174 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (ho : Odd 175) : ∃ p : ℕ, p.Prime ∧ 175 ^ 2 - 175 < p ∧ p < 175 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (ho : Odd 176) : ∃ p : ℕ, p.Prime ∧ 176 ^ 2 - 176 < p ∧ p < 176 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (ho : Odd 177) : ∃ p : ℕ, p.Prime ∧ 177 ^ 2 - 177 < p ∧ p < 177 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (ho : Odd 178) : ∃ p : ℕ, p.Prime ∧ 178 ^ 2 - 178 < p ∧ p < 178 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) (ho : Odd 179) : ∃ p : ℕ, p.Prime ∧ 179 ^ 2 - 179 < p ∧ p < 179 ^ 2 :=
  ⟨31873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) (ho : Odd 180) : ∃ p : ℕ, p.Prime ∧ 180 ^ 2 - 180 < p ∧ p < 180 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) (ho : Odd 181) : ∃ p : ℕ, p.Prime ∧ 181 ^ 2 - 181 < p ∧ p < 181 ^ 2 :=
  ⟨32587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) (ho : Odd 182) : ∃ p : ℕ, p.Prime ∧ 182 ^ 2 - 182 < p ∧ p < 182 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (ho : Odd 183) : ∃ p : ℕ, p.Prime ∧ 183 ^ 2 - 183 < p ∧ p < 183 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (ho : Odd 184) : ∃ p : ℕ, p.Prime ∧ 184 ^ 2 - 184 < p ∧ p < 184 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (ho : Odd 185) : ∃ p : ℕ, p.Prime ∧ 185 ^ 2 - 185 < p ∧ p < 185 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (ho : Odd 186) : ∃ p : ℕ, p.Prime ∧ 186 ^ 2 - 186 < p ∧ p < 186 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (ho : Odd 187) : ∃ p : ℕ, p.Prime ∧ 187 ^ 2 - 187 < p ∧ p < 187 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (ho : Odd 188) : ∃ p : ℕ, p.Prime ∧ 188 ^ 2 - 188 < p ∧ p < 188 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (ho : Odd 189) : ∃ p : ℕ, p.Prime ∧ 189 ^ 2 - 189 < p ∧ p < 189 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (ho : Odd 190) : ∃ p : ℕ, p.Prime ∧ 190 ^ 2 - 190 < p ∧ p < 190 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) (ho : Odd 191) : ∃ p : ℕ, p.Prime ∧ 191 ^ 2 - 191 < p ∧ p < 191 ^ 2 :=
  ⟨36293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) (ho : Odd 192) : ∃ p : ℕ, p.Prime ∧ 192 ^ 2 - 192 < p ∧ p < 192 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) (ho : Odd 193) : ∃ p : ℕ, p.Prime ∧ 193 ^ 2 - 193 < p ∧ p < 193 ^ 2 :=
  ⟨37057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) (ho : Odd 194) : ∃ p : ℕ, p.Prime ∧ 194 ^ 2 - 194 < p ∧ p < 194 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (ho : Odd 195) : ∃ p : ℕ, p.Prime ∧ 195 ^ 2 - 195 < p ∧ p < 195 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (ho : Odd 196) : ∃ p : ℕ, p.Prime ∧ 196 ^ 2 - 196 < p ∧ p < 196 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) (ho : Odd 197) : ∃ p : ℕ, p.Prime ∧ 197 ^ 2 - 197 < p ∧ p < 197 ^ 2 :=
  ⟨38629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (ho : Odd 198) : ∃ p : ℕ, p.Prime ∧ 198 ^ 2 - 198 < p ∧ p < 198 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) (ho : Odd 199) : ∃ p : ℕ, p.Prime ∧ 199 ^ 2 - 199 < p ∧ p < 199 ^ 2 :=
  ⟨39409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) (ho : Odd 200) : ∃ p : ℕ, p.Prime ∧ 200 ^ 2 - 200 < p ∧ p < 200 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_block_3_22 (q : ℕ) (hlo : 3 ≤ q) (hhi : q ≤ 22) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_3 hp ho
  · exact exists_4 hp ho
  · exact exists_5 hp ho
  · exact exists_6 hp ho
  · exact exists_7 hp ho
  · exact exists_8 hp ho
  · exact exists_9 hp ho
  · exact exists_10 hp ho
  · exact exists_11 hp ho
  · exact exists_12 hp ho
  · exact exists_13 hp ho
  · exact exists_14 hp ho
  · exact exists_15 hp ho
  · exact exists_16 hp ho
  · exact exists_17 hp ho
  · exact exists_18 hp ho
  · exact exists_19 hp ho
  · exact exists_20 hp ho
  · exact exists_21 hp ho
  · exact exists_22 hp ho
private theorem exists_block_23_42 (q : ℕ) (hlo : 23 ≤ q) (hhi : q ≤ 42) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_23 hp ho
  · exact exists_24 hp ho
  · exact exists_25 hp ho
  · exact exists_26 hp ho
  · exact exists_27 hp ho
  · exact exists_28 hp ho
  · exact exists_29 hp ho
  · exact exists_30 hp ho
  · exact exists_31 hp ho
  · exact exists_32 hp ho
  · exact exists_33 hp ho
  · exact exists_34 hp ho
  · exact exists_35 hp ho
  · exact exists_36 hp ho
  · exact exists_37 hp ho
  · exact exists_38 hp ho
  · exact exists_39 hp ho
  · exact exists_40 hp ho
  · exact exists_41 hp ho
  · exact exists_42 hp ho
private theorem exists_block_43_62 (q : ℕ) (hlo : 43 ≤ q) (hhi : q ≤ 62) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_43 hp ho
  · exact exists_44 hp ho
  · exact exists_45 hp ho
  · exact exists_46 hp ho
  · exact exists_47 hp ho
  · exact exists_48 hp ho
  · exact exists_49 hp ho
  · exact exists_50 hp ho
  · exact exists_51 hp ho
  · exact exists_52 hp ho
  · exact exists_53 hp ho
  · exact exists_54 hp ho
  · exact exists_55 hp ho
  · exact exists_56 hp ho
  · exact exists_57 hp ho
  · exact exists_58 hp ho
  · exact exists_59 hp ho
  · exact exists_60 hp ho
  · exact exists_61 hp ho
  · exact exists_62 hp ho
private theorem exists_block_63_82 (q : ℕ) (hlo : 63 ≤ q) (hhi : q ≤ 82) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_63 hp ho
  · exact exists_64 hp ho
  · exact exists_65 hp ho
  · exact exists_66 hp ho
  · exact exists_67 hp ho
  · exact exists_68 hp ho
  · exact exists_69 hp ho
  · exact exists_70 hp ho
  · exact exists_71 hp ho
  · exact exists_72 hp ho
  · exact exists_73 hp ho
  · exact exists_74 hp ho
  · exact exists_75 hp ho
  · exact exists_76 hp ho
  · exact exists_77 hp ho
  · exact exists_78 hp ho
  · exact exists_79 hp ho
  · exact exists_80 hp ho
  · exact exists_81 hp ho
  · exact exists_82 hp ho
private theorem exists_block_83_102 (q : ℕ) (hlo : 83 ≤ q) (hhi : q ≤ 102) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_83 hp ho
  · exact exists_84 hp ho
  · exact exists_85 hp ho
  · exact exists_86 hp ho
  · exact exists_87 hp ho
  · exact exists_88 hp ho
  · exact exists_89 hp ho
  · exact exists_90 hp ho
  · exact exists_91 hp ho
  · exact exists_92 hp ho
  · exact exists_93 hp ho
  · exact exists_94 hp ho
  · exact exists_95 hp ho
  · exact exists_96 hp ho
  · exact exists_97 hp ho
  · exact exists_98 hp ho
  · exact exists_99 hp ho
  · exact exists_100 hp ho
  · exact exists_101 hp ho
  · exact exists_102 hp ho
private theorem exists_block_103_122 (q : ℕ) (hlo : 103 ≤ q) (hhi : q ≤ 122) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_103 hp ho
  · exact exists_104 hp ho
  · exact exists_105 hp ho
  · exact exists_106 hp ho
  · exact exists_107 hp ho
  · exact exists_108 hp ho
  · exact exists_109 hp ho
  · exact exists_110 hp ho
  · exact exists_111 hp ho
  · exact exists_112 hp ho
  · exact exists_113 hp ho
  · exact exists_114 hp ho
  · exact exists_115 hp ho
  · exact exists_116 hp ho
  · exact exists_117 hp ho
  · exact exists_118 hp ho
  · exact exists_119 hp ho
  · exact exists_120 hp ho
  · exact exists_121 hp ho
  · exact exists_122 hp ho
private theorem exists_block_123_142 (q : ℕ) (hlo : 123 ≤ q) (hhi : q ≤ 142) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_123 hp ho
  · exact exists_124 hp ho
  · exact exists_125 hp ho
  · exact exists_126 hp ho
  · exact exists_127 hp ho
  · exact exists_128 hp ho
  · exact exists_129 hp ho
  · exact exists_130 hp ho
  · exact exists_131 hp ho
  · exact exists_132 hp ho
  · exact exists_133 hp ho
  · exact exists_134 hp ho
  · exact exists_135 hp ho
  · exact exists_136 hp ho
  · exact exists_137 hp ho
  · exact exists_138 hp ho
  · exact exists_139 hp ho
  · exact exists_140 hp ho
  · exact exists_141 hp ho
  · exact exists_142 hp ho
private theorem exists_block_143_162 (q : ℕ) (hlo : 143 ≤ q) (hhi : q ≤ 162) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_143 hp ho
  · exact exists_144 hp ho
  · exact exists_145 hp ho
  · exact exists_146 hp ho
  · exact exists_147 hp ho
  · exact exists_148 hp ho
  · exact exists_149 hp ho
  · exact exists_150 hp ho
  · exact exists_151 hp ho
  · exact exists_152 hp ho
  · exact exists_153 hp ho
  · exact exists_154 hp ho
  · exact exists_155 hp ho
  · exact exists_156 hp ho
  · exact exists_157 hp ho
  · exact exists_158 hp ho
  · exact exists_159 hp ho
  · exact exists_160 hp ho
  · exact exists_161 hp ho
  · exact exists_162 hp ho
private theorem exists_block_163_182 (q : ℕ) (hlo : 163 ≤ q) (hhi : q ≤ 182) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_163 hp ho
  · exact exists_164 hp ho
  · exact exists_165 hp ho
  · exact exists_166 hp ho
  · exact exists_167 hp ho
  · exact exists_168 hp ho
  · exact exists_169 hp ho
  · exact exists_170 hp ho
  · exact exists_171 hp ho
  · exact exists_172 hp ho
  · exact exists_173 hp ho
  · exact exists_174 hp ho
  · exact exists_175 hp ho
  · exact exists_176 hp ho
  · exact exists_177 hp ho
  · exact exists_178 hp ho
  · exact exists_179 hp ho
  · exact exists_180 hp ho
  · exact exists_181 hp ho
  · exact exists_182 hp ho
private theorem exists_block_183_200 (q : ℕ) (hlo : 183 ≤ q) (hhi : q ≤ 200) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  interval_cases q
  · exact exists_183 hp ho
  · exact exists_184 hp ho
  · exact exists_185 hp ho
  · exact exists_186 hp ho
  · exact exists_187 hp ho
  · exact exists_188 hp ho
  · exact exists_189 hp ho
  · exact exists_190 hp ho
  · exact exists_191 hp ho
  · exact exists_192 hp ho
  · exact exists_193 hp ho
  · exact exists_194 hp ho
  · exact exists_195 hp ho
  · exact exists_196 hp ho
  · exact exists_197 hp ho
  · exact exists_198 hp ho
  · exact exists_199 hp ho
  · exact exists_200 hp ho

private theorem exists_of_range (q : ℕ) (hlo : 3 ≤ q) (hN : q ≤ 200) (hp : Nat.Prime q) (ho : Odd q) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  rcases Nat.lt_or_ge q 23 with h23 | h23
  · exact exists_block_3_22 q hlo (Nat.lt_succ_iff.mp h23) hp ho
  rcases Nat.lt_or_ge q 43 with h43 | h43
  · exact exists_block_23_42 q h23 (Nat.lt_succ_iff.mp h43) hp ho
  rcases Nat.lt_or_ge q 63 with h63 | h63
  · exact exists_block_43_62 q h43 (Nat.lt_succ_iff.mp h63) hp ho
  rcases Nat.lt_or_ge q 83 with h83 | h83
  · exact exists_block_63_82 q h63 (Nat.lt_succ_iff.mp h83) hp ho
  rcases Nat.lt_or_ge q 103 with h103 | h103
  · exact exists_block_83_102 q h83 (Nat.lt_succ_iff.mp h103) hp ho
  rcases Nat.lt_or_ge q 123 with h123 | h123
  · exact exists_block_103_122 q h103 (Nat.lt_succ_iff.mp h123) hp ho
  rcases Nat.lt_or_ge q 143 with h143 | h143
  · exact exists_block_123_142 q h123 (Nat.lt_succ_iff.mp h143) hp ho
  rcases Nat.lt_or_ge q 163 with h163 | h163
  · exact exists_block_143_162 q h143 (Nat.lt_succ_iff.mp h163) hp ho
  rcases Nat.lt_or_ge q 183 with h183 | h183
  · exact exists_block_163_182 q h163 (Nat.lt_succ_iff.mp h183) hp ho
  exact exists_block_183_200 q h183 hN hp ho

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → q ≤ 200 → ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → 200 < q → ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2

theorem H1_holds : H1 := by
  intro q hp ho hhi
  have h3 : 3 ≤ q := by have := hp.two_le; rcases ho with ⟨k, hk⟩; omega
  exact exists_of_range q h3 hhi hp ho

theorem main : H1 → H2 → OMA.R_mo_417511_R1_H2_R1.H1 := by
  intro h1 h2 q hp ho
  rcases Nat.lt_or_ge 200 q with h | h
  · exact h2 q hp ho h
  · exact h1 q hp ho h

end OMA.R_mo_417511_R1_H2_R1_H1_R1
