import OMAReductions.R_oeis_a248568_R1
import Mathlib

/-
  Every n with 2 ≤ n ≤ 151: if n is odd and composite, n + 1 = p + q with p, q prime.
  The leftover is every n > 151.
-/

namespace OMA.R_oeis_a248568_R1_H1_R1

private theorem exists_2 (ho : Odd 2) (hnp : ¬ Nat.Prime 2) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2+1 :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) (hnp : ¬ Nat.Prime 3) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=3+1 :=
  absurd hnp (by norm_num)
private theorem exists_4 (ho : Odd 4) (hnp : ¬ Nat.Prime 4) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=4+1 :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) (hnp : ¬ Nat.Prime 5) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=5+1 :=
  absurd hnp (by norm_num)
private theorem exists_6 (ho : Odd 6) (hnp : ¬ Nat.Prime 6) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=6+1 :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) (hnp : ¬ Nat.Prime 7) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=7+1 :=
  absurd hnp (by norm_num)
private theorem exists_8 (ho : Odd 8) (hnp : ¬ Nat.Prime 8) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=8+1 :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) (hnp : ¬ Nat.Prime 9) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=9+1 :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) (hnp : ¬ Nat.Prime 10) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=10+1 :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) (hnp : ¬ Nat.Prime 11) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=11+1 :=
  absurd hnp (by norm_num)
private theorem exists_12 (ho : Odd 12) (hnp : ¬ Nat.Prime 12) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=12+1 :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) (hnp : ¬ Nat.Prime 13) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=13+1 :=
  absurd hnp (by norm_num)
private theorem exists_14 (ho : Odd 14) (hnp : ¬ Nat.Prime 14) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=14+1 :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) (hnp : ¬ Nat.Prime 15) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=15+1 :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) (hnp : ¬ Nat.Prime 16) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=16+1 :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) (hnp : ¬ Nat.Prime 17) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=17+1 :=
  absurd hnp (by norm_num)
private theorem exists_18 (ho : Odd 18) (hnp : ¬ Nat.Prime 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=18+1 :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) (hnp : ¬ Nat.Prime 19) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=19+1 :=
  absurd hnp (by norm_num)
private theorem exists_20 (ho : Odd 20) (hnp : ¬ Nat.Prime 20) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=20+1 :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) (hnp : ¬ Nat.Prime 21) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=21+1 :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) (hnp : ¬ Nat.Prime 22) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=22+1 :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) (hnp : ¬ Nat.Prime 23) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=23+1 :=
  absurd hnp (by norm_num)
private theorem exists_24 (ho : Odd 24) (hnp : ¬ Nat.Prime 24) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=24+1 :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) (hnp : ¬ Nat.Prime 25) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=25+1 :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) (hnp : ¬ Nat.Prime 26) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=26+1 :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) (hnp : ¬ Nat.Prime 27) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=27+1 :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) (hnp : ¬ Nat.Prime 28) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=28+1 :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) (hnp : ¬ Nat.Prime 29) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=29+1 :=
  absurd hnp (by norm_num)
private theorem exists_30 (ho : Odd 30) (hnp : ¬ Nat.Prime 30) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=30+1 :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) (hnp : ¬ Nat.Prime 31) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=31+1 :=
  absurd hnp (by norm_num)
private theorem exists_32 (ho : Odd 32) (hnp : ¬ Nat.Prime 32) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=32+1 :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) (hnp : ¬ Nat.Prime 33) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=33+1 :=
  ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) (hnp : ¬ Nat.Prime 34) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=34+1 :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) (hnp : ¬ Nat.Prime 35) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=35+1 :=
  ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) (hnp : ¬ Nat.Prime 36) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=36+1 :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) (hnp : ¬ Nat.Prime 37) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=37+1 :=
  absurd hnp (by norm_num)
private theorem exists_38 (ho : Odd 38) (hnp : ¬ Nat.Prime 38) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=38+1 :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) (hnp : ¬ Nat.Prime 39) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=39+1 :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) (hnp : ¬ Nat.Prime 40) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=40+1 :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) (hnp : ¬ Nat.Prime 41) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=41+1 :=
  absurd hnp (by norm_num)
private theorem exists_42 (ho : Odd 42) (hnp : ¬ Nat.Prime 42) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=42+1 :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) (hnp : ¬ Nat.Prime 43) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=43+1 :=
  absurd hnp (by norm_num)
private theorem exists_44 (ho : Odd 44) (hnp : ¬ Nat.Prime 44) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=44+1 :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) (hnp : ¬ Nat.Prime 45) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=45+1 :=
  ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) (hnp : ¬ Nat.Prime 46) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=46+1 :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) (hnp : ¬ Nat.Prime 47) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=47+1 :=
  absurd hnp (by norm_num)
private theorem exists_48 (ho : Odd 48) (hnp : ¬ Nat.Prime 48) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=48+1 :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) (hnp : ¬ Nat.Prime 49) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=49+1 :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) (hnp : ¬ Nat.Prime 50) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=50+1 :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) (hnp : ¬ Nat.Prime 51) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=51+1 :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) (hnp : ¬ Nat.Prime 52) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=52+1 :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) (hnp : ¬ Nat.Prime 53) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=53+1 :=
  absurd hnp (by norm_num)
private theorem exists_54 (ho : Odd 54) (hnp : ¬ Nat.Prime 54) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=54+1 :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) (hnp : ¬ Nat.Prime 55) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=55+1 :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) (hnp : ¬ Nat.Prime 56) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=56+1 :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) (hnp : ¬ Nat.Prime 57) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=57+1 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) (hnp : ¬ Nat.Prime 58) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=58+1 :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) (hnp : ¬ Nat.Prime 59) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=59+1 :=
  absurd hnp (by norm_num)
private theorem exists_60 (ho : Odd 60) (hnp : ¬ Nat.Prime 60) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=60+1 :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) (hnp : ¬ Nat.Prime 61) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=61+1 :=
  absurd hnp (by norm_num)
private theorem exists_62 (ho : Odd 62) (hnp : ¬ Nat.Prime 62) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=62+1 :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) (hnp : ¬ Nat.Prime 63) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=63+1 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) (hnp : ¬ Nat.Prime 64) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=64+1 :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) (hnp : ¬ Nat.Prime 65) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=65+1 :=
  ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) (hnp : ¬ Nat.Prime 66) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=66+1 :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) (hnp : ¬ Nat.Prime 67) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=67+1 :=
  absurd hnp (by norm_num)
private theorem exists_68 (ho : Odd 68) (hnp : ¬ Nat.Prime 68) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=68+1 :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) (hnp : ¬ Nat.Prime 69) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=69+1 :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) (hnp : ¬ Nat.Prime 70) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=70+1 :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) (hnp : ¬ Nat.Prime 71) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=71+1 :=
  absurd hnp (by norm_num)
private theorem exists_72 (ho : Odd 72) (hnp : ¬ Nat.Prime 72) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=72+1 :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) (hnp : ¬ Nat.Prime 73) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=73+1 :=
  absurd hnp (by norm_num)
private theorem exists_74 (ho : Odd 74) (hnp : ¬ Nat.Prime 74) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=74+1 :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) (hnp : ¬ Nat.Prime 75) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=75+1 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) (hnp : ¬ Nat.Prime 76) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=76+1 :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) (hnp : ¬ Nat.Prime 77) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=77+1 :=
  ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) (hnp : ¬ Nat.Prime 78) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=78+1 :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) (hnp : ¬ Nat.Prime 79) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=79+1 :=
  absurd hnp (by norm_num)
private theorem exists_80 (ho : Odd 80) (hnp : ¬ Nat.Prime 80) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=80+1 :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) (hnp : ¬ Nat.Prime 81) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=81+1 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) (hnp : ¬ Nat.Prime 82) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=82+1 :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) (hnp : ¬ Nat.Prime 83) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=83+1 :=
  absurd hnp (by norm_num)
private theorem exists_84 (ho : Odd 84) (hnp : ¬ Nat.Prime 84) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=84+1 :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) (hnp : ¬ Nat.Prime 85) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=85+1 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) (hnp : ¬ Nat.Prime 86) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=86+1 :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) (hnp : ¬ Nat.Prime 87) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=87+1 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) (hnp : ¬ Nat.Prime 88) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=88+1 :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) (hnp : ¬ Nat.Prime 89) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=89+1 :=
  absurd hnp (by norm_num)
private theorem exists_90 (ho : Odd 90) (hnp : ¬ Nat.Prime 90) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=90+1 :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) (hnp : ¬ Nat.Prime 91) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=91+1 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) (hnp : ¬ Nat.Prime 92) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=92+1 :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) (hnp : ¬ Nat.Prime 93) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=93+1 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) (hnp : ¬ Nat.Prime 94) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=94+1 :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) (hnp : ¬ Nat.Prime 95) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=95+1 :=
  ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) (hnp : ¬ Nat.Prime 96) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=96+1 :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) (hnp : ¬ Nat.Prime 97) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=97+1 :=
  absurd hnp (by norm_num)
private theorem exists_98 (ho : Odd 98) (hnp : ¬ Nat.Prime 98) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=98+1 :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) (hnp : ¬ Nat.Prime 99) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=99+1 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) (hnp : ¬ Nat.Prime 100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=100+1 :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) (hnp : ¬ Nat.Prime 101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=101+1 :=
  absurd hnp (by norm_num)
private theorem exists_102 (ho : Odd 102) (hnp : ¬ Nat.Prime 102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=102+1 :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) (hnp : ¬ Nat.Prime 103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=103+1 :=
  absurd hnp (by norm_num)
private theorem exists_104 (ho : Odd 104) (hnp : ¬ Nat.Prime 104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=104+1 :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) (hnp : ¬ Nat.Prime 105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=105+1 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) (hnp : ¬ Nat.Prime 106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=106+1 :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) (hnp : ¬ Nat.Prime 107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=107+1 :=
  absurd hnp (by norm_num)
private theorem exists_108 (ho : Odd 108) (hnp : ¬ Nat.Prime 108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=108+1 :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) (hnp : ¬ Nat.Prime 109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=109+1 :=
  absurd hnp (by norm_num)
private theorem exists_110 (ho : Odd 110) (hnp : ¬ Nat.Prime 110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=110+1 :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) (hnp : ¬ Nat.Prime 111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=111+1 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) (hnp : ¬ Nat.Prime 112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=112+1 :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) (hnp : ¬ Nat.Prime 113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=113+1 :=
  absurd hnp (by norm_num)
private theorem exists_114 (ho : Odd 114) (hnp : ¬ Nat.Prime 114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=114+1 :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) (hnp : ¬ Nat.Prime 115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=115+1 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) (hnp : ¬ Nat.Prime 116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=116+1 :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) (hnp : ¬ Nat.Prime 117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=117+1 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) (hnp : ¬ Nat.Prime 118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=118+1 :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) (hnp : ¬ Nat.Prime 119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=119+1 :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) (hnp : ¬ Nat.Prime 120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=120+1 :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) (hnp : ¬ Nat.Prime 121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=121+1 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) (hnp : ¬ Nat.Prime 122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=122+1 :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) (hnp : ¬ Nat.Prime 123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=123+1 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) (hnp : ¬ Nat.Prime 124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=124+1 :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) (hnp : ¬ Nat.Prime 125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=125+1 :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) (hnp : ¬ Nat.Prime 126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=126+1 :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) (hnp : ¬ Nat.Prime 127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=127+1 :=
  absurd hnp (by norm_num)
private theorem exists_128 (ho : Odd 128) (hnp : ¬ Nat.Prime 128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=128+1 :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) (hnp : ¬ Nat.Prime 129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=129+1 :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) (hnp : ¬ Nat.Prime 130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=130+1 :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) (hnp : ¬ Nat.Prime 131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=131+1 :=
  absurd hnp (by norm_num)
private theorem exists_132 (ho : Odd 132) (hnp : ¬ Nat.Prime 132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=132+1 :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) (hnp : ¬ Nat.Prime 133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=133+1 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) (hnp : ¬ Nat.Prime 134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=134+1 :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) (hnp : ¬ Nat.Prime 135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=135+1 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) (hnp : ¬ Nat.Prime 136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=136+1 :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) (hnp : ¬ Nat.Prime 137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=137+1 :=
  absurd hnp (by norm_num)
private theorem exists_138 (ho : Odd 138) (hnp : ¬ Nat.Prime 138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=138+1 :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) (hnp : ¬ Nat.Prime 139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=139+1 :=
  absurd hnp (by norm_num)
private theorem exists_140 (ho : Odd 140) (hnp : ¬ Nat.Prime 140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=140+1 :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) (hnp : ¬ Nat.Prime 141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=141+1 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) (hnp : ¬ Nat.Prime 142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=142+1 :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) (hnp : ¬ Nat.Prime 143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=143+1 :=
  ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) (hnp : ¬ Nat.Prime 144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=144+1 :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) (hnp : ¬ Nat.Prime 145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=145+1 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) (hnp : ¬ Nat.Prime 146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=146+1 :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) (hnp : ¬ Nat.Prime 147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=147+1 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) (hnp : ¬ Nat.Prime 148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=148+1 :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) (hnp : ¬ Nat.Prime 149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=149+1 :=
  absurd hnp (by norm_num)
private theorem exists_150 (ho : Odd 150) (hnp : ¬ Nat.Prime 150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=150+1 :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) (hnp : ¬ Nat.Prime 151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=151+1 :=
  absurd hnp (by norm_num)
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_2 ho hnp
  · exact exists_3 ho hnp
  · exact exists_4 ho hnp
  · exact exists_5 ho hnp
  · exact exists_6 ho hnp
  · exact exists_7 ho hnp
  · exact exists_8 ho hnp
  · exact exists_9 ho hnp
  · exact exists_10 ho hnp
  · exact exists_11 ho hnp
  · exact exists_12 ho hnp
  · exact exists_13 ho hnp
  · exact exists_14 ho hnp
  · exact exists_15 ho hnp
  · exact exists_16 ho hnp
  · exact exists_17 ho hnp
  · exact exists_18 ho hnp
  · exact exists_19 ho hnp
  · exact exists_20 ho hnp
  · exact exists_21 ho hnp
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_22 ho hnp
  · exact exists_23 ho hnp
  · exact exists_24 ho hnp
  · exact exists_25 ho hnp
  · exact exists_26 ho hnp
  · exact exists_27 ho hnp
  · exact exists_28 ho hnp
  · exact exists_29 ho hnp
  · exact exists_30 ho hnp
  · exact exists_31 ho hnp
  · exact exists_32 ho hnp
  · exact exists_33 ho hnp
  · exact exists_34 ho hnp
  · exact exists_35 ho hnp
  · exact exists_36 ho hnp
  · exact exists_37 ho hnp
  · exact exists_38 ho hnp
  · exact exists_39 ho hnp
  · exact exists_40 ho hnp
  · exact exists_41 ho hnp
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_42 ho hnp
  · exact exists_43 ho hnp
  · exact exists_44 ho hnp
  · exact exists_45 ho hnp
  · exact exists_46 ho hnp
  · exact exists_47 ho hnp
  · exact exists_48 ho hnp
  · exact exists_49 ho hnp
  · exact exists_50 ho hnp
  · exact exists_51 ho hnp
  · exact exists_52 ho hnp
  · exact exists_53 ho hnp
  · exact exists_54 ho hnp
  · exact exists_55 ho hnp
  · exact exists_56 ho hnp
  · exact exists_57 ho hnp
  · exact exists_58 ho hnp
  · exact exists_59 ho hnp
  · exact exists_60 ho hnp
  · exact exists_61 ho hnp
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_62 ho hnp
  · exact exists_63 ho hnp
  · exact exists_64 ho hnp
  · exact exists_65 ho hnp
  · exact exists_66 ho hnp
  · exact exists_67 ho hnp
  · exact exists_68 ho hnp
  · exact exists_69 ho hnp
  · exact exists_70 ho hnp
  · exact exists_71 ho hnp
  · exact exists_72 ho hnp
  · exact exists_73 ho hnp
  · exact exists_74 ho hnp
  · exact exists_75 ho hnp
  · exact exists_76 ho hnp
  · exact exists_77 ho hnp
  · exact exists_78 ho hnp
  · exact exists_79 ho hnp
  · exact exists_80 ho hnp
  · exact exists_81 ho hnp
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_82 ho hnp
  · exact exists_83 ho hnp
  · exact exists_84 ho hnp
  · exact exists_85 ho hnp
  · exact exists_86 ho hnp
  · exact exists_87 ho hnp
  · exact exists_88 ho hnp
  · exact exists_89 ho hnp
  · exact exists_90 ho hnp
  · exact exists_91 ho hnp
  · exact exists_92 ho hnp
  · exact exists_93 ho hnp
  · exact exists_94 ho hnp
  · exact exists_95 ho hnp
  · exact exists_96 ho hnp
  · exact exists_97 ho hnp
  · exact exists_98 ho hnp
  · exact exists_99 ho hnp
  · exact exists_100 ho hnp
  · exact exists_101 ho hnp
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_102 ho hnp
  · exact exists_103 ho hnp
  · exact exists_104 ho hnp
  · exact exists_105 ho hnp
  · exact exists_106 ho hnp
  · exact exists_107 ho hnp
  · exact exists_108 ho hnp
  · exact exists_109 ho hnp
  · exact exists_110 ho hnp
  · exact exists_111 ho hnp
  · exact exists_112 ho hnp
  · exact exists_113 ho hnp
  · exact exists_114 ho hnp
  · exact exists_115 ho hnp
  · exact exists_116 ho hnp
  · exact exists_117 ho hnp
  · exact exists_118 ho hnp
  · exact exists_119 ho hnp
  · exact exists_120 ho hnp
  · exact exists_121 ho hnp
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_122 ho hnp
  · exact exists_123 ho hnp
  · exact exists_124 ho hnp
  · exact exists_125 ho hnp
  · exact exists_126 ho hnp
  · exact exists_127 ho hnp
  · exact exists_128 ho hnp
  · exact exists_129 ho hnp
  · exact exists_130 ho hnp
  · exact exists_131 ho hnp
  · exact exists_132 ho hnp
  · exact exists_133 ho hnp
  · exact exists_134 ho hnp
  · exact exists_135 ho hnp
  · exact exists_136 ho hnp
  · exact exists_137 ho hnp
  · exact exists_138 ho hnp
  · exact exists_139 ho hnp
  · exact exists_140 ho hnp
  · exact exists_141 ho hnp
private theorem exists_block_142_151 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 151) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  interval_cases n
  · exact exists_142 ho hnp
  · exact exists_143 ho hnp
  · exact exists_144 ho hnp
  · exact exists_145 ho hnp
  · exact exists_146 ho hnp
  · exact exists_147 ho hnp
  · exact exists_148 ho hnp
  · exact exists_149 ho hnp
  · exact exists_150 ho hnp
  · exact exists_151 ho hnp

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 151) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1 := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22) ho hnp
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) ho hnp
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) ho hnp
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) ho hnp
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) ho hnp
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) ho hnp
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) ho hnp
  exact exists_block_142_151 n h142 hN ho hnp

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → Odd n → ¬ n.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → Odd n → ¬ n.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

theorem H1_holds : H1 := by
  intro n hn hN ho hnp
  exact exists_of_range n hn hN ho hnp

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1.H1 := by
  intro h1 h2 n hl ho hnp
  rcases Nat.lt_or_ge 151 n with h | h
  · exact h2 n h ho hnp
  · exact h1 n hl h ho hnp

end OMA.R_oeis_a248568_R1_H1_R1
