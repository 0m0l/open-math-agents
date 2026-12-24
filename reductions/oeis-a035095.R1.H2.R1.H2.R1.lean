import OMAReductions.R_oeis_a035095_R1_H2_R1
import Mathlib

/-
  Every q with 5 ≤ q ≤ 154: if q is a prime ≡ 2 mod 3 with 2q+1 composite, some 6 ≤ k ≤ q has kq+1 prime.
  The leftover is every q > 154.
-/

namespace OMA.R_oeis_a035095_R1_H2_R1_H2_R1

private theorem exists_5 (hp : Nat.Prime 5) (hm : 5 % 3 = 2) (hx : ¬ (2*5+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 5 ∧ (k*5+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_6 (hp : Nat.Prime 6) (hm : 6 % 3 = 2) (hx : ¬ (2*6+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 6 ∧ (k*6+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (hm : 7 % 3 = 2) (hx : ¬ (2*7+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 7 ∧ (k*7+1).Prime :=
  absurd hm (by decide)
private theorem exists_8 (hp : Nat.Prime 8) (hm : 8 % 3 = 2) (hx : ¬ (2*8+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 8 ∧ (k*8+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (hm : 9 % 3 = 2) (hx : ¬ (2*9+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 9 ∧ (k*9+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (hm : 10 % 3 = 2) (hx : ¬ (2*10+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 10 ∧ (k*10+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (hm : 11 % 3 = 2) (hx : ¬ (2*11+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 11 ∧ (k*11+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_12 (hp : Nat.Prime 12) (hm : 12 % 3 = 2) (hx : ¬ (2*12+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 12 ∧ (k*12+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (hm : 13 % 3 = 2) (hx : ¬ (2*13+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 13 ∧ (k*13+1).Prime :=
  absurd hm (by decide)
private theorem exists_14 (hp : Nat.Prime 14) (hm : 14 % 3 = 2) (hx : ¬ (2*14+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 14 ∧ (k*14+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (hm : 15 % 3 = 2) (hx : ¬ (2*15+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 15 ∧ (k*15+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (hm : 16 % 3 = 2) (hx : ¬ (2*16+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 16 ∧ (k*16+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (hm : 17 % 3 = 2) (hx : ¬ (2*17+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 17 ∧ (k*17+1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) (hm : 18 % 3 = 2) (hx : ¬ (2*18+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 18 ∧ (k*18+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (hm : 19 % 3 = 2) (hx : ¬ (2*19+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 19 ∧ (k*19+1).Prime :=
  absurd hm (by decide)
private theorem exists_20 (hp : Nat.Prime 20) (hm : 20 % 3 = 2) (hx : ¬ (2*20+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 20 ∧ (k*20+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (hm : 21 % 3 = 2) (hx : ¬ (2*21+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 21 ∧ (k*21+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (hm : 22 % 3 = 2) (hx : ¬ (2*22+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 22 ∧ (k*22+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (hm : 23 % 3 = 2) (hx : ¬ (2*23+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 23 ∧ (k*23+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_24 (hp : Nat.Prime 24) (hm : 24 % 3 = 2) (hx : ¬ (2*24+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 24 ∧ (k*24+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (hm : 25 % 3 = 2) (hx : ¬ (2*25+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 25 ∧ (k*25+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (hm : 26 % 3 = 2) (hx : ¬ (2*26+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 26 ∧ (k*26+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (hm : 27 % 3 = 2) (hx : ¬ (2*27+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 27 ∧ (k*27+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (hm : 28 % 3 = 2) (hx : ¬ (2*28+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 28 ∧ (k*28+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (hm : 29 % 3 = 2) (hx : ¬ (2*29+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 29 ∧ (k*29+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_30 (hp : Nat.Prime 30) (hm : 30 % 3 = 2) (hx : ¬ (2*30+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 30 ∧ (k*30+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (hm : 31 % 3 = 2) (hx : ¬ (2*31+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 31 ∧ (k*31+1).Prime :=
  absurd hm (by decide)
private theorem exists_32 (hp : Nat.Prime 32) (hm : 32 % 3 = 2) (hx : ¬ (2*32+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 32 ∧ (k*32+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (hm : 33 % 3 = 2) (hx : ¬ (2*33+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 33 ∧ (k*33+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (hm : 34 % 3 = 2) (hx : ¬ (2*34+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 34 ∧ (k*34+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (hm : 35 % 3 = 2) (hx : ¬ (2*35+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 35 ∧ (k*35+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (hm : 36 % 3 = 2) (hx : ¬ (2*36+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 36 ∧ (k*36+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (hm : 37 % 3 = 2) (hx : ¬ (2*37+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 37 ∧ (k*37+1).Prime :=
  absurd hm (by decide)
private theorem exists_38 (hp : Nat.Prime 38) (hm : 38 % 3 = 2) (hx : ¬ (2*38+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 38 ∧ (k*38+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (hm : 39 % 3 = 2) (hx : ¬ (2*39+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 39 ∧ (k*39+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (hm : 40 % 3 = 2) (hx : ¬ (2*40+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 40 ∧ (k*40+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (hm : 41 % 3 = 2) (hx : ¬ (2*41+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 41 ∧ (k*41+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_42 (hp : Nat.Prime 42) (hm : 42 % 3 = 2) (hx : ¬ (2*42+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 42 ∧ (k*42+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (hm : 43 % 3 = 2) (hx : ¬ (2*43+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 43 ∧ (k*43+1).Prime :=
  absurd hm (by decide)
private theorem exists_44 (hp : Nat.Prime 44) (hm : 44 % 3 = 2) (hx : ¬ (2*44+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 44 ∧ (k*44+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (hm : 45 % 3 = 2) (hx : ¬ (2*45+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 45 ∧ (k*45+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (hm : 46 % 3 = 2) (hx : ¬ (2*46+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 46 ∧ (k*46+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (hm : 47 % 3 = 2) (hx : ¬ (2*47+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 47 ∧ (k*47+1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (hm : 48 % 3 = 2) (hx : ¬ (2*48+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 48 ∧ (k*48+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (hm : 49 % 3 = 2) (hx : ¬ (2*49+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 49 ∧ (k*49+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (hm : 50 % 3 = 2) (hx : ¬ (2*50+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 50 ∧ (k*50+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (hm : 51 % 3 = 2) (hx : ¬ (2*51+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 51 ∧ (k*51+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (hm : 52 % 3 = 2) (hx : ¬ (2*52+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 52 ∧ (k*52+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (hm : 53 % 3 = 2) (hx : ¬ (2*53+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 53 ∧ (k*53+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_54 (hp : Nat.Prime 54) (hm : 54 % 3 = 2) (hx : ¬ (2*54+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 54 ∧ (k*54+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (hm : 55 % 3 = 2) (hx : ¬ (2*55+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 55 ∧ (k*55+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (hm : 56 % 3 = 2) (hx : ¬ (2*56+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 56 ∧ (k*56+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (hm : 57 % 3 = 2) (hx : ¬ (2*57+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 57 ∧ (k*57+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (hm : 58 % 3 = 2) (hx : ¬ (2*58+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 58 ∧ (k*58+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (hm : 59 % 3 = 2) (hx : ¬ (2*59+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 59 ∧ (k*59+1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (hm : 60 % 3 = 2) (hx : ¬ (2*60+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 60 ∧ (k*60+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (hm : 61 % 3 = 2) (hx : ¬ (2*61+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 61 ∧ (k*61+1).Prime :=
  absurd hm (by decide)
private theorem exists_62 (hp : Nat.Prime 62) (hm : 62 % 3 = 2) (hx : ¬ (2*62+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 62 ∧ (k*62+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (hm : 63 % 3 = 2) (hx : ¬ (2*63+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 63 ∧ (k*63+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (hm : 64 % 3 = 2) (hx : ¬ (2*64+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 64 ∧ (k*64+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (hm : 65 % 3 = 2) (hx : ¬ (2*65+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 65 ∧ (k*65+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (hm : 66 % 3 = 2) (hx : ¬ (2*66+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 66 ∧ (k*66+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (hm : 67 % 3 = 2) (hx : ¬ (2*67+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 67 ∧ (k*67+1).Prime :=
  absurd hm (by decide)
private theorem exists_68 (hp : Nat.Prime 68) (hm : 68 % 3 = 2) (hx : ¬ (2*68+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 68 ∧ (k*68+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (hm : 69 % 3 = 2) (hx : ¬ (2*69+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 69 ∧ (k*69+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (hm : 70 % 3 = 2) (hx : ¬ (2*70+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 70 ∧ (k*70+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (hm : 71 % 3 = 2) (hx : ¬ (2*71+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 71 ∧ (k*71+1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (hm : 72 % 3 = 2) (hx : ¬ (2*72+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 72 ∧ (k*72+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (hm : 73 % 3 = 2) (hx : ¬ (2*73+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 73 ∧ (k*73+1).Prime :=
  absurd hm (by decide)
private theorem exists_74 (hp : Nat.Prime 74) (hm : 74 % 3 = 2) (hx : ¬ (2*74+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 74 ∧ (k*74+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (hm : 75 % 3 = 2) (hx : ¬ (2*75+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 75 ∧ (k*75+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (hm : 76 % 3 = 2) (hx : ¬ (2*76+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 76 ∧ (k*76+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (hm : 77 % 3 = 2) (hx : ¬ (2*77+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 77 ∧ (k*77+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (hm : 78 % 3 = 2) (hx : ¬ (2*78+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 78 ∧ (k*78+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (hm : 79 % 3 = 2) (hx : ¬ (2*79+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 79 ∧ (k*79+1).Prime :=
  absurd hm (by decide)
private theorem exists_80 (hp : Nat.Prime 80) (hm : 80 % 3 = 2) (hx : ¬ (2*80+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 80 ∧ (k*80+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (hm : 81 % 3 = 2) (hx : ¬ (2*81+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 81 ∧ (k*81+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (hm : 82 % 3 = 2) (hx : ¬ (2*82+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 82 ∧ (k*82+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (hm : 83 % 3 = 2) (hx : ¬ (2*83+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 83 ∧ (k*83+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_84 (hp : Nat.Prime 84) (hm : 84 % 3 = 2) (hx : ¬ (2*84+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 84 ∧ (k*84+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (hm : 85 % 3 = 2) (hx : ¬ (2*85+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 85 ∧ (k*85+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (hm : 86 % 3 = 2) (hx : ¬ (2*86+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 86 ∧ (k*86+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (hm : 87 % 3 = 2) (hx : ¬ (2*87+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 87 ∧ (k*87+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (hm : 88 % 3 = 2) (hx : ¬ (2*88+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 88 ∧ (k*88+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (hm : 89 % 3 = 2) (hx : ¬ (2*89+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 89 ∧ (k*89+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_90 (hp : Nat.Prime 90) (hm : 90 % 3 = 2) (hx : ¬ (2*90+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 90 ∧ (k*90+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (hm : 91 % 3 = 2) (hx : ¬ (2*91+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 91 ∧ (k*91+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (hm : 92 % 3 = 2) (hx : ¬ (2*92+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 92 ∧ (k*92+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (hm : 93 % 3 = 2) (hx : ¬ (2*93+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 93 ∧ (k*93+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (hm : 94 % 3 = 2) (hx : ¬ (2*94+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 94 ∧ (k*94+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (hm : 95 % 3 = 2) (hx : ¬ (2*95+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 95 ∧ (k*95+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (hm : 96 % 3 = 2) (hx : ¬ (2*96+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 96 ∧ (k*96+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (hm : 97 % 3 = 2) (hx : ¬ (2*97+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 97 ∧ (k*97+1).Prime :=
  absurd hm (by decide)
private theorem exists_98 (hp : Nat.Prime 98) (hm : 98 % 3 = 2) (hx : ¬ (2*98+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 98 ∧ (k*98+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (hm : 99 % 3 = 2) (hx : ¬ (2*99+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 99 ∧ (k*99+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (hm : 100 % 3 = 2) (hx : ¬ (2*100+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 100 ∧ (k*100+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (hm : 101 % 3 = 2) (hx : ¬ (2*101+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 101 ∧ (k*101+1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (hm : 102 % 3 = 2) (hx : ¬ (2*102+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 102 ∧ (k*102+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (hm : 103 % 3 = 2) (hx : ¬ (2*103+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 103 ∧ (k*103+1).Prime :=
  absurd hm (by decide)
private theorem exists_104 (hp : Nat.Prime 104) (hm : 104 % 3 = 2) (hx : ¬ (2*104+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 104 ∧ (k*104+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (hm : 105 % 3 = 2) (hx : ¬ (2*105+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 105 ∧ (k*105+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (hm : 106 % 3 = 2) (hx : ¬ (2*106+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 106 ∧ (k*106+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (hm : 107 % 3 = 2) (hx : ¬ (2*107+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 107 ∧ (k*107+1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (hm : 108 % 3 = 2) (hx : ¬ (2*108+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 108 ∧ (k*108+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (hm : 109 % 3 = 2) (hx : ¬ (2*109+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 109 ∧ (k*109+1).Prime :=
  absurd hm (by decide)
private theorem exists_110 (hp : Nat.Prime 110) (hm : 110 % 3 = 2) (hx : ¬ (2*110+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 110 ∧ (k*110+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (hm : 111 % 3 = 2) (hx : ¬ (2*111+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 111 ∧ (k*111+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (hm : 112 % 3 = 2) (hx : ¬ (2*112+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 112 ∧ (k*112+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (hm : 113 % 3 = 2) (hx : ¬ (2*113+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 113 ∧ (k*113+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_114 (hp : Nat.Prime 114) (hm : 114 % 3 = 2) (hx : ¬ (2*114+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 114 ∧ (k*114+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (hm : 115 % 3 = 2) (hx : ¬ (2*115+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 115 ∧ (k*115+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (hm : 116 % 3 = 2) (hx : ¬ (2*116+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 116 ∧ (k*116+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (hm : 117 % 3 = 2) (hx : ¬ (2*117+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 117 ∧ (k*117+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (hm : 118 % 3 = 2) (hx : ¬ (2*118+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 118 ∧ (k*118+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (hm : 119 % 3 = 2) (hx : ¬ (2*119+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 119 ∧ (k*119+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (hm : 120 % 3 = 2) (hx : ¬ (2*120+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 120 ∧ (k*120+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (hm : 121 % 3 = 2) (hx : ¬ (2*121+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 121 ∧ (k*121+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (hm : 122 % 3 = 2) (hx : ¬ (2*122+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 122 ∧ (k*122+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (hm : 123 % 3 = 2) (hx : ¬ (2*123+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 123 ∧ (k*123+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (hm : 124 % 3 = 2) (hx : ¬ (2*124+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 124 ∧ (k*124+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (hm : 125 % 3 = 2) (hx : ¬ (2*125+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 125 ∧ (k*125+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (hm : 126 % 3 = 2) (hx : ¬ (2*126+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 126 ∧ (k*126+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (hm : 127 % 3 = 2) (hx : ¬ (2*127+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 127 ∧ (k*127+1).Prime :=
  absurd hm (by decide)
private theorem exists_128 (hp : Nat.Prime 128) (hm : 128 % 3 = 2) (hx : ¬ (2*128+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 128 ∧ (k*128+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (hm : 129 % 3 = 2) (hx : ¬ (2*129+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 129 ∧ (k*129+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (hm : 130 % 3 = 2) (hx : ¬ (2*130+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 130 ∧ (k*130+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (hm : 131 % 3 = 2) (hx : ¬ (2*131+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 131 ∧ (k*131+1).Prime :=
  (hx (by norm_num)).elim
private theorem exists_132 (hp : Nat.Prime 132) (hm : 132 % 3 = 2) (hx : ¬ (2*132+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 132 ∧ (k*132+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (hm : 133 % 3 = 2) (hx : ¬ (2*133+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 133 ∧ (k*133+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (hm : 134 % 3 = 2) (hx : ¬ (2*134+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 134 ∧ (k*134+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (hm : 135 % 3 = 2) (hx : ¬ (2*135+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 135 ∧ (k*135+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (hm : 136 % 3 = 2) (hx : ¬ (2*136+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 136 ∧ (k*136+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (hm : 137 % 3 = 2) (hx : ¬ (2*137+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 137 ∧ (k*137+1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (hm : 138 % 3 = 2) (hx : ¬ (2*138+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 138 ∧ (k*138+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (hm : 139 % 3 = 2) (hx : ¬ (2*139+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 139 ∧ (k*139+1).Prime :=
  absurd hm (by decide)
private theorem exists_140 (hp : Nat.Prime 140) (hm : 140 % 3 = 2) (hx : ¬ (2*140+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 140 ∧ (k*140+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (hm : 141 % 3 = 2) (hx : ¬ (2*141+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 141 ∧ (k*141+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (hm : 142 % 3 = 2) (hx : ¬ (2*142+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 142 ∧ (k*142+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (hm : 143 % 3 = 2) (hx : ¬ (2*143+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 143 ∧ (k*143+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (hm : 144 % 3 = 2) (hx : ¬ (2*144+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 144 ∧ (k*144+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (hm : 145 % 3 = 2) (hx : ¬ (2*145+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 145 ∧ (k*145+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (hm : 146 % 3 = 2) (hx : ¬ (2*146+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 146 ∧ (k*146+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (hm : 147 % 3 = 2) (hx : ¬ (2*147+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 147 ∧ (k*147+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (hm : 148 % 3 = 2) (hx : ¬ (2*148+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 148 ∧ (k*148+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (hm : 149 % 3 = 2) (hx : ¬ (2*149+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 149 ∧ (k*149+1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (hm : 150 % 3 = 2) (hx : ¬ (2*150+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 150 ∧ (k*150+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (hm : 151 % 3 = 2) (hx : ¬ (2*151+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 151 ∧ (k*151+1).Prime :=
  absurd hm (by decide)
private theorem exists_152 (hp : Nat.Prime 152) (hm : 152 % 3 = 2) (hx : ¬ (2*152+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 152 ∧ (k*152+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (hm : 153 % 3 = 2) (hx : ¬ (2*153+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 153 ∧ (k*153+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (hm : 154 % 3 = 2) (hx : ¬ (2*154+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 154 ∧ (k*154+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_5_24 (q : ℕ) (hlo : 5 ≤ q) (hhi : q ≤ 24) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_5 hp hm hx
  · exact exists_6 hp hm hx
  · exact exists_7 hp hm hx
  · exact exists_8 hp hm hx
  · exact exists_9 hp hm hx
  · exact exists_10 hp hm hx
  · exact exists_11 hp hm hx
  · exact exists_12 hp hm hx
  · exact exists_13 hp hm hx
  · exact exists_14 hp hm hx
  · exact exists_15 hp hm hx
  · exact exists_16 hp hm hx
  · exact exists_17 hp hm hx
  · exact exists_18 hp hm hx
  · exact exists_19 hp hm hx
  · exact exists_20 hp hm hx
  · exact exists_21 hp hm hx
  · exact exists_22 hp hm hx
  · exact exists_23 hp hm hx
  · exact exists_24 hp hm hx
private theorem exists_block_25_44 (q : ℕ) (hlo : 25 ≤ q) (hhi : q ≤ 44) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_25 hp hm hx
  · exact exists_26 hp hm hx
  · exact exists_27 hp hm hx
  · exact exists_28 hp hm hx
  · exact exists_29 hp hm hx
  · exact exists_30 hp hm hx
  · exact exists_31 hp hm hx
  · exact exists_32 hp hm hx
  · exact exists_33 hp hm hx
  · exact exists_34 hp hm hx
  · exact exists_35 hp hm hx
  · exact exists_36 hp hm hx
  · exact exists_37 hp hm hx
  · exact exists_38 hp hm hx
  · exact exists_39 hp hm hx
  · exact exists_40 hp hm hx
  · exact exists_41 hp hm hx
  · exact exists_42 hp hm hx
  · exact exists_43 hp hm hx
  · exact exists_44 hp hm hx
private theorem exists_block_45_64 (q : ℕ) (hlo : 45 ≤ q) (hhi : q ≤ 64) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_45 hp hm hx
  · exact exists_46 hp hm hx
  · exact exists_47 hp hm hx
  · exact exists_48 hp hm hx
  · exact exists_49 hp hm hx
  · exact exists_50 hp hm hx
  · exact exists_51 hp hm hx
  · exact exists_52 hp hm hx
  · exact exists_53 hp hm hx
  · exact exists_54 hp hm hx
  · exact exists_55 hp hm hx
  · exact exists_56 hp hm hx
  · exact exists_57 hp hm hx
  · exact exists_58 hp hm hx
  · exact exists_59 hp hm hx
  · exact exists_60 hp hm hx
  · exact exists_61 hp hm hx
  · exact exists_62 hp hm hx
  · exact exists_63 hp hm hx
  · exact exists_64 hp hm hx
private theorem exists_block_65_84 (q : ℕ) (hlo : 65 ≤ q) (hhi : q ≤ 84) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_65 hp hm hx
  · exact exists_66 hp hm hx
  · exact exists_67 hp hm hx
  · exact exists_68 hp hm hx
  · exact exists_69 hp hm hx
  · exact exists_70 hp hm hx
  · exact exists_71 hp hm hx
  · exact exists_72 hp hm hx
  · exact exists_73 hp hm hx
  · exact exists_74 hp hm hx
  · exact exists_75 hp hm hx
  · exact exists_76 hp hm hx
  · exact exists_77 hp hm hx
  · exact exists_78 hp hm hx
  · exact exists_79 hp hm hx
  · exact exists_80 hp hm hx
  · exact exists_81 hp hm hx
  · exact exists_82 hp hm hx
  · exact exists_83 hp hm hx
  · exact exists_84 hp hm hx
private theorem exists_block_85_104 (q : ℕ) (hlo : 85 ≤ q) (hhi : q ≤ 104) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_85 hp hm hx
  · exact exists_86 hp hm hx
  · exact exists_87 hp hm hx
  · exact exists_88 hp hm hx
  · exact exists_89 hp hm hx
  · exact exists_90 hp hm hx
  · exact exists_91 hp hm hx
  · exact exists_92 hp hm hx
  · exact exists_93 hp hm hx
  · exact exists_94 hp hm hx
  · exact exists_95 hp hm hx
  · exact exists_96 hp hm hx
  · exact exists_97 hp hm hx
  · exact exists_98 hp hm hx
  · exact exists_99 hp hm hx
  · exact exists_100 hp hm hx
  · exact exists_101 hp hm hx
  · exact exists_102 hp hm hx
  · exact exists_103 hp hm hx
  · exact exists_104 hp hm hx
private theorem exists_block_105_124 (q : ℕ) (hlo : 105 ≤ q) (hhi : q ≤ 124) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_105 hp hm hx
  · exact exists_106 hp hm hx
  · exact exists_107 hp hm hx
  · exact exists_108 hp hm hx
  · exact exists_109 hp hm hx
  · exact exists_110 hp hm hx
  · exact exists_111 hp hm hx
  · exact exists_112 hp hm hx
  · exact exists_113 hp hm hx
  · exact exists_114 hp hm hx
  · exact exists_115 hp hm hx
  · exact exists_116 hp hm hx
  · exact exists_117 hp hm hx
  · exact exists_118 hp hm hx
  · exact exists_119 hp hm hx
  · exact exists_120 hp hm hx
  · exact exists_121 hp hm hx
  · exact exists_122 hp hm hx
  · exact exists_123 hp hm hx
  · exact exists_124 hp hm hx
private theorem exists_block_125_144 (q : ℕ) (hlo : 125 ≤ q) (hhi : q ≤ 144) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_125 hp hm hx
  · exact exists_126 hp hm hx
  · exact exists_127 hp hm hx
  · exact exists_128 hp hm hx
  · exact exists_129 hp hm hx
  · exact exists_130 hp hm hx
  · exact exists_131 hp hm hx
  · exact exists_132 hp hm hx
  · exact exists_133 hp hm hx
  · exact exists_134 hp hm hx
  · exact exists_135 hp hm hx
  · exact exists_136 hp hm hx
  · exact exists_137 hp hm hx
  · exact exists_138 hp hm hx
  · exact exists_139 hp hm hx
  · exact exists_140 hp hm hx
  · exact exists_141 hp hm hx
  · exact exists_142 hp hm hx
  · exact exists_143 hp hm hx
  · exact exists_144 hp hm hx
private theorem exists_block_145_154 (q : ℕ) (hlo : 145 ≤ q) (hhi : q ≤ 154) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_145 hp hm hx
  · exact exists_146 hp hm hx
  · exact exists_147 hp hm hx
  · exact exists_148 hp hm hx
  · exact exists_149 hp hm hx
  · exact exists_150 hp hm hx
  · exact exists_151 hp hm hx
  · exact exists_152 hp hm hx
  · exact exists_153 hp hm hx
  · exact exists_154 hp hm hx

private theorem exists_of_range (q : ℕ) (hn : 4 < q) (hN : q ≤ 154) (hp : q.Prime) (hm : q % 3 = 2) (hx : ¬ (2*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  rcases Nat.lt_or_ge q 25 with h25 | h25
  · exact exists_block_5_24 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h25) hp hm hx
  rcases Nat.lt_or_ge q 45 with h45 | h45
  · exact exists_block_25_44 q h25 (Nat.lt_succ_iff.mp h45) hp hm hx
  rcases Nat.lt_or_ge q 65 with h65 | h65
  · exact exists_block_45_64 q h45 (Nat.lt_succ_iff.mp h65) hp hm hx
  rcases Nat.lt_or_ge q 85 with h85 | h85
  · exact exists_block_65_84 q h65 (Nat.lt_succ_iff.mp h85) hp hm hx
  rcases Nat.lt_or_ge q 105 with h105 | h105
  · exact exists_block_85_104 q h85 (Nat.lt_succ_iff.mp h105) hp hm hx
  rcases Nat.lt_or_ge q 125 with h125 | h125
  · exact exists_block_105_124 q h105 (Nat.lt_succ_iff.mp h125) hp hm hx
  rcases Nat.lt_or_ge q 145 with h145 | h145
  · exact exists_block_125_144 q h125 (Nat.lt_succ_iff.mp h145) hp hm hx
  exact exists_block_145_154 q h145 hN hp hm hx

def H1 : Prop :=
  ∀ q : ℕ, 5 ≤ q → q ≤ 154 → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

def H2 : Prop :=
  ∀ q : ℕ, 154 < q → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem H1_holds : H1 := by
  intro q hn hN hp hm hx
  exact exists_of_range q hn hN hp hm hx

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1_H2_R1.H2 := by
  intro h1 h2 q hp hl hm hx
  rcases Nat.lt_or_ge 154 q with h | h
  · exact h2 q h hp hm hx
  · exact h1 q hl h hp hm hx

end OMA.R_oeis_a035095_R1_H2_R1_H2_R1
