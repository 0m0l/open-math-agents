import OMAReductions.R_mo_300962_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H1 of mo-300962.R1; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_mo_300962_R1_H1_R1

private theorem exists_0 (hpos : 1 < 0) (hm : (1) % 5 = 1 ∨ (1) % 5 = 4) (hnone : ∀ j x y : ℕ, 1 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*0+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by omega
private theorem exists_1 (hpos : 1 < 1) (hm : (5) % 5 = 1 ∨ (5) % 5 = 4) (hnone : ∀ j x y : ℕ, 5 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*1+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by omega
private theorem exists_2 (hpos : 1 < 2) (hm : (9) % 5 = 1 ∨ (9) % 5 = 4) (hnone : ∀ j x y : ℕ, 9 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*2+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 9 = 4*(1+5^0)+0^2+1^2 by norm_num) (hnone 0 0 1)
private theorem exists_3 (hpos : 1 < 3) (hm : (13) % 5 = 1 ∨ (13) % 5 = 4) (hnone : ∀ j x y : ℕ, 13 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*3+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_4 (hpos : 1 < 4) (hm : (17) % 5 = 1 ∨ (17) % 5 = 4) (hnone : ∀ j x y : ℕ, 17 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*4+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_5 (hpos : 1 < 5) (hm : (21) % 5 = 1 ∨ (21) % 5 = 4) (hnone : ∀ j x y : ℕ, 21 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*5+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 21 = 4*(1+5^0)+2^2+3^2 by norm_num) (hnone 0 2 3)
private theorem exists_6 (hpos : 1 < 6) (hm : (25) % 5 = 1 ∨ (25) % 5 = 4) (hnone : ∀ j x y : ℕ, 25 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*6+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_7 (hpos : 1 < 7) (hm : (29) % 5 = 1 ∨ (29) % 5 = 4) (hnone : ∀ j x y : ℕ, 29 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*7+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 29 = 4*(1+5^1)+1^2+2^2 by norm_num) (hnone 1 1 2)
private theorem exists_8 (hpos : 1 < 8) (hm : (33) % 5 = 1 ∨ (33) % 5 = 4) (hnone : ∀ j x y : ℕ, 33 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*8+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_9 (hpos : 1 < 9) (hm : (37) % 5 = 1 ∨ (37) % 5 = 4) (hnone : ∀ j x y : ℕ, 37 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*9+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_10 (hpos : 1 < 10) (hm : (41) % 5 = 1 ∨ (41) % 5 = 4) (hnone : ∀ j x y : ℕ, 41 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*10+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 41 = 4*(1+5^1)+1^2+4^2 by norm_num) (hnone 1 1 4)
private theorem exists_11 (hpos : 1 < 11) (hm : (45) % 5 = 1 ∨ (45) % 5 = 4) (hnone : ∀ j x y : ℕ, 45 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*11+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_12 (hpos : 1 < 12) (hm : (49) % 5 = 1 ∨ (49) % 5 = 4) (hnone : ∀ j x y : ℕ, 49 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*12+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 49 = 4*(1+5^0)+4^2+5^2 by norm_num) (hnone 0 4 5)
private theorem exists_13 (hpos : 1 < 13) (hm : (53) % 5 = 1 ∨ (53) % 5 = 4) (hnone : ∀ j x y : ℕ, 53 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*13+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_14 (hpos : 1 < 14) (hm : (57) % 5 = 1 ∨ (57) % 5 = 4) (hnone : ∀ j x y : ℕ, 57 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*14+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_15 (hpos : 1 < 15) (hm : (61) % 5 = 1 ∨ (61) % 5 = 4) (hnone : ∀ j x y : ℕ, 61 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*15+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 61 = 4*(1+5^0)+2^2+7^2 by norm_num) (hnone 0 2 7)
private theorem exists_16 (hpos : 1 < 16) (hm : (65) % 5 = 1 ∨ (65) % 5 = 4) (hnone : ∀ j x y : ℕ, 65 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*16+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_17 (hpos : 1 < 17) (hm : (69) % 5 = 1 ∨ (69) % 5 = 4) (hnone : ∀ j x y : ℕ, 69 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*17+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 69 = 4*(1+5^0)+5^2+6^2 by norm_num) (hnone 0 5 6)
private theorem exists_18 (hpos : 1 < 18) (hm : (73) % 5 = 1 ∨ (73) % 5 = 4) (hnone : ∀ j x y : ℕ, 73 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*18+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_19 (hpos : 1 < 19) (hm : (77) % 5 = 1 ∨ (77) % 5 = 4) (hnone : ∀ j x y : ℕ, 77 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*19+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_20 (hpos : 1 < 20) (hm : (81) % 5 = 1 ∨ (81) % 5 = 4) (hnone : ∀ j x y : ℕ, 81 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*20+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 81 = 4*(1+5^0)+3^2+8^2 by norm_num) (hnone 0 3 8)
private theorem exists_21 (hpos : 1 < 21) (hm : (85) % 5 = 1 ∨ (85) % 5 = 4) (hnone : ∀ j x y : ℕ, 85 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*21+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_22 (hpos : 1 < 22) (hm : (89) % 5 = 1 ∨ (89) % 5 = 4) (hnone : ∀ j x y : ℕ, 89 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*22+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 89 = 4*(1+5^0)+0^2+9^2 by norm_num) (hnone 0 0 9)
private theorem exists_23 (hpos : 1 < 23) (hm : (93) % 5 = 1 ∨ (93) % 5 = 4) (hnone : ∀ j x y : ℕ, 93 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*23+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_24 (hpos : 1 < 24) (hm : (97) % 5 = 1 ∨ (97) % 5 = 4) (hnone : ∀ j x y : ℕ, 97 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*24+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_25 (hpos : 1 < 25) (hm : (101) % 5 = 1 ∨ (101) % 5 = 4) (hnone : ∀ j x y : ℕ, 101 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*25+1=20*(5^c+5^d)+x^2+25*y^2 :=
  ⟨0, 0, 6, 1, by norm_num⟩
private theorem exists_26 (hpos : 1 < 26) (hm : (105) % 5 = 1 ∨ (105) % 5 = 4) (hnone : ∀ j x y : ℕ, 105 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*26+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_27 (hpos : 1 < 27) (hm : (109) % 5 = 1 ∨ (109) % 5 = 4) (hnone : ∀ j x y : ℕ, 109 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*27+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 109 = 4*(1+5^0)+1^2+10^2 by norm_num) (hnone 0 1 10)
private theorem exists_28 (hpos : 1 < 28) (hm : (113) % 5 = 1 ∨ (113) % 5 = 4) (hnone : ∀ j x y : ℕ, 113 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*28+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_29 (hpos : 1 < 29) (hm : (117) % 5 = 1 ∨ (117) % 5 = 4) (hnone : ∀ j x y : ℕ, 117 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*29+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_30 (hpos : 1 < 30) (hm : (121) % 5 = 1 ∨ (121) % 5 = 4) (hnone : ∀ j x y : ℕ, 121 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*30+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 121 = 4*(1+5^0)+7^2+8^2 by norm_num) (hnone 0 7 8)
private theorem exists_31 (hpos : 1 < 31) (hm : (125) % 5 = 1 ∨ (125) % 5 = 4) (hnone : ∀ j x y : ℕ, 125 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*31+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_32 (hpos : 1 < 32) (hm : (129) % 5 = 1 ∨ (129) % 5 = 4) (hnone : ∀ j x y : ℕ, 129 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*32+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 129 = 4*(1+5^0)+0^2+11^2 by norm_num) (hnone 0 0 11)
private theorem exists_33 (hpos : 1 < 33) (hm : (133) % 5 = 1 ∨ (133) % 5 = 4) (hnone : ∀ j x y : ℕ, 133 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*33+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_34 (hpos : 1 < 34) (hm : (137) % 5 = 1 ∨ (137) % 5 = 4) (hnone : ∀ j x y : ℕ, 137 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*34+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_35 (hpos : 1 < 35) (hm : (141) % 5 = 1 ∨ (141) % 5 = 4) (hnone : ∀ j x y : ℕ, 141 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*35+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 141 = 4*(1+5^1)+6^2+9^2 by norm_num) (hnone 1 6 9)
private theorem exists_36 (hpos : 1 < 36) (hm : (145) % 5 = 1 ∨ (145) % 5 = 4) (hnone : ∀ j x y : ℕ, 145 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*36+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_37 (hpos : 1 < 37) (hm : (149) % 5 = 1 ∨ (149) % 5 = 4) (hnone : ∀ j x y : ℕ, 149 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*37+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 149 = 4*(1+5^1)+2^2+11^2 by norm_num) (hnone 1 2 11)
private theorem exists_38 (hpos : 1 < 38) (hm : (153) % 5 = 1 ∨ (153) % 5 = 4) (hnone : ∀ j x y : ℕ, 153 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*38+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_39 (hpos : 1 < 39) (hm : (157) % 5 = 1 ∨ (157) % 5 = 4) (hnone : ∀ j x y : ℕ, 157 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*39+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_40 (hpos : 1 < 40) (hm : (161) % 5 = 1 ∨ (161) % 5 = 4) (hnone : ∀ j x y : ℕ, 161 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*40+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 161 = 4*(1+5^0)+3^2+12^2 by norm_num) (hnone 0 3 12)
private theorem exists_41 (hpos : 1 < 41) (hm : (165) % 5 = 1 ∨ (165) % 5 = 4) (hnone : ∀ j x y : ℕ, 165 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*41+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_42 (hpos : 1 < 42) (hm : (169) % 5 = 1 ∨ (169) % 5 = 4) (hnone : ∀ j x y : ℕ, 169 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*42+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 169 = 4*(1+5^1)+1^2+12^2 by norm_num) (hnone 1 1 12)
private theorem exists_43 (hpos : 1 < 43) (hm : (173) % 5 = 1 ∨ (173) % 5 = 4) (hnone : ∀ j x y : ℕ, 173 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*43+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_44 (hpos : 1 < 44) (hm : (177) % 5 = 1 ∨ (177) % 5 = 4) (hnone : ∀ j x y : ℕ, 177 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*44+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_45 (hpos : 1 < 45) (hm : (181) % 5 = 1 ∨ (181) % 5 = 4) (hnone : ∀ j x y : ℕ, 181 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*45+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 181 = 4*(1+5^0)+2^2+13^2 by norm_num) (hnone 0 2 13)
private theorem exists_46 (hpos : 1 < 46) (hm : (185) % 5 = 1 ∨ (185) % 5 = 4) (hnone : ∀ j x y : ℕ, 185 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*46+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_47 (hpos : 1 < 47) (hm : (189) % 5 = 1 ∨ (189) % 5 = 4) (hnone : ∀ j x y : ℕ, 189 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*47+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 189 = 4*(1+5^0)+9^2+10^2 by norm_num) (hnone 0 9 10)
private theorem exists_48 (hpos : 1 < 48) (hm : (193) % 5 = 1 ∨ (193) % 5 = 4) (hnone : ∀ j x y : ℕ, 193 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*48+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_49 (hpos : 1 < 49) (hm : (197) % 5 = 1 ∨ (197) % 5 = 4) (hnone : ∀ j x y : ℕ, 197 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*49+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_50 (hpos : 1 < 50) (hm : (201) % 5 = 1 ∨ (201) % 5 = 4) (hnone : ∀ j x y : ℕ, 201 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*50+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 201 = 4*(1+5^0)+7^2+12^2 by norm_num) (hnone 0 7 12)
private theorem exists_51 (hpos : 1 < 51) (hm : (205) % 5 = 1 ∨ (205) % 5 = 4) (hnone : ∀ j x y : ℕ, 205 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*51+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_52 (hpos : 1 < 52) (hm : (209) % 5 = 1 ∨ (209) % 5 = 4) (hnone : ∀ j x y : ℕ, 209 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*52+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 209 = 4*(1+5^1)+4^2+13^2 by norm_num) (hnone 1 4 13)
private theorem exists_53 (hpos : 1 < 53) (hm : (213) % 5 = 1 ∨ (213) % 5 = 4) (hnone : ∀ j x y : ℕ, 213 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*53+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_54 (hpos : 1 < 54) (hm : (217) % 5 = 1 ∨ (217) % 5 = 4) (hnone : ∀ j x y : ℕ, 217 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*54+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_55 (hpos : 1 < 55) (hm : (221) % 5 = 1 ∨ (221) % 5 = 4) (hnone : ∀ j x y : ℕ, 221 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*55+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 221 = 4*(1+5^1)+1^2+14^2 by norm_num) (hnone 1 1 14)
private theorem exists_56 (hpos : 1 < 56) (hm : (225) % 5 = 1 ∨ (225) % 5 = 4) (hnone : ∀ j x y : ℕ, 225 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*56+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_57 (hpos : 1 < 57) (hm : (229) % 5 = 1 ∨ (229) % 5 = 4) (hnone : ∀ j x y : ℕ, 229 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*57+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 229 = 4*(1+5^0)+5^2+14^2 by norm_num) (hnone 0 5 14)
private theorem exists_58 (hpos : 1 < 58) (hm : (233) % 5 = 1 ∨ (233) % 5 = 4) (hnone : ∀ j x y : ℕ, 233 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*58+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_59 (hpos : 1 < 59) (hm : (237) % 5 = 1 ∨ (237) % 5 = 4) (hnone : ∀ j x y : ℕ, 237 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*59+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_60 (hpos : 1 < 60) (hm : (241) % 5 = 1 ∨ (241) % 5 = 4) (hnone : ∀ j x y : ℕ, 241 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*60+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 241 = 4*(1+5^0)+8^2+13^2 by norm_num) (hnone 0 8 13)
private theorem exists_61 (hpos : 1 < 61) (hm : (245) % 5 = 1 ∨ (245) % 5 = 4) (hnone : ∀ j x y : ℕ, 245 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*61+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_62 (hpos : 1 < 62) (hm : (249) % 5 = 1 ∨ (249) % 5 = 4) (hnone : ∀ j x y : ℕ, 249 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*62+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 249 = 4*(1+5^0)+4^2+15^2 by norm_num) (hnone 0 4 15)
private theorem exists_63 (hpos : 1 < 63) (hm : (253) % 5 = 1 ∨ (253) % 5 = 4) (hnone : ∀ j x y : ℕ, 253 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*63+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_64 (hpos : 1 < 64) (hm : (257) % 5 = 1 ∨ (257) % 5 = 4) (hnone : ∀ j x y : ℕ, 257 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*64+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_65 (hpos : 1 < 65) (hm : (261) % 5 = 1 ∨ (261) % 5 = 4) (hnone : ∀ j x y : ℕ, 261 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*65+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 261 = 4*(1+5^2)+6^2+11^2 by norm_num) (hnone 2 6 11)
private theorem exists_66 (hpos : 1 < 66) (hm : (265) % 5 = 1 ∨ (265) % 5 = 4) (hnone : ∀ j x y : ℕ, 265 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*66+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_67 (hpos : 1 < 67) (hm : (269) % 5 = 1 ∨ (269) % 5 = 4) (hnone : ∀ j x y : ℕ, 269 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*67+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 269 = 4*(1+5^0)+6^2+15^2 by norm_num) (hnone 0 6 15)
private theorem exists_68 (hpos : 1 < 68) (hm : (273) % 5 = 1 ∨ (273) % 5 = 4) (hnone : ∀ j x y : ℕ, 273 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*68+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_69 (hpos : 1 < 69) (hm : (277) % 5 = 1 ∨ (277) % 5 = 4) (hnone : ∀ j x y : ℕ, 277 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*69+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_70 (hpos : 1 < 70) (hm : (281) % 5 = 1 ∨ (281) % 5 = 4) (hnone : ∀ j x y : ℕ, 281 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*70+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 281 = 4*(1+5^1)+1^2+16^2 by norm_num) (hnone 1 1 16)
private theorem exists_71 (hpos : 1 < 71) (hm : (285) % 5 = 1 ∨ (285) % 5 = 4) (hnone : ∀ j x y : ℕ, 285 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*71+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_72 (hpos : 1 < 72) (hm : (289) % 5 = 1 ∨ (289) % 5 = 4) (hnone : ∀ j x y : ℕ, 289 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*72+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 289 = 4*(1+5^0)+5^2+16^2 by norm_num) (hnone 0 5 16)
private theorem exists_73 (hpos : 1 < 73) (hm : (293) % 5 = 1 ∨ (293) % 5 = 4) (hnone : ∀ j x y : ℕ, 293 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*73+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_74 (hpos : 1 < 74) (hm : (297) % 5 = 1 ∨ (297) % 5 = 4) (hnone : ∀ j x y : ℕ, 297 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*74+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_75 (hpos : 1 < 75) (hm : (301) % 5 = 1 ∨ (301) % 5 = 4) (hnone : ∀ j x y : ℕ, 301 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*75+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 301 = 4*(1+5^0)+2^2+17^2 by norm_num) (hnone 0 2 17)
private theorem exists_76 (hpos : 1 < 76) (hm : (305) % 5 = 1 ∨ (305) % 5 = 4) (hnone : ∀ j x y : ℕ, 305 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*76+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_77 (hpos : 1 < 77) (hm : (309) % 5 = 1 ∨ (309) % 5 = 4) (hnone : ∀ j x y : ℕ, 309 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*77+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 309 = 4*(1+5^2)+3^2+14^2 by norm_num) (hnone 2 3 14)
private theorem exists_78 (hpos : 1 < 78) (hm : (313) % 5 = 1 ∨ (313) % 5 = 4) (hnone : ∀ j x y : ℕ, 313 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*78+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_79 (hpos : 1 < 79) (hm : (317) % 5 = 1 ∨ (317) % 5 = 4) (hnone : ∀ j x y : ℕ, 317 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*79+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_80 (hpos : 1 < 80) (hm : (321) % 5 = 1 ∨ (321) % 5 = 4) (hnone : ∀ j x y : ℕ, 321 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*80+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 321 = 4*(1+5^0)+12^2+13^2 by norm_num) (hnone 0 12 13)
private theorem exists_81 (hpos : 1 < 81) (hm : (325) % 5 = 1 ∨ (325) % 5 = 4) (hnone : ∀ j x y : ℕ, 325 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*81+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_82 (hpos : 1 < 82) (hm : (329) % 5 = 1 ∨ (329) % 5 = 4) (hnone : ∀ j x y : ℕ, 329 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*82+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 329 = 4*(1+5^1)+4^2+17^2 by norm_num) (hnone 1 4 17)
private theorem exists_83 (hpos : 1 < 83) (hm : (333) % 5 = 1 ∨ (333) % 5 = 4) (hnone : ∀ j x y : ℕ, 333 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*83+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_84 (hpos : 1 < 84) (hm : (337) % 5 = 1 ∨ (337) % 5 = 4) (hnone : ∀ j x y : ℕ, 337 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*84+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_85 (hpos : 1 < 85) (hm : (341) % 5 = 1 ∨ (341) % 5 = 4) (hnone : ∀ j x y : ℕ, 341 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*85+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 341 = 4*(1+5^0)+3^2+18^2 by norm_num) (hnone 0 3 18)
private theorem exists_86 (hpos : 1 < 86) (hm : (345) % 5 = 1 ∨ (345) % 5 = 4) (hnone : ∀ j x y : ℕ, 345 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*86+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_87 (hpos : 1 < 87) (hm : (349) % 5 = 1 ∨ (349) % 5 = 4) (hnone : ∀ j x y : ℕ, 349 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*87+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 349 = 4*(1+5^1)+1^2+18^2 by norm_num) (hnone 1 1 18)
private theorem exists_88 (hpos : 1 < 88) (hm : (353) % 5 = 1 ∨ (353) % 5 = 4) (hnone : ∀ j x y : ℕ, 353 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*88+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_89 (hpos : 1 < 89) (hm : (357) % 5 = 1 ∨ (357) % 5 = 4) (hnone : ∀ j x y : ℕ, 357 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*89+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_90 (hpos : 1 < 90) (hm : (361) % 5 = 1 ∨ (361) % 5 = 4) (hnone : ∀ j x y : ℕ, 361 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*90+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 361 = 4*(1+5^0)+8^2+17^2 by norm_num) (hnone 0 8 17)
private theorem exists_91 (hpos : 1 < 91) (hm : (365) % 5 = 1 ∨ (365) % 5 = 4) (hnone : ∀ j x y : ℕ, 365 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*91+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_92 (hpos : 1 < 92) (hm : (369) % 5 = 1 ∨ (369) % 5 = 4) (hnone : ∀ j x y : ℕ, 369 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*92+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 369 = 4*(1+5^0)+0^2+19^2 by norm_num) (hnone 0 0 19)
private theorem exists_93 (hpos : 1 < 93) (hm : (373) % 5 = 1 ∨ (373) % 5 = 4) (hnone : ∀ j x y : ℕ, 373 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*93+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_94 (hpos : 1 < 94) (hm : (377) % 5 = 1 ∨ (377) % 5 = 4) (hnone : ∀ j x y : ℕ, 377 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*94+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_95 (hpos : 1 < 95) (hm : (381) % 5 = 1 ∨ (381) % 5 = 4) (hnone : ∀ j x y : ℕ, 381 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*95+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 381 = 4*(1+5^0)+7^2+18^2 by norm_num) (hnone 0 7 18)
private theorem exists_96 (hpos : 1 < 96) (hm : (385) % 5 = 1 ∨ (385) % 5 = 4) (hnone : ∀ j x y : ℕ, 385 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*96+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_97 (hpos : 1 < 97) (hm : (389) % 5 = 1 ∨ (389) % 5 = 4) (hnone : ∀ j x y : ℕ, 389 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*97+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 389 = 4*(1+5^1)+2^2+19^2 by norm_num) (hnone 1 2 19)
private theorem exists_98 (hpos : 1 < 98) (hm : (393) % 5 = 1 ∨ (393) % 5 = 4) (hnone : ∀ j x y : ℕ, 393 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*98+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_99 (hpos : 1 < 99) (hm : (397) % 5 = 1 ∨ (397) % 5 = 4) (hnone : ∀ j x y : ℕ, 397 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*99+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_100 (hpos : 1 < 100) (hm : (401) % 5 = 1 ∨ (401) % 5 = 4) (hnone : ∀ j x y : ℕ, 401 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*100+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 401 = 4*(1+5^1)+4^2+19^2 by norm_num) (hnone 1 4 19)
private theorem exists_101 (hpos : 1 < 101) (hm : (405) % 5 = 1 ∨ (405) % 5 = 4) (hnone : ∀ j x y : ℕ, 405 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*101+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_102 (hpos : 1 < 102) (hm : (409) % 5 = 1 ∨ (409) % 5 = 4) (hnone : ∀ j x y : ℕ, 409 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*102+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 409 = 4*(1+5^0)+1^2+20^2 by norm_num) (hnone 0 1 20)
private theorem exists_103 (hpos : 1 < 103) (hm : (413) % 5 = 1 ∨ (413) % 5 = 4) (hnone : ∀ j x y : ℕ, 413 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*103+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_104 (hpos : 1 < 104) (hm : (417) % 5 = 1 ∨ (417) % 5 = 4) (hnone : ∀ j x y : ℕ, 417 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*104+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_105 (hpos : 1 < 105) (hm : (421) % 5 = 1 ∨ (421) % 5 = 4) (hnone : ∀ j x y : ℕ, 421 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*105+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 421 = 4*(1+5^1)+6^2+19^2 by norm_num) (hnone 1 6 19)
private theorem exists_106 (hpos : 1 < 106) (hm : (425) % 5 = 1 ∨ (425) % 5 = 4) (hnone : ∀ j x y : ℕ, 425 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*106+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_107 (hpos : 1 < 107) (hm : (429) % 5 = 1 ∨ (429) % 5 = 4) (hnone : ∀ j x y : ℕ, 429 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*107+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 429 = 4*(1+5^0)+14^2+15^2 by norm_num) (hnone 0 14 15)
private theorem exists_108 (hpos : 1 < 108) (hm : (433) % 5 = 1 ∨ (433) % 5 = 4) (hnone : ∀ j x y : ℕ, 433 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*108+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_109 (hpos : 1 < 109) (hm : (437) % 5 = 1 ∨ (437) % 5 = 4) (hnone : ∀ j x y : ℕ, 437 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*109+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_110 (hpos : 1 < 110) (hm : (441) % 5 = 1 ∨ (441) % 5 = 4) (hnone : ∀ j x y : ℕ, 441 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*110+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 441 = 4*(1+5^0)+12^2+17^2 by norm_num) (hnone 0 12 17)
private theorem exists_111 (hpos : 1 < 111) (hm : (445) % 5 = 1 ∨ (445) % 5 = 4) (hnone : ∀ j x y : ℕ, 445 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*111+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_112 (hpos : 1 < 112) (hm : (449) % 5 = 1 ∨ (449) % 5 = 4) (hnone : ∀ j x y : ℕ, 449 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*112+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 449 = 4*(1+5^0)+0^2+21^2 by norm_num) (hnone 0 0 21)
private theorem exists_113 (hpos : 1 < 113) (hm : (453) % 5 = 1 ∨ (453) % 5 = 4) (hnone : ∀ j x y : ℕ, 453 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*113+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_114 (hpos : 1 < 114) (hm : (457) % 5 = 1 ∨ (457) % 5 = 4) (hnone : ∀ j x y : ℕ, 457 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*114+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_115 (hpos : 1 < 115) (hm : (461) % 5 = 1 ∨ (461) % 5 = 4) (hnone : ∀ j x y : ℕ, 461 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*115+1=20*(5^c+5^d)+x^2+25*y^2 :=
  ⟨0, 0, 14, 3, by norm_num⟩
private theorem exists_116 (hpos : 1 < 116) (hm : (465) % 5 = 1 ∨ (465) % 5 = 4) (hnone : ∀ j x y : ℕ, 465 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*116+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_117 (hpos : 1 < 117) (hm : (469) % 5 = 1 ∨ (469) % 5 = 4) (hnone : ∀ j x y : ℕ, 469 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*117+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 469 = 4*(1+5^0)+10^2+19^2 by norm_num) (hnone 0 10 19)
private theorem exists_118 (hpos : 1 < 118) (hm : (473) % 5 = 1 ∨ (473) % 5 = 4) (hnone : ∀ j x y : ℕ, 473 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*118+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_119 (hpos : 1 < 119) (hm : (477) % 5 = 1 ∨ (477) % 5 = 4) (hnone : ∀ j x y : ℕ, 477 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*119+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_120 (hpos : 1 < 120) (hm : (481) % 5 = 1 ∨ (481) % 5 = 4) (hnone : ∀ j x y : ℕ, 481 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*120+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 481 = 4*(1+5^1)+4^2+21^2 by norm_num) (hnone 1 4 21)
private theorem exists_121 (hpos : 1 < 121) (hm : (485) % 5 = 1 ∨ (485) % 5 = 4) (hnone : ∀ j x y : ℕ, 485 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*121+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_122 (hpos : 1 < 122) (hm : (489) % 5 = 1 ∨ (489) % 5 = 4) (hnone : ∀ j x y : ℕ, 489 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*122+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 489 = 4*(1+5^0)+9^2+20^2 by norm_num) (hnone 0 9 20)
private theorem exists_123 (hpos : 1 < 123) (hm : (493) % 5 = 1 ∨ (493) % 5 = 4) (hnone : ∀ j x y : ℕ, 493 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*123+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_124 (hpos : 1 < 124) (hm : (497) % 5 = 1 ∨ (497) % 5 = 4) (hnone : ∀ j x y : ℕ, 497 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*124+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_125 (hpos : 1 < 125) (hm : (501) % 5 = 1 ∨ (501) % 5 = 4) (hnone : ∀ j x y : ℕ, 501 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*125+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 501 = 4*(1+5^0)+3^2+22^2 by norm_num) (hnone 0 3 22)
private theorem exists_126 (hpos : 1 < 126) (hm : (505) % 5 = 1 ∨ (505) % 5 = 4) (hnone : ∀ j x y : ℕ, 505 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*126+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_127 (hpos : 1 < 127) (hm : (509) % 5 = 1 ∨ (509) % 5 = 4) (hnone : ∀ j x y : ℕ, 509 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*127+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 509 = 4*(1+5^1)+1^2+22^2 by norm_num) (hnone 1 1 22)
private theorem exists_128 (hpos : 1 < 128) (hm : (513) % 5 = 1 ∨ (513) % 5 = 4) (hnone : ∀ j x y : ℕ, 513 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*128+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_129 (hpos : 1 < 129) (hm : (517) % 5 = 1 ∨ (517) % 5 = 4) (hnone : ∀ j x y : ℕ, 517 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*129+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_130 (hpos : 1 < 130) (hm : (521) % 5 = 1 ∨ (521) % 5 = 4) (hnone : ∀ j x y : ℕ, 521 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*130+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 521 = 4*(1+5^3)+1^2+4^2 by norm_num) (hnone 3 1 4)
private theorem exists_131 (hpos : 1 < 131) (hm : (525) % 5 = 1 ∨ (525) % 5 = 4) (hnone : ∀ j x y : ℕ, 525 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*131+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_132 (hpos : 1 < 132) (hm : (529) % 5 = 1 ∨ (529) % 5 = 4) (hnone : ∀ j x y : ℕ, 529 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*132+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 529 = 4*(1+5^0)+11^2+20^2 by norm_num) (hnone 0 11 20)
private theorem exists_133 (hpos : 1 < 133) (hm : (533) % 5 = 1 ∨ (533) % 5 = 4) (hnone : ∀ j x y : ℕ, 533 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*133+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_134 (hpos : 1 < 134) (hm : (537) % 5 = 1 ∨ (537) % 5 = 4) (hnone : ∀ j x y : ℕ, 537 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*134+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_135 (hpos : 1 < 135) (hm : (541) % 5 = 1 ∨ (541) % 5 = 4) (hnone : ∀ j x y : ℕ, 541 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*135+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 541 = 4*(1+5^0)+2^2+23^2 by norm_num) (hnone 0 2 23)
private theorem exists_136 (hpos : 1 < 136) (hm : (545) % 5 = 1 ∨ (545) % 5 = 4) (hnone : ∀ j x y : ℕ, 545 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*136+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_137 (hpos : 1 < 137) (hm : (549) % 5 = 1 ∨ (549) % 5 = 4) (hnone : ∀ j x y : ℕ, 549 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*137+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 549 = 4*(1+5^0)+10^2+21^2 by norm_num) (hnone 0 10 21)
private theorem exists_138 (hpos : 1 < 138) (hm : (553) % 5 = 1 ∨ (553) % 5 = 4) (hnone : ∀ j x y : ℕ, 553 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*138+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_139 (hpos : 1 < 139) (hm : (557) % 5 = 1 ∨ (557) % 5 = 4) (hnone : ∀ j x y : ℕ, 557 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*139+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_140 (hpos : 1 < 140) (hm : (561) % 5 = 1 ∨ (561) % 5 = 4) (hnone : ∀ j x y : ℕ, 561 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*140+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 561 = 4*(1+5^2)+4^2+21^2 by norm_num) (hnone 2 4 21)
private theorem exists_141 (hpos : 1 < 141) (hm : (565) % 5 = 1 ∨ (565) % 5 = 4) (hnone : ∀ j x y : ℕ, 565 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*141+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_142 (hpos : 1 < 142) (hm : (569) % 5 = 1 ∨ (569) % 5 = 4) (hnone : ∀ j x y : ℕ, 569 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*142+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 569 = 4*(1+5^1)+4^2+23^2 by norm_num) (hnone 1 4 23)
private theorem exists_143 (hpos : 1 < 143) (hm : (573) % 5 = 1 ∨ (573) % 5 = 4) (hnone : ∀ j x y : ℕ, 573 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*143+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_144 (hpos : 1 < 144) (hm : (577) % 5 = 1 ∨ (577) % 5 = 4) (hnone : ∀ j x y : ℕ, 577 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*144+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_145 (hpos : 1 < 145) (hm : (581) % 5 = 1 ∨ (581) % 5 = 4) (hnone : ∀ j x y : ℕ, 581 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*145+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 581 = 4*(1+5^1)+14^2+19^2 by norm_num) (hnone 1 14 19)
private theorem exists_146 (hpos : 1 < 146) (hm : (585) % 5 = 1 ∨ (585) % 5 = 4) (hnone : ∀ j x y : ℕ, 585 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*146+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_147 (hpos : 1 < 147) (hm : (589) % 5 = 1 ∨ (589) % 5 = 4) (hnone : ∀ j x y : ℕ, 589 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*147+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 589 = 4*(1+5^1)+6^2+23^2 by norm_num) (hnone 1 6 23)
private theorem exists_148 (hpos : 1 < 148) (hm : (593) % 5 = 1 ∨ (593) % 5 = 4) (hnone : ∀ j x y : ℕ, 593 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*148+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_149 (hpos : 1 < 149) (hm : (597) % 5 = 1 ∨ (597) % 5 = 4) (hnone : ∀ j x y : ℕ, 597 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*149+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by rcases hm with h | h <;> omega
private theorem exists_150 (hpos : 1 < 150) (hm : (601) % 5 = 1 ∨ (601) % 5 = 4) (hnone : ∀ j x y : ℕ, 601 ≠ 4*(1+5^j)+x^2+y^2) : ∃ c d x y : ℕ, 4*150+1=20*(5^c+5^d)+x^2+25*y^2 :=
  by exact absurd (show 601 = 4*(1+5^0)+8^2+23^2 by norm_num) (hnone 0 8 23)
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_2 hpos hm hnone
  · exact exists_3 hpos hm hnone
  · exact exists_4 hpos hm hnone
  · exact exists_5 hpos hm hnone
  · exact exists_6 hpos hm hnone
  · exact exists_7 hpos hm hnone
  · exact exists_8 hpos hm hnone
  · exact exists_9 hpos hm hnone
  · exact exists_10 hpos hm hnone
  · exact exists_11 hpos hm hnone
  · exact exists_12 hpos hm hnone
  · exact exists_13 hpos hm hnone
  · exact exists_14 hpos hm hnone
  · exact exists_15 hpos hm hnone
  · exact exists_16 hpos hm hnone
  · exact exists_17 hpos hm hnone
  · exact exists_18 hpos hm hnone
  · exact exists_19 hpos hm hnone
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_20 hpos hm hnone
  · exact exists_21 hpos hm hnone
  · exact exists_22 hpos hm hnone
  · exact exists_23 hpos hm hnone
  · exact exists_24 hpos hm hnone
  · exact exists_25 hpos hm hnone
  · exact exists_26 hpos hm hnone
  · exact exists_27 hpos hm hnone
  · exact exists_28 hpos hm hnone
  · exact exists_29 hpos hm hnone
  · exact exists_30 hpos hm hnone
  · exact exists_31 hpos hm hnone
  · exact exists_32 hpos hm hnone
  · exact exists_33 hpos hm hnone
  · exact exists_34 hpos hm hnone
  · exact exists_35 hpos hm hnone
  · exact exists_36 hpos hm hnone
  · exact exists_37 hpos hm hnone
  · exact exists_38 hpos hm hnone
  · exact exists_39 hpos hm hnone
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_40 hpos hm hnone
  · exact exists_41 hpos hm hnone
  · exact exists_42 hpos hm hnone
  · exact exists_43 hpos hm hnone
  · exact exists_44 hpos hm hnone
  · exact exists_45 hpos hm hnone
  · exact exists_46 hpos hm hnone
  · exact exists_47 hpos hm hnone
  · exact exists_48 hpos hm hnone
  · exact exists_49 hpos hm hnone
  · exact exists_50 hpos hm hnone
  · exact exists_51 hpos hm hnone
  · exact exists_52 hpos hm hnone
  · exact exists_53 hpos hm hnone
  · exact exists_54 hpos hm hnone
  · exact exists_55 hpos hm hnone
  · exact exists_56 hpos hm hnone
  · exact exists_57 hpos hm hnone
  · exact exists_58 hpos hm hnone
  · exact exists_59 hpos hm hnone
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_60 hpos hm hnone
  · exact exists_61 hpos hm hnone
  · exact exists_62 hpos hm hnone
  · exact exists_63 hpos hm hnone
  · exact exists_64 hpos hm hnone
  · exact exists_65 hpos hm hnone
  · exact exists_66 hpos hm hnone
  · exact exists_67 hpos hm hnone
  · exact exists_68 hpos hm hnone
  · exact exists_69 hpos hm hnone
  · exact exists_70 hpos hm hnone
  · exact exists_71 hpos hm hnone
  · exact exists_72 hpos hm hnone
  · exact exists_73 hpos hm hnone
  · exact exists_74 hpos hm hnone
  · exact exists_75 hpos hm hnone
  · exact exists_76 hpos hm hnone
  · exact exists_77 hpos hm hnone
  · exact exists_78 hpos hm hnone
  · exact exists_79 hpos hm hnone
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_80 hpos hm hnone
  · exact exists_81 hpos hm hnone
  · exact exists_82 hpos hm hnone
  · exact exists_83 hpos hm hnone
  · exact exists_84 hpos hm hnone
  · exact exists_85 hpos hm hnone
  · exact exists_86 hpos hm hnone
  · exact exists_87 hpos hm hnone
  · exact exists_88 hpos hm hnone
  · exact exists_89 hpos hm hnone
  · exact exists_90 hpos hm hnone
  · exact exists_91 hpos hm hnone
  · exact exists_92 hpos hm hnone
  · exact exists_93 hpos hm hnone
  · exact exists_94 hpos hm hnone
  · exact exists_95 hpos hm hnone
  · exact exists_96 hpos hm hnone
  · exact exists_97 hpos hm hnone
  · exact exists_98 hpos hm hnone
  · exact exists_99 hpos hm hnone
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_100 hpos hm hnone
  · exact exists_101 hpos hm hnone
  · exact exists_102 hpos hm hnone
  · exact exists_103 hpos hm hnone
  · exact exists_104 hpos hm hnone
  · exact exists_105 hpos hm hnone
  · exact exists_106 hpos hm hnone
  · exact exists_107 hpos hm hnone
  · exact exists_108 hpos hm hnone
  · exact exists_109 hpos hm hnone
  · exact exists_110 hpos hm hnone
  · exact exists_111 hpos hm hnone
  · exact exists_112 hpos hm hnone
  · exact exists_113 hpos hm hnone
  · exact exists_114 hpos hm hnone
  · exact exists_115 hpos hm hnone
  · exact exists_116 hpos hm hnone
  · exact exists_117 hpos hm hnone
  · exact exists_118 hpos hm hnone
  · exact exists_119 hpos hm hnone
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_120 hpos hm hnone
  · exact exists_121 hpos hm hnone
  · exact exists_122 hpos hm hnone
  · exact exists_123 hpos hm hnone
  · exact exists_124 hpos hm hnone
  · exact exists_125 hpos hm hnone
  · exact exists_126 hpos hm hnone
  · exact exists_127 hpos hm hnone
  · exact exists_128 hpos hm hnone
  · exact exists_129 hpos hm hnone
  · exact exists_130 hpos hm hnone
  · exact exists_131 hpos hm hnone
  · exact exists_132 hpos hm hnone
  · exact exists_133 hpos hm hnone
  · exact exists_134 hpos hm hnone
  · exact exists_135 hpos hm hnone
  · exact exists_136 hpos hm hnone
  · exact exists_137 hpos hm hnone
  · exact exists_138 hpos hm hnone
  · exact exists_139 hpos hm hnone
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  interval_cases n
  · exact exists_140 hpos hm hnone
  · exact exists_141 hpos hm hnone
  · exact exists_142 hpos hm hnone
  · exact exists_143 hpos hm hnone
  · exact exists_144 hpos hm hnone
  · exact exists_145 hpos hm hnone
  · exact exists_146 hpos hm hnone
  · exact exists_147 hpos hm hnone
  · exact exists_148 hpos hm hnone
  · exact exists_149 hpos hm hnone
  · exact exists_150 hpos hm hnone

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hpos : 1 < n) (hm : (4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) (hnone : ∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) :
    ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hpos hm hnone
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hpos hm hnone
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hpos hm hnone
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hpos hm hnone
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hpos hm hnone
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hpos hm hnone
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hpos hm hnone
  exact exists_block_140_150 n h140 hN hpos hm hnone

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 1 < n → ((4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) → (∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) → ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 1 < n → ((4*n+1) % 5 = 1 ∨ (4*n+1) % 5 = 4) → (∀ j x y : ℕ, 4*n+1 ≠ 4*(1+5^j)+x^2+y^2) → ∃ c d x y : ℕ, 4*n+1=20*(5^c+5^d)+x^2+25*y^2

theorem H1_holds : H1 := by
  intro n hN hpos hm hnone
  exact exists_of_range n (Nat.zero_le n) hN hpos hm hnone

theorem main : H1 → H2 → OMA.R_mo_300962_R1.H1 := by
  intro h1 h2 n hpos hm hnone
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hpos hm hnone
  · exact h1 n h hpos hm hnone

end OMA.R_mo_300962_R1_H1_R1
