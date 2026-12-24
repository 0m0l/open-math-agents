import OMAReductions.R_oeis_a266985_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of oeis-a266985.R1; n = 0 is contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a266985_R1_H2_R1

private theorem exists_0 (hpos : 0<0) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 0) (h29 : ¬29*58^25 ∣ 0) (ha : ¬∃ a : ℕ, 0=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (0:ℤ)+x^3=y^2+z^5 :=
  absurd hpos (by decide)
private theorem exists_1 (hpos : 0<1) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 1) (h29 : ¬29*58^25 ∣ 1) (ha : ¬∃ a : ℕ, 1=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (1:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (hpos : 0<2) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 2) (h29 : ¬29*58^25 ∣ 2) (ha : ¬∃ a : ℕ, 2=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (2:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hpos : 0<3) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 3) (h29 : ¬29*58^25 ∣ 3) (ha : ¬∃ a : ℕ, 3=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (3:ℤ)+x^3=y^2+z^5 :=
  ⟨34, 150, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hpos : 0<4) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 4) (h29 : ¬29*58^25 ∣ 4) (ha : ¬∃ a : ℕ, 4=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (4:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hpos : 0<5) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 5) (h29 : ¬29*58^25 ∣ 5) (ha : ¬∃ a : ℕ, 5=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (5:ℤ)+x^3=y^2+z^5 :=
  ⟨55, 73, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hpos : 0<6) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 6) (h29 : ¬29*58^25 ∣ 6) (ha : ¬∃ a : ℕ, 6=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (6:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hpos : 0<7) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 7) (h29 : ¬29*58^25 ∣ 7) (ha : ¬∃ a : ℕ, 7=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (7:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hpos : 0<8) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 8) (h29 : ¬29*58^25 ∣ 8) (ha : ¬∃ a : ℕ, 8=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (8:ℤ)+x^3=y^2+z^5 :=
  ⟨30, 101, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hpos : 0<9) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 9) (h29 : ¬29*58^25 ∣ 9) (ha : ¬∃ a : ℕ, 9=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (9:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hpos : 0<10) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 10) (h29 : ¬29*58^25 ∣ 10) (ha : ¬∃ a : ℕ, 10=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (10:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hpos : 0<11) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 11) (h29 : ¬29*58^25 ∣ 11) (ha : ¬∃ a : ℕ, 11=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (11:ℤ)+x^3=y^2+z^5 :=
  ⟨242, 3420, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hpos : 0<12) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 12) (h29 : ¬29*58^25 ∣ 12) (ha : ¬∃ a : ℕ, 12=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (12:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 14, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hpos : 0<13) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 13) (h29 : ¬29*58^25 ∣ 13) (ha : ¬∃ a : ℕ, 13=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (13:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 18, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hpos : 0<14) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 14) (h29 : ¬29*58^25 ∣ 14) (ha : ¬∃ a : ℕ, 14=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (14:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hpos : 0<15) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 15) (h29 : ¬29*58^25 ∣ 15) (ha : ¬∃ a : ℕ, 15=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (15:ℤ)+x^3=y^2+z^5 :=
  ⟨26, 28, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hpos : 0<16) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 16) (h29 : ¬29*58^25 ∣ 16) (ha : ¬∃ a : ℕ, 16=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (16:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hpos : 0<17) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 17) (h29 : ¬29*58^25 ∣ 17) (ha : ¬∃ a : ℕ, 17=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (17:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hpos : 0<18) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 18) (h29 : ¬29*58^25 ∣ 18) (ha : ¬∃ a : ℕ, 18=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (18:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hpos : 0<19) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 19) (h29 : ¬29*58^25 ∣ 19) (ha : ¬∃ a : ℕ, 19=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (19:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hpos : 0<20) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 20) (h29 : ¬29*58^25 ∣ 20) (ha : ¬∃ a : ℕ, 20=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (20:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hpos : 0<21) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 21) (h29 : ¬29*58^25 ∣ 21) (ha : ¬∃ a : ℕ, 21=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (21:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hpos : 0<22) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 22) (h29 : ¬29*58^25 ∣ 22) (ha : ¬∃ a : ℕ, 22=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (22:ℤ)+x^3=y^2+z^5 :=
  ⟨62, 485, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hpos : 0<23) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 23) (h29 : ¬29*58^25 ∣ 23) (ha : ¬∃ a : ℕ, 23=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (23:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hpos : 0<24) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 24) (h29 : ¬29*58^25 ∣ 24) (ha : ¬∃ a : ℕ, 24=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (24:ℤ)+x^3=y^2+z^5 :=
  ⟨77, 292, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hpos : 0<25) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 25) (h29 : ¬29*58^25 ∣ 25) (ha : ¬∃ a : ℕ, 25=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (25:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hpos : 0<26) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 26) (h29 : ¬29*58^25 ∣ 26) (ha : ¬∃ a : ℕ, 26=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (26:ℤ)+x^3=y^2+z^5 :=
  ⟨107, 924, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hpos : 0<27) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 27) (h29 : ¬29*58^25 ∣ 27) (ha : ¬∃ a : ℕ, 27=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (27:ℤ)+x^3=y^2+z^5 :=
  ⟨10, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hpos : 0<28) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 28) (h29 : ¬29*58^25 ∣ 28) (ha : ¬∃ a : ℕ, 28=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (28:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hpos : 0<29) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 29) (h29 : ¬29*58^25 ∣ 29) (ha : ¬∃ a : ℕ, 29=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (29:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hpos : 0<30) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 30) (h29 : ¬29*58^25 ∣ 30) (ha : ¬∃ a : ℕ, 30=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (30:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hpos : 0<31) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 31) (h29 : ¬29*58^25 ∣ 31) (ha : ¬∃ a : ℕ, 31=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (31:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hpos : 0<32) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 32) (h29 : ¬29*58^25 ∣ 32) (ha : ¬∃ a : ℕ, 32=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (32:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hpos : 0<33) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 33) (h29 : ¬29*58^25 ∣ 33) (ha : ¬∃ a : ℕ, 33=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (33:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hpos : 0<34) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 34) (h29 : ¬29*58^25 ∣ 34) (ha : ¬∃ a : ℕ, 34=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (34:ℤ)+x^3=y^2+z^5 :=
  ⟨128, 823, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hpos : 0<35) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 35) (h29 : ¬29*58^25 ∣ 35) (ha : ¬∃ a : ℕ, 35=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (35:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hpos : 0<36) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 36) (h29 : ¬29*58^25 ∣ 36) (ha : ¬∃ a : ℕ, 36=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (36:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hpos : 0<37) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 37) (h29 : ¬29*58^25 ∣ 37) (ha : ¬∃ a : ℕ, 37=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (37:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hpos : 0<38) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 38) (h29 : ¬29*58^25 ∣ 38) (ha : ¬∃ a : ℕ, 38=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (38:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hpos : 0<39) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 39) (h29 : ¬29*58^25 ∣ 39) (ha : ¬∃ a : ℕ, 39=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (39:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 37, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hpos : 0<40) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 40) (h29 : ¬29*58^25 ∣ 40) (ha : ¬∃ a : ℕ, 40=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (40:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hpos : 0<41) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 41) (h29 : ¬29*58^25 ∣ 41) (ha : ¬∃ a : ℕ, 41=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (41:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hpos : 0<42) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 42) (h29 : ¬29*58^25 ∣ 42) (ha : ¬∃ a : ℕ, 42=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (42:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hpos : 0<43) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 43) (h29 : ¬29*58^25 ∣ 43) (ha : ¬∃ a : ℕ, 43=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (43:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hpos : 0<44) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 44) (h29 : ¬29*58^25 ∣ 44) (ha : ¬∃ a : ℕ, 44=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (44:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hpos : 0<45) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 45) (h29 : ¬29*58^25 ∣ 45) (ha : ¬∃ a : ℕ, 45=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (45:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hpos : 0<46) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 46) (h29 : ¬29*58^25 ∣ 46) (ha : ¬∃ a : ℕ, 46=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (46:ℤ)+x^3=y^2+z^5 :=
  ⟨22, 87, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hpos : 0<47) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 47) (h29 : ¬29*58^25 ∣ 47) (ha : ¬∃ a : ℕ, 47=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (47:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hpos : 0<48) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 48) (h29 : ¬29*58^25 ∣ 48) (ha : ¬∃ a : ℕ, 48=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (48:ℤ)+x^3=y^2+z^5 :=
  ⟨50, 329, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hpos : 0<49) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 49) (h29 : ¬29*58^25 ∣ 49) (ha : ¬∃ a : ℕ, 49=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (49:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hpos : 0<50) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 50) (h29 : ¬29*58^25 ∣ 50) (ha : ¬∃ a : ℕ, 50=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (50:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hpos : 0<51) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 51) (h29 : ¬29*58^25 ∣ 51) (ha : ¬∃ a : ℕ, 51=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (51:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hpos : 0<52) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 52) (h29 : ¬29*58^25 ∣ 52) (ha : ¬∃ a : ℕ, 52=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (52:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hpos : 0<53) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 53) (h29 : ¬29*58^25 ∣ 53) (ha : ¬∃ a : ℕ, 53=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (53:ℤ)+x^3=y^2+z^5 :=
  ⟨16, 32, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hpos : 0<54) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 54) (h29 : ¬29*58^25 ∣ 54) (ha : ¬∃ a : ℕ, 54=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (54:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hpos : 0<55) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 55) (h29 : ¬29*58^25 ∣ 55) (ha : ¬∃ a : ℕ, 55=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (55:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hpos : 0<56) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 56) (h29 : ¬29*58^25 ∣ 56) (ha : ¬∃ a : ℕ, 56=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (56:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hpos : 0<57) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 57) (h29 : ¬29*58^25 ∣ 57) (ha : ¬∃ a : ℕ, 57=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (57:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hpos : 0<58) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 58) (h29 : ¬29*58^25 ∣ 58) (ha : ¬∃ a : ℕ, 58=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (58:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hpos : 0<59) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 59) (h29 : ¬29*58^25 ∣ 59) (ha : ¬∃ a : ℕ, 59=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (59:ℤ)+x^3=y^2+z^5 :=
  ⟨62, 488, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hpos : 0<60) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 60) (h29 : ¬29*58^25 ∣ 60) (ha : ¬∃ a : ℕ, 60=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (60:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hpos : 0<61) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 61) (h29 : ¬29*58^25 ∣ 61) (ha : ¬∃ a : ℕ, 61=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (61:ℤ)+x^3=y^2+z^5 :=
  ⟨17, 43, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hpos : 0<62) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 62) (h29 : ¬29*58^25 ∣ 62) (ha : ¬∃ a : ℕ, 62=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (62:ℤ)+x^3=y^2+z^5 :=
  ⟨19, 83, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hpos : 0<63) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 63) (h29 : ¬29*58^25 ∣ 63) (ha : ¬∃ a : ℕ, 63=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (63:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hpos : 0<64) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 64) (h29 : ¬29*58^25 ∣ 64) (ha : ¬∃ a : ℕ, 64=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (64:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hpos : 0<65) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 65) (h29 : ¬29*58^25 ∣ 65) (ha : ¬∃ a : ℕ, 65=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (65:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hpos : 0<66) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 66) (h29 : ¬29*58^25 ∣ 66) (ha : ¬∃ a : ℕ, 66=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (66:ℤ)+x^3=y^2+z^5 :=
  ⟨14, 53, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hpos : 0<67) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 67) (h29 : ¬29*58^25 ∣ 67) (ha : ¬∃ a : ℕ, 67=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (67:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hpos : 0<68) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 68) (h29 : ¬29*58^25 ∣ 68) (ha : ¬∃ a : ℕ, 68=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (68:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hpos : 0<69) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 69) (h29 : ¬29*58^25 ∣ 69) (ha : ¬∃ a : ℕ, 69=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (69:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hpos : 0<70) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 70) (h29 : ¬29*58^25 ∣ 70) (ha : ¬∃ a : ℕ, 70=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (70:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 37, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hpos : 0<71) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 71) (h29 : ¬29*58^25 ∣ 71) (ha : ¬∃ a : ℕ, 71=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (71:ℤ)+x^3=y^2+z^5 :=
  ⟨13, 45, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hpos : 0<72) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 72) (h29 : ¬29*58^25 ∣ 72) (ha : ¬∃ a : ℕ, 72=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (72:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hpos : 0<73) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 73) (h29 : ¬29*58^25 ∣ 73) (ha : ¬∃ a : ℕ, 73=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (73:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hpos : 0<74) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 74) (h29 : ¬29*58^25 ∣ 74) (ha : ¬∃ a : ℕ, 74=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (74:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hpos : 0<75) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 75) (h29 : ¬29*58^25 ∣ 75) (ha : ¬∃ a : ℕ, 75=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (75:ℤ)+x^3=y^2+z^5 :=
  ⟨233, 3406, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hpos : 0<76) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 76) (h29 : ¬29*58^25 ∣ 76) (ha : ¬∃ a : ℕ, 76=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (76:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hpos : 0<77) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 77) (h29 : ¬29*58^25 ∣ 77) (ha : ¬∃ a : ℕ, 77=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (77:ℤ)+x^3=y^2+z^5 :=
  ⟨1262, 21116, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hpos : 0<78) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 78) (h29 : ¬29*58^25 ∣ 78) (ha : ¬∃ a : ℕ, 78=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (78:ℤ)+x^3=y^2+z^5 :=
  ⟨197, 2762, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hpos : 0<79) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 79) (h29 : ¬29*58^25 ∣ 79) (ha : ¬∃ a : ℕ, 79=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (79:ℤ)+x^3=y^2+z^5 :=
  ⟨141, 1674, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hpos : 0<80) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 80) (h29 : ¬29*58^25 ∣ 80) (ha : ¬∃ a : ℕ, 80=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (80:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hpos : 0<81) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 81) (h29 : ¬29*58^25 ∣ 81) (ha : ¬∃ a : ℕ, 81=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (81:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hpos : 0<82) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 82) (h29 : ¬29*58^25 ∣ 82) (ha : ¬∃ a : ℕ, 82=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (82:ℤ)+x^3=y^2+z^5 :=
  ⟨255, 3833, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hpos : 0<83) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 83) (h29 : ¬29*58^25 ∣ 83) (ha : ¬∃ a : ℕ, 83=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (83:ℤ)+x^3=y^2+z^5 :=
  ⟨27, 129, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hpos : 0<84) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 84) (h29 : ¬29*58^25 ∣ 84) (ha : ¬∃ a : ℕ, 84=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (84:ℤ)+x^3=y^2+z^5 :=
  ⟨10, 29, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hpos : 0<85) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 85) (h29 : ¬29*58^25 ∣ 85) (ha : ¬∃ a : ℕ, 85=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (85:ℤ)+x^3=y^2+z^5 :=
  ⟨883, 11736, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hpos : 0<86) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 86) (h29 : ¬29*58^25 ∣ 86) (ha : ¬∃ a : ℕ, 86=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (86:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hpos : 0<87) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 87) (h29 : ¬29*58^25 ∣ 87) (ha : ¬∃ a : ℕ, 87=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (87:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 28, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hpos : 0<88) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 88) (h29 : ¬29*58^25 ∣ 88) (ha : ¬∃ a : ℕ, 88=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (88:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hpos : 0<89) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 89) (h29 : ¬29*58^25 ∣ 89) (ha : ¬∃ a : ℕ, 89=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (89:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hpos : 0<90) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 90) (h29 : ¬29*58^25 ∣ 90) (ha : ¬∃ a : ℕ, 90=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (90:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hpos : 0<91) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 91) (h29 : ¬29*58^25 ∣ 91) (ha : ¬∃ a : ℕ, 91=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (91:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hpos : 0<92) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 92) (h29 : ¬29*58^25 ∣ 92) (ha : ¬∃ a : ℕ, 92=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (92:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hpos : 0<93) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 93) (h29 : ¬29*58^25 ∣ 93) (ha : ¬∃ a : ℕ, 93=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (93:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hpos : 0<94) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 94) (h29 : ¬29*58^25 ∣ 94) (ha : ¬∃ a : ℕ, 94=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (94:ℤ)+x^3=y^2+z^5 :=
  ⟨19, 77, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hpos : 0<95) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 95) (h29 : ¬29*58^25 ∣ 95) (ha : ¬∃ a : ℕ, 95=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (95:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hpos : 0<96) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 96) (h29 : ¬29*58^25 ∣ 96) (ha : ¬∃ a : ℕ, 96=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (96:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hpos : 0<97) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 97) (h29 : ¬29*58^25 ∣ 97) (ha : ¬∃ a : ℕ, 97=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (97:ℤ)+x^3=y^2+z^5 :=
  ⟨14, 53, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hpos : 0<98) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 98) (h29 : ¬29*58^25 ∣ 98) (ha : ¬∃ a : ℕ, 98=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (98:ℤ)+x^3=y^2+z^5 :=
  ⟨18, 77, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hpos : 0<99) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 99) (h29 : ¬29*58^25 ∣ 99) (ha : ¬∃ a : ℕ, 99=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (99:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hpos : 0<100) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 100) (h29 : ¬29*58^25 ∣ 100) (ha : ¬∃ a : ℕ, 100=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (100:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hpos : 0<101) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 101) (h29 : ¬29*58^25 ∣ 101) (ha : ¬∃ a : ℕ, 101=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (101:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hpos : 0<102) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 102) (h29 : ¬29*58^25 ∣ 102) (ha : ¬∃ a : ℕ, 102=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (102:ℤ)+x^3=y^2+z^5 :=
  ⟨18, 53, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hpos : 0<103) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 103) (h29 : ¬29*58^25 ∣ 103) (ha : ¬∃ a : ℕ, 103=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (103:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 14, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hpos : 0<104) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 104) (h29 : ¬29*58^25 ∣ 104) (ha : ¬∃ a : ℕ, 104=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (104:ℤ)+x^3=y^2+z^5 :=
  ⟨47, 322, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hpos : 0<105) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 105) (h29 : ¬29*58^25 ∣ 105) (ha : ¬∃ a : ℕ, 105=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (105:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hpos : 0<106) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 106) (h29 : ¬29*58^25 ∣ 106) (ha : ¬∃ a : ℕ, 106=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (106:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hpos : 0<107) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 107) (h29 : ¬29*58^25 ∣ 107) (ha : ¬∃ a : ℕ, 107=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (107:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 59, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hpos : 0<108) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 108) (h29 : ¬29*58^25 ∣ 108) (ha : ¬∃ a : ℕ, 108=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (108:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hpos : 0<109) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 109) (h29 : ¬29*58^25 ∣ 109) (ha : ¬∃ a : ℕ, 109=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (109:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 18, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hpos : 0<110) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 110) (h29 : ¬29*58^25 ∣ 110) (ha : ¬∃ a : ℕ, 110=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (110:ℤ)+x^3=y^2+z^5 :=
  ⟨19, 62, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hpos : 0<111) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 111) (h29 : ¬29*58^25 ∣ 111) (ha : ¬∃ a : ℕ, 111=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (111:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 19, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hpos : 0<112) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 112) (h29 : ¬29*58^25 ∣ 112) (ha : ¬∃ a : ℕ, 112=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (112:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hpos : 0<113) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 113) (h29 : ¬29*58^25 ∣ 113) (ha : ¬∃ a : ℕ, 113=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (113:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hpos : 0<114) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 114) (h29 : ¬29*58^25 ∣ 114) (ha : ¬∃ a : ℕ, 114=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (114:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hpos : 0<115) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 115) (h29 : ¬29*58^25 ∣ 115) (ha : ¬∃ a : ℕ, 115=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (115:ℤ)+x^3=y^2+z^5 :=
  ⟨12, 40, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hpos : 0<116) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 116) (h29 : ¬29*58^25 ∣ 116) (ha : ¬∃ a : ℕ, 116=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (116:ℤ)+x^3=y^2+z^5 :=
  ⟨16, 63, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hpos : 0<117) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 117) (h29 : ¬29*58^25 ∣ 117) (ha : ¬∃ a : ℕ, 117=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (117:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 57, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hpos : 0<118) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 118) (h29 : ¬29*58^25 ∣ 118) (ha : ¬∃ a : ℕ, 118=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (118:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hpos : 0<119) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 119) (h29 : ¬29*58^25 ∣ 119) (ha : ¬∃ a : ℕ, 119=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (119:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hpos : 0<120) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 120) (h29 : ¬29*58^25 ∣ 120) (ha : ¬∃ a : ℕ, 120=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (120:ℤ)+x^3=y^2+z^5 :=
  ⟨53, 386, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hpos : 0<121) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 121) (h29 : ¬29*58^25 ∣ 121) (ha : ¬∃ a : ℕ, 121=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (121:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hpos : 0<122) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 122) (h29 : ¬29*58^25 ∣ 122) (ha : ¬∃ a : ℕ, 122=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (122:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hpos : 0<123) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 123) (h29 : ¬29*58^25 ∣ 123) (ha : ¬∃ a : ℕ, 123=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (123:ℤ)+x^3=y^2+z^5 :=
  ⟨13, 36, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hpos : 0<124) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 124) (h29 : ¬29*58^25 ∣ 124) (ha : ¬∃ a : ℕ, 124=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (124:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hpos : 0<125) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 125) (h29 : ¬29*58^25 ∣ 125) (ha : ¬∃ a : ℕ, 125=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (125:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hpos : 0<126) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 126) (h29 : ¬29*58^25 ∣ 126) (ha : ¬∃ a : ℕ, 126=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (126:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hpos : 0<127) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 127) (h29 : ¬29*58^25 ∣ 127) (ha : ¬∃ a : ℕ, 127=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (127:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hpos : 0<128) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 128) (h29 : ¬29*58^25 ∣ 128) (ha : ¬∃ a : ℕ, 128=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (128:ℤ)+x^3=y^2+z^5 :=
  ⟨41, 100, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hpos : 0<129) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 129) (h29 : ¬29*58^25 ∣ 129) (ha : ¬∃ a : ℕ, 129=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (129:ℤ)+x^3=y^2+z^5 :=
  ⟨14, 43, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hpos : 0<130) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 130) (h29 : ¬29*58^25 ∣ 130) (ha : ¬∃ a : ℕ, 130=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (130:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 21, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hpos : 0<131) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 131) (h29 : ¬29*58^25 ∣ 131) (ha : ¬∃ a : ℕ, 131=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (131:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hpos : 0<132) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 132) (h29 : ¬29*58^25 ∣ 132) (ha : ¬∃ a : ℕ, 132=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (132:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hpos : 0<133) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 133) (h29 : ¬29*58^25 ∣ 133) (ha : ¬∃ a : ℕ, 133=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (133:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hpos : 0<134) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 134) (h29 : ¬29*58^25 ∣ 134) (ha : ¬∃ a : ℕ, 134=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (134:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hpos : 0<135) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 135) (h29 : ¬29*58^25 ∣ 135) (ha : ¬∃ a : ℕ, 135=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (135:ℤ)+x^3=y^2+z^5 :=
  ⟨233, 3552, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hpos : 0<136) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 136) (h29 : ¬29*58^25 ∣ 136) (ha : ¬∃ a : ℕ, 136=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (136:ℤ)+x^3=y^2+z^5 :=
  ⟨34, 196, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hpos : 0<137) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 137) (h29 : ¬29*58^25 ∣ 137) (ha : ¬∃ a : ℕ, 137=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (137:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hpos : 0<138) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 138) (h29 : ¬29*58^25 ∣ 138) (ha : ¬∃ a : ℕ, 138=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (138:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 59, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hpos : 0<139) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 139) (h29 : ¬29*58^25 ∣ 139) (ha : ¬∃ a : ℕ, 139=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (139:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 25, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hpos : 0<140) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 140) (h29 : ¬29*58^25 ∣ 140) (ha : ¬∃ a : ℕ, 140=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (140:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 18, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hpos : 0<141) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 141) (h29 : ¬29*58^25 ∣ 141) (ha : ¬∃ a : ℕ, 141=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (141:ℤ)+x^3=y^2+z^5 :=
  ⟨1449, 54971, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hpos : 0<142) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 142) (h29 : ¬29*58^25 ∣ 142) (ha : ¬∃ a : ℕ, 142=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (142:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hpos : 0<143) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 143) (h29 : ¬29*58^25 ∣ 143) (ha : ¬∃ a : ℕ, 143=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (143:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hpos : 0<144) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 144) (h29 : ¬29*58^25 ∣ 144) (ha : ¬∃ a : ℕ, 144=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (144:ℤ)+x^3=y^2+z^5 :=
  ⟨1, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hpos : 0<145) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 145) (h29 : ¬29*58^25 ∣ 145) (ha : ¬∃ a : ℕ, 145=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (145:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hpos : 0<146) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 146) (h29 : ¬29*58^25 ∣ 146) (ha : ¬∃ a : ℕ, 146=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (146:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hpos : 0<147) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 147) (h29 : ¬29*58^25 ∣ 147) (ha : ¬∃ a : ℕ, 147=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (147:ℤ)+x^3=y^2+z^5 :=
  ⟨1435, 45939, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hpos : 0<148) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 148) (h29 : ¬29*58^25 ∣ 148) (ha : ¬∃ a : ℕ, 148=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (148:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hpos : 0<149) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 149) (h29 : ¬29*58^25 ∣ 149) (ha : ¬∃ a : ℕ, 149=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (149:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hpos : 0<150) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 150) (h29 : ¬29*58^25 ∣ 150) (ha : ¬∃ a : ℕ, 150=2^25*(29*a+22)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (150:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 20, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_1 hpos hd h29 ha
  · exact exists_2 hpos hd h29 ha
  · exact exists_3 hpos hd h29 ha
  · exact exists_4 hpos hd h29 ha
  · exact exists_5 hpos hd h29 ha
  · exact exists_6 hpos hd h29 ha
  · exact exists_7 hpos hd h29 ha
  · exact exists_8 hpos hd h29 ha
  · exact exists_9 hpos hd h29 ha
  · exact exists_10 hpos hd h29 ha
  · exact exists_11 hpos hd h29 ha
  · exact exists_12 hpos hd h29 ha
  · exact exists_13 hpos hd h29 ha
  · exact exists_14 hpos hd h29 ha
  · exact exists_15 hpos hd h29 ha
  · exact exists_16 hpos hd h29 ha
  · exact exists_17 hpos hd h29 ha
  · exact exists_18 hpos hd h29 ha
  · exact exists_19 hpos hd h29 ha
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_20 hpos hd h29 ha
  · exact exists_21 hpos hd h29 ha
  · exact exists_22 hpos hd h29 ha
  · exact exists_23 hpos hd h29 ha
  · exact exists_24 hpos hd h29 ha
  · exact exists_25 hpos hd h29 ha
  · exact exists_26 hpos hd h29 ha
  · exact exists_27 hpos hd h29 ha
  · exact exists_28 hpos hd h29 ha
  · exact exists_29 hpos hd h29 ha
  · exact exists_30 hpos hd h29 ha
  · exact exists_31 hpos hd h29 ha
  · exact exists_32 hpos hd h29 ha
  · exact exists_33 hpos hd h29 ha
  · exact exists_34 hpos hd h29 ha
  · exact exists_35 hpos hd h29 ha
  · exact exists_36 hpos hd h29 ha
  · exact exists_37 hpos hd h29 ha
  · exact exists_38 hpos hd h29 ha
  · exact exists_39 hpos hd h29 ha
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_40 hpos hd h29 ha
  · exact exists_41 hpos hd h29 ha
  · exact exists_42 hpos hd h29 ha
  · exact exists_43 hpos hd h29 ha
  · exact exists_44 hpos hd h29 ha
  · exact exists_45 hpos hd h29 ha
  · exact exists_46 hpos hd h29 ha
  · exact exists_47 hpos hd h29 ha
  · exact exists_48 hpos hd h29 ha
  · exact exists_49 hpos hd h29 ha
  · exact exists_50 hpos hd h29 ha
  · exact exists_51 hpos hd h29 ha
  · exact exists_52 hpos hd h29 ha
  · exact exists_53 hpos hd h29 ha
  · exact exists_54 hpos hd h29 ha
  · exact exists_55 hpos hd h29 ha
  · exact exists_56 hpos hd h29 ha
  · exact exists_57 hpos hd h29 ha
  · exact exists_58 hpos hd h29 ha
  · exact exists_59 hpos hd h29 ha
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_60 hpos hd h29 ha
  · exact exists_61 hpos hd h29 ha
  · exact exists_62 hpos hd h29 ha
  · exact exists_63 hpos hd h29 ha
  · exact exists_64 hpos hd h29 ha
  · exact exists_65 hpos hd h29 ha
  · exact exists_66 hpos hd h29 ha
  · exact exists_67 hpos hd h29 ha
  · exact exists_68 hpos hd h29 ha
  · exact exists_69 hpos hd h29 ha
  · exact exists_70 hpos hd h29 ha
  · exact exists_71 hpos hd h29 ha
  · exact exists_72 hpos hd h29 ha
  · exact exists_73 hpos hd h29 ha
  · exact exists_74 hpos hd h29 ha
  · exact exists_75 hpos hd h29 ha
  · exact exists_76 hpos hd h29 ha
  · exact exists_77 hpos hd h29 ha
  · exact exists_78 hpos hd h29 ha
  · exact exists_79 hpos hd h29 ha
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_80 hpos hd h29 ha
  · exact exists_81 hpos hd h29 ha
  · exact exists_82 hpos hd h29 ha
  · exact exists_83 hpos hd h29 ha
  · exact exists_84 hpos hd h29 ha
  · exact exists_85 hpos hd h29 ha
  · exact exists_86 hpos hd h29 ha
  · exact exists_87 hpos hd h29 ha
  · exact exists_88 hpos hd h29 ha
  · exact exists_89 hpos hd h29 ha
  · exact exists_90 hpos hd h29 ha
  · exact exists_91 hpos hd h29 ha
  · exact exists_92 hpos hd h29 ha
  · exact exists_93 hpos hd h29 ha
  · exact exists_94 hpos hd h29 ha
  · exact exists_95 hpos hd h29 ha
  · exact exists_96 hpos hd h29 ha
  · exact exists_97 hpos hd h29 ha
  · exact exists_98 hpos hd h29 ha
  · exact exists_99 hpos hd h29 ha
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_100 hpos hd h29 ha
  · exact exists_101 hpos hd h29 ha
  · exact exists_102 hpos hd h29 ha
  · exact exists_103 hpos hd h29 ha
  · exact exists_104 hpos hd h29 ha
  · exact exists_105 hpos hd h29 ha
  · exact exists_106 hpos hd h29 ha
  · exact exists_107 hpos hd h29 ha
  · exact exists_108 hpos hd h29 ha
  · exact exists_109 hpos hd h29 ha
  · exact exists_110 hpos hd h29 ha
  · exact exists_111 hpos hd h29 ha
  · exact exists_112 hpos hd h29 ha
  · exact exists_113 hpos hd h29 ha
  · exact exists_114 hpos hd h29 ha
  · exact exists_115 hpos hd h29 ha
  · exact exists_116 hpos hd h29 ha
  · exact exists_117 hpos hd h29 ha
  · exact exists_118 hpos hd h29 ha
  · exact exists_119 hpos hd h29 ha
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_120 hpos hd h29 ha
  · exact exists_121 hpos hd h29 ha
  · exact exists_122 hpos hd h29 ha
  · exact exists_123 hpos hd h29 ha
  · exact exists_124 hpos hd h29 ha
  · exact exists_125 hpos hd h29 ha
  · exact exists_126 hpos hd h29 ha
  · exact exists_127 hpos hd h29 ha
  · exact exists_128 hpos hd h29 ha
  · exact exists_129 hpos hd h29 ha
  · exact exists_130 hpos hd h29 ha
  · exact exists_131 hpos hd h29 ha
  · exact exists_132 hpos hd h29 ha
  · exact exists_133 hpos hd h29 ha
  · exact exists_134 hpos hd h29 ha
  · exact exists_135 hpos hd h29 ha
  · exact exists_136 hpos hd h29 ha
  · exact exists_137 hpos hd h29 ha
  · exact exists_138 hpos hd h29 ha
  · exact exists_139 hpos hd h29 ha
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_140 hpos hd h29 ha
  · exact exists_141 hpos hd h29 ha
  · exact exists_142 hpos hd h29 ha
  · exact exists_143 hpos hd h29 ha
  · exact exists_144 hpos hd h29 ha
  · exact exists_145 hpos hd h29 ha
  · exact exists_146 hpos hd h29 ha
  · exact exists_147 hpos hd h29 ha
  · exact exists_148 hpos hd h29 ha
  · exact exists_149 hpos hd h29 ha
  · exact exists_150 hpos hd h29 ha

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h29 : ¬29*58^25 ∣ n) (ha : ¬∃ a : ℕ, n=2^25*(29*a+22)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hpos hd h29 ha
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hpos hd h29 ha
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hpos hd h29 ha
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hpos hd h29 ha
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hpos hd h29 ha
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hpos hd h29 ha
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hpos hd h29 ha
  exact exists_block_140_150 n h140 hN hpos hd h29 ha

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0<n → (∀ k : ℕ, 2≤k → ¬k^30 ∣ n) → ¬29*58^25 ∣ n → (¬∃ a : ℕ, n=2^25*(29*a+22)) → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0<n → (∀ k : ℕ, 2≤k → ¬k^30 ∣ n) → ¬29*58^25 ∣ n → (¬∃ a : ℕ, n=2^25*(29*a+22)) → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5

theorem H1_holds : H1 := by
  intro n hN hpos hd h29 ha
  exact exists_of_range n (Nat.zero_le n) hN hpos hd h29 ha

theorem main : H1 → H2 → OMA.R_oeis_a266985_R1.H2 := by
  intro h1 h2 n hpos hd h29 ha
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hpos hd h29 ha
  · exact h1 n h hpos hd h29 ha

end OMA.R_oeis_a266985_R1_H2_R1
