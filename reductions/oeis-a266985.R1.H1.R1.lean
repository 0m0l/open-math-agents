import OMAReductions.R_oeis_a266985_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H1 of oeis-a266985.R1; n = 0 is contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a266985_R1_H1_R1

private theorem exists_0 (hpos : 0<0) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 0) (h25 : ¬2^25 ∣ 0) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(0:ℤ)+x^3=y^2+z^5 :=
  absurd hpos (by decide)
private theorem exists_1 (hpos : 0<1) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 1) (h25 : ¬2^25 ∣ 1) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(1:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (hpos : 0<2) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 2) (h25 : ¬2^25 ∣ 2) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(2:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 22, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hpos : 0<3) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 3) (h25 : ¬2^25 ∣ 3) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(3:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hpos : 0<4) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 4) (h25 : ¬2^25 ∣ 4) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(4:ℤ)+x^3=y^2+z^5 :=
  ⟨37, 218, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hpos : 0<5) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 5) (h25 : ¬2^25 ∣ 5) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(5:ℤ)+x^3=y^2+z^5 :=
  ⟨65, 337, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hpos : 0<6) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 6) (h25 : ¬2^25 ∣ 6) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(6:ℤ)+x^3=y^2+z^5 :=
  ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hpos : 0<7) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 7) (h25 : ¬2^25 ∣ 7) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(7:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hpos : 0<8) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 8) (h25 : ¬2^25 ∣ 8) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(8:ℤ)+x^3=y^2+z^5 :=
  ⟨14, 52, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hpos : 0<9) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 9) (h25 : ¬2^25 ∣ 9) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(9:ℤ)+x^3=y^2+z^5 :=
  ⟨16, 62, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hpos : 0<10) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 10) (h25 : ¬2^25 ∣ 10) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(10:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hpos : 0<11) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 11) (h25 : ¬2^25 ∣ 11) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(11:ℤ)+x^3=y^2+z^5 :=
  ⟨115, 1192, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hpos : 0<12) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 12) (h25 : ¬2^25 ∣ 12) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(12:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hpos : 0<13) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 13) (h25 : ¬2^25 ∣ 13) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(13:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 16, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hpos : 0<14) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 14) (h25 : ¬2^25 ∣ 14) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(14:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hpos : 0<15) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 15) (h25 : ¬2^25 ∣ 15) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(15:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hpos : 0<16) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 16) (h25 : ¬2^25 ∣ 16) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(16:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hpos : 0<17) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 17) (h25 : ¬2^25 ∣ 17) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(17:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hpos : 0<18) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 18) (h25 : ¬2^25 ∣ 18) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(18:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 18, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hpos : 0<19) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 19) (h25 : ¬2^25 ∣ 19) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(19:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hpos : 0<20) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 20) (h25 : ¬2^25 ∣ 20) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(20:ℤ)+x^3=y^2+z^5 :=
  ⟨22, 98, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hpos : 0<21) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 21) (h25 : ¬2^25 ∣ 21) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(21:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hpos : 0<22) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 22) (h25 : ¬2^25 ∣ 22) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(22:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hpos : 0<23) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 23) (h25 : ¬2^25 ∣ 23) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(23:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hpos : 0<24) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 24) (h25 : ¬2^25 ∣ 24) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(24:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hpos : 0<25) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 25) (h25 : ¬2^25 ∣ 25) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(25:ℤ)+x^3=y^2+z^5 :=
  ⟨3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hpos : 0<26) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 26) (h25 : ¬2^25 ∣ 26) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(26:ℤ)+x^3=y^2+z^5 :=
  ⟨27, 109, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hpos : 0<27) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 27) (h25 : ¬2^25 ∣ 27) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(27:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hpos : 0<28) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 28) (h25 : ¬2^25 ∣ 28) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(28:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hpos : 0<29) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 29) (h25 : ¬2^25 ∣ 29) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(29:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hpos : 0<30) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 30) (h25 : ¬2^25 ∣ 30) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(30:ℤ)+x^3=y^2+z^5 :=
  ⟨12033, 1067500, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hpos : 0<31) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 31) (h25 : ¬2^25 ∣ 31) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(31:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hpos : 0<32) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 32) (h25 : ¬2^25 ∣ 32) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(32:ℤ)+x^3=y^2+z^5 :=
  ⟨54, 375, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hpos : 0<33) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 33) (h25 : ¬2^25 ∣ 33) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(33:ℤ)+x^3=y^2+z^5 :=
  ⟨33, 56, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hpos : 0<34) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 34) (h25 : ¬2^25 ∣ 34) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(34:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 36, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hpos : 0<35) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 35) (h25 : ¬2^25 ∣ 35) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(35:ℤ)+x^3=y^2+z^5 :=
  ⟨23, 110, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hpos : 0<36) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 36) (h25 : ¬2^25 ∣ 36) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(36:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hpos : 0<37) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 37) (h25 : ¬2^25 ∣ 37) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(37:ℤ)+x^3=y^2+z^5 :=
  ⟨189, 2592, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hpos : 0<38) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 38) (h25 : ¬2^25 ∣ 38) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(38:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hpos : 0<39) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 39) (h25 : ¬2^25 ∣ 39) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(39:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 21, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hpos : 0<40) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 40) (h25 : ¬2^25 ∣ 40) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(40:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hpos : 0<41) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 41) (h25 : ¬2^25 ∣ 41) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(41:ℤ)+x^3=y^2+z^5 :=
  ⟨12, 38, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hpos : 0<42) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 42) (h25 : ¬2^25 ∣ 42) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(42:ℤ)+x^3=y^2+z^5 :=
  ⟨99, 985, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hpos : 0<43) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 43) (h25 : ¬2^25 ∣ 43) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(43:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hpos : 0<44) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 44) (h25 : ¬2^25 ∣ 44) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(44:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hpos : 0<45) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 45) (h25 : ¬2^25 ∣ 45) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(45:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hpos : 0<46) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 46) (h25 : ¬2^25 ∣ 46) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(46:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hpos : 0<47) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 47) (h25 : ¬2^25 ∣ 47) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(47:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hpos : 0<48) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 48) (h25 : ¬2^25 ∣ 48) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(48:ℤ)+x^3=y^2+z^5 :=
  ⟨60, 428, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hpos : 0<49) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 49) (h25 : ¬2^25 ∣ 49) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(49:ℤ)+x^3=y^2+z^5 :=
  ⟨13, 46, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hpos : 0<50) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 50) (h25 : ¬2^25 ∣ 50) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(50:ℤ)+x^3=y^2+z^5 :=
  ⟨57, 430, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hpos : 0<51) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 51) (h25 : ¬2^25 ∣ 51) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(51:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hpos : 0<52) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 52) (h25 : ¬2^25 ∣ 52) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(52:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hpos : 0<53) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 53) (h25 : ¬2^25 ∣ 53) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(53:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hpos : 0<54) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 54) (h25 : ¬2^25 ∣ 54) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(54:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hpos : 0<55) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 55) (h25 : ¬2^25 ∣ 55) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(55:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hpos : 0<56) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 56) (h25 : ¬2^25 ∣ 56) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(56:ℤ)+x^3=y^2+z^5 :=
  ⟨297, 5082, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hpos : 0<57) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 57) (h25 : ¬2^25 ∣ 57) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(57:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hpos : 0<58) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 58) (h25 : ¬2^25 ∣ 58) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(58:ℤ)+x^3=y^2+z^5 :=
  ⟨28, 137, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hpos : 0<59) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 59) (h25 : ¬2^25 ∣ 59) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(59:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hpos : 0<60) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 60) (h25 : ¬2^25 ∣ 60) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(60:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hpos : 0<61) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 61) (h25 : ¬2^25 ∣ 61) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(61:ℤ)+x^3=y^2+z^5 :=
  ⟨97, 938, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hpos : 0<62) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 62) (h25 : ¬2^25 ∣ 62) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(62:ℤ)+x^3=y^2+z^5 :=
  ⟨4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hpos : 0<63) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 63) (h25 : ¬2^25 ∣ 63) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(63:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hpos : 0<64) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 64) (h25 : ¬2^25 ∣ 64) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(64:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hpos : 0<65) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 65) (h25 : ¬2^25 ∣ 65) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(65:ℤ)+x^3=y^2+z^5 :=
  ⟨102, 1030, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hpos : 0<66) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 66) (h25 : ¬2^25 ∣ 66) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(66:ℤ)+x^3=y^2+z^5 :=
  ⟨23, 110, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hpos : 0<67) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 67) (h25 : ¬2^25 ∣ 67) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(67:ℤ)+x^3=y^2+z^5 :=
  ⟨27, 53, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hpos : 0<68) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 68) (h25 : ¬2^25 ∣ 68) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(68:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hpos : 0<69) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 69) (h25 : ¬2^25 ∣ 69) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(69:ℤ)+x^3=y^2+z^5 :=
  ⟨409, 4794, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hpos : 0<70) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 70) (h25 : ¬2^25 ∣ 70) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(70:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hpos : 0<71) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 71) (h25 : ¬2^25 ∣ 71) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(71:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hpos : 0<72) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 72) (h25 : ¬2^25 ∣ 72) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(72:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hpos : 0<73) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 73) (h25 : ¬2^25 ∣ 73) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(73:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hpos : 0<74) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 74) (h25 : ¬2^25 ∣ 74) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(74:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 35, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hpos : 0<75) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 75) (h25 : ¬2^25 ∣ 75) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(75:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hpos : 0<76) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 76) (h25 : ¬2^25 ∣ 76) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(76:ℤ)+x^3=y^2+z^5 :=
  ⟨39, 206, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hpos : 0<77) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 77) (h25 : ¬2^25 ∣ 77) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(77:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hpos : 0<78) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 78) (h25 : ¬2^25 ∣ 78) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(78:ℤ)+x^3=y^2+z^5 :=
  ⟨20, 89, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hpos : 0<79) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 79) (h25 : ¬2^25 ∣ 79) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(79:ℤ)+x^3=y^2+z^5 :=
  ⟨12, 25, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hpos : 0<80) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 80) (h25 : ¬2^25 ∣ 80) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(80:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 20, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hpos : 0<81) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 81) (h25 : ¬2^25 ∣ 81) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(81:ℤ)+x^3=y^2+z^5 :=
  ⟨10, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hpos : 0<82) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 82) (h25 : ¬2^25 ∣ 82) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(82:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hpos : 0<83) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 83) (h25 : ¬2^25 ∣ 83) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(83:ℤ)+x^3=y^2+z^5 :=
  ⟨43, 280, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hpos : 0<84) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 84) (h25 : ¬2^25 ∣ 84) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(84:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hpos : 0<85) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 85) (h25 : ¬2^25 ∣ 85) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(85:ℤ)+x^3=y^2+z^5 :=
  ⟨32, 126, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hpos : 0<86) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 86) (h25 : ¬2^25 ∣ 86) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(86:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hpos : 0<87) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 87) (h25 : ¬2^25 ∣ 87) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(87:ℤ)+x^3=y^2+z^5 :=
  ⟨20, 83, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hpos : 0<88) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 88) (h25 : ¬2^25 ∣ 88) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(88:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hpos : 0<89) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 89) (h25 : ¬2^25 ∣ 89) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(89:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hpos : 0<90) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 90) (h25 : ¬2^25 ∣ 90) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(90:ℤ)+x^3=y^2+z^5 :=
  ⟨24, 103, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hpos : 0<91) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 91) (h25 : ¬2^25 ∣ 91) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(91:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hpos : 0<92) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 92) (h25 : ¬2^25 ∣ 92) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(92:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hpos : 0<93) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 93) (h25 : ¬2^25 ∣ 93) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(93:ℤ)+x^3=y^2+z^5 :=
  ⟨26, 26, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hpos : 0<94) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 94) (h25 : ¬2^25 ∣ 94) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(94:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hpos : 0<95) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 95) (h25 : ¬2^25 ∣ 95) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(95:ℤ)+x^3=y^2+z^5 :=
  ⟨16, 63, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hpos : 0<96) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 96) (h25 : ¬2^25 ∣ 96) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(96:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hpos : 0<97) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 97) (h25 : ¬2^25 ∣ 97) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(97:ℤ)+x^3=y^2+z^5 :=
  ⟨31, 163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hpos : 0<98) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 98) (h25 : ¬2^25 ∣ 98) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(98:ℤ)+x^3=y^2+z^5 :=
  ⟨2627, 128706, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hpos : 0<99) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 99) (h25 : ¬2^25 ∣ 99) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(99:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hpos : 0<100) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 100) (h25 : ¬2^25 ∣ 100) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(100:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hpos : 0<101) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 101) (h25 : ¬2^25 ∣ 101) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(101:ℤ)+x^3=y^2+z^5 :=
  ⟨39, 13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hpos : 0<102) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 102) (h25 : ¬2^25 ∣ 102) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(102:ℤ)+x^3=y^2+z^5 :=
  ⟨47, 61, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hpos : 0<103) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 103) (h25 : ¬2^25 ∣ 103) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(103:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hpos : 0<104) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 104) (h25 : ¬2^25 ∣ 104) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(104:ℤ)+x^3=y^2+z^5 :=
  ⟨28, 71, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hpos : 0<105) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 105) (h25 : ¬2^25 ∣ 105) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(105:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 35, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hpos : 0<106) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 106) (h25 : ¬2^25 ∣ 106) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(106:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 12, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hpos : 0<107) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 107) (h25 : ¬2^25 ∣ 107) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(107:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 55, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hpos : 0<108) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 108) (h25 : ¬2^25 ∣ 108) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(108:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hpos : 0<109) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 109) (h25 : ¬2^25 ∣ 109) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(109:ℤ)+x^3=y^2+z^5 :=
  ⟨269, 4325, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hpos : 0<110) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 110) (h25 : ¬2^25 ∣ 110) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(110:ℤ)+x^3=y^2+z^5 :=
  ⟨73, 610, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hpos : 0<111) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 111) (h25 : ¬2^25 ∣ 111) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(111:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 20, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hpos : 0<112) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 112) (h25 : ¬2^25 ∣ 112) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(112:ℤ)+x^3=y^2+z^5 :=
  ⟨96, 940, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hpos : 0<113) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 113) (h25 : ¬2^25 ∣ 113) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(113:ℤ)+x^3=y^2+z^5 :=
  ⟨18, 74, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hpos : 0<114) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 114) (h25 : ¬2^25 ∣ 114) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(114:ℤ)+x^3=y^2+z^5 :=
  ⟨20, 69, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hpos : 0<115) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 115) (h25 : ¬2^25 ∣ 115) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(115:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hpos : 0<116) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 116) (h25 : ¬2^25 ∣ 116) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(116:ℤ)+x^3=y^2+z^5 :=
  ⟨12, 37, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hpos : 0<117) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 117) (h25 : ¬2^25 ∣ 117) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(117:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hpos : 0<118) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 118) (h25 : ¬2^25 ∣ 118) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(118:ℤ)+x^3=y^2+z^5 :=
  ⟨23, 105, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hpos : 0<119) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 119) (h25 : ¬2^25 ∣ 119) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(119:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hpos : 0<120) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 120) (h25 : ¬2^25 ∣ 120) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(120:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hpos : 0<121) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 121) (h25 : ¬2^25 ∣ 121) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(121:ℤ)+x^3=y^2+z^5 :=
  ⟨9, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hpos : 0<122) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 122) (h25 : ¬2^25 ∣ 122) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(122:ℤ)+x^3=y^2+z^5 :=
  ⟨329, 5954, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hpos : 0<123) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 123) (h25 : ¬2^25 ∣ 123) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(123:ℤ)+x^3=y^2+z^5 :=
  ⟨5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hpos : 0<124) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 124) (h25 : ¬2^25 ∣ 124) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(124:ℤ)+x^3=y^2+z^5 :=
  ⟨20, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hpos : 0<125) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 125) (h25 : ¬2^25 ∣ 125) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(125:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hpos : 0<126) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 126) (h25 : ¬2^25 ∣ 126) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(126:ℤ)+x^3=y^2+z^5 :=
  ⟨16, 63, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hpos : 0<127) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 127) (h25 : ¬2^25 ∣ 127) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(127:ℤ)+x^3=y^2+z^5 :=
  ⟨10, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hpos : 0<128) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 128) (h25 : ¬2^25 ∣ 128) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(128:ℤ)+x^3=y^2+z^5 :=
  ⟨12, 24, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hpos : 0<129) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 129) (h25 : ¬2^25 ∣ 129) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(129:ℤ)+x^3=y^2+z^5 :=
  ⟨15, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hpos : 0<130) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 130) (h25 : ¬2^25 ∣ 130) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(130:ℤ)+x^3=y^2+z^5 :=
  ⟨16, 29, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hpos : 0<131) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 131) (h25 : ¬2^25 ∣ 131) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(131:ℤ)+x^3=y^2+z^5 :=
  ⟨830, 23912, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hpos : 0<132) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 132) (h25 : ¬2^25 ∣ 132) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(132:ℤ)+x^3=y^2+z^5 :=
  ⟨10, 25, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hpos : 0<133) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 133) (h25 : ¬2^25 ∣ 133) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(133:ℤ)+x^3=y^2+z^5 :=
  ⟨240, 2718, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hpos : 0<134) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 134) (h25 : ¬2^25 ∣ 134) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(134:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hpos : 0<135) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 135) (h25 : ¬2^25 ∣ 135) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(135:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hpos : 0<136) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 136) (h25 : ¬2^25 ∣ 136) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(136:ℤ)+x^3=y^2+z^5 :=
  ⟨34, 80, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hpos : 0<137) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 137) (h25 : ¬2^25 ∣ 137) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(137:ℤ)+x^3=y^2+z^5 :=
  ⟨21, 90, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hpos : 0<138) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 138) (h25 : ¬2^25 ∣ 138) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(138:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hpos : 0<139) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 139) (h25 : ¬2^25 ∣ 139) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(139:ℤ)+x^3=y^2+z^5 :=
  ⟨274, 244, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hpos : 0<140) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 140) (h25 : ¬2^25 ∣ 140) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(140:ℤ)+x^3=y^2+z^5 :=
  ⟨13, 45, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hpos : 0<141) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 141) (h25 : ¬2^25 ∣ 141) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(141:ℤ)+x^3=y^2+z^5 :=
  ⟨75, 647, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hpos : 0<142) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 142) (h25 : ¬2^25 ∣ 142) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(142:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hpos : 0<143) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 143) (h25 : ¬2^25 ∣ 143) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(143:ℤ)+x^3=y^2+z^5 :=
  ⟨11, 34, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hpos : 0<144) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 144) (h25 : ¬2^25 ∣ 144) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(144:ℤ)+x^3=y^2+z^5 :=
  ⟨26, 25, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hpos : 0<145) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 145) (h25 : ¬2^25 ∣ 145) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(145:ℤ)+x^3=y^2+z^5 :=
  ⟨85, 673, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hpos : 0<146) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 146) (h25 : ¬2^25 ∣ 146) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(146:ℤ)+x^3=y^2+z^5 :=
  ⟨7, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hpos : 0<147) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 147) (h25 : ¬2^25 ∣ 147) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(147:ℤ)+x^3=y^2+z^5 :=
  ⟨35, 161, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hpos : 0<148) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 148) (h25 : ¬2^25 ∣ 148) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(148:ℤ)+x^3=y^2+z^5 :=
  ⟨6, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hpos : 0<149) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 149) (h25 : ¬2^25 ∣ 149) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(149:ℤ)+x^3=y^2+z^5 :=
  ⟨13, 32, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hpos : 0<150) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ 150) (h25 : ¬2^25 ∣ 150) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(150:ℤ)+x^3=y^2+z^5 :=
  ⟨8, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_1 hpos hd h25
  · exact exists_2 hpos hd h25
  · exact exists_3 hpos hd h25
  · exact exists_4 hpos hd h25
  · exact exists_5 hpos hd h25
  · exact exists_6 hpos hd h25
  · exact exists_7 hpos hd h25
  · exact exists_8 hpos hd h25
  · exact exists_9 hpos hd h25
  · exact exists_10 hpos hd h25
  · exact exists_11 hpos hd h25
  · exact exists_12 hpos hd h25
  · exact exists_13 hpos hd h25
  · exact exists_14 hpos hd h25
  · exact exists_15 hpos hd h25
  · exact exists_16 hpos hd h25
  · exact exists_17 hpos hd h25
  · exact exists_18 hpos hd h25
  · exact exists_19 hpos hd h25
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_20 hpos hd h25
  · exact exists_21 hpos hd h25
  · exact exists_22 hpos hd h25
  · exact exists_23 hpos hd h25
  · exact exists_24 hpos hd h25
  · exact exists_25 hpos hd h25
  · exact exists_26 hpos hd h25
  · exact exists_27 hpos hd h25
  · exact exists_28 hpos hd h25
  · exact exists_29 hpos hd h25
  · exact exists_30 hpos hd h25
  · exact exists_31 hpos hd h25
  · exact exists_32 hpos hd h25
  · exact exists_33 hpos hd h25
  · exact exists_34 hpos hd h25
  · exact exists_35 hpos hd h25
  · exact exists_36 hpos hd h25
  · exact exists_37 hpos hd h25
  · exact exists_38 hpos hd h25
  · exact exists_39 hpos hd h25
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_40 hpos hd h25
  · exact exists_41 hpos hd h25
  · exact exists_42 hpos hd h25
  · exact exists_43 hpos hd h25
  · exact exists_44 hpos hd h25
  · exact exists_45 hpos hd h25
  · exact exists_46 hpos hd h25
  · exact exists_47 hpos hd h25
  · exact exists_48 hpos hd h25
  · exact exists_49 hpos hd h25
  · exact exists_50 hpos hd h25
  · exact exists_51 hpos hd h25
  · exact exists_52 hpos hd h25
  · exact exists_53 hpos hd h25
  · exact exists_54 hpos hd h25
  · exact exists_55 hpos hd h25
  · exact exists_56 hpos hd h25
  · exact exists_57 hpos hd h25
  · exact exists_58 hpos hd h25
  · exact exists_59 hpos hd h25
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_60 hpos hd h25
  · exact exists_61 hpos hd h25
  · exact exists_62 hpos hd h25
  · exact exists_63 hpos hd h25
  · exact exists_64 hpos hd h25
  · exact exists_65 hpos hd h25
  · exact exists_66 hpos hd h25
  · exact exists_67 hpos hd h25
  · exact exists_68 hpos hd h25
  · exact exists_69 hpos hd h25
  · exact exists_70 hpos hd h25
  · exact exists_71 hpos hd h25
  · exact exists_72 hpos hd h25
  · exact exists_73 hpos hd h25
  · exact exists_74 hpos hd h25
  · exact exists_75 hpos hd h25
  · exact exists_76 hpos hd h25
  · exact exists_77 hpos hd h25
  · exact exists_78 hpos hd h25
  · exact exists_79 hpos hd h25
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_80 hpos hd h25
  · exact exists_81 hpos hd h25
  · exact exists_82 hpos hd h25
  · exact exists_83 hpos hd h25
  · exact exists_84 hpos hd h25
  · exact exists_85 hpos hd h25
  · exact exists_86 hpos hd h25
  · exact exists_87 hpos hd h25
  · exact exists_88 hpos hd h25
  · exact exists_89 hpos hd h25
  · exact exists_90 hpos hd h25
  · exact exists_91 hpos hd h25
  · exact exists_92 hpos hd h25
  · exact exists_93 hpos hd h25
  · exact exists_94 hpos hd h25
  · exact exists_95 hpos hd h25
  · exact exists_96 hpos hd h25
  · exact exists_97 hpos hd h25
  · exact exists_98 hpos hd h25
  · exact exists_99 hpos hd h25
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_100 hpos hd h25
  · exact exists_101 hpos hd h25
  · exact exists_102 hpos hd h25
  · exact exists_103 hpos hd h25
  · exact exists_104 hpos hd h25
  · exact exists_105 hpos hd h25
  · exact exists_106 hpos hd h25
  · exact exists_107 hpos hd h25
  · exact exists_108 hpos hd h25
  · exact exists_109 hpos hd h25
  · exact exists_110 hpos hd h25
  · exact exists_111 hpos hd h25
  · exact exists_112 hpos hd h25
  · exact exists_113 hpos hd h25
  · exact exists_114 hpos hd h25
  · exact exists_115 hpos hd h25
  · exact exists_116 hpos hd h25
  · exact exists_117 hpos hd h25
  · exact exists_118 hpos hd h25
  · exact exists_119 hpos hd h25
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_120 hpos hd h25
  · exact exists_121 hpos hd h25
  · exact exists_122 hpos hd h25
  · exact exists_123 hpos hd h25
  · exact exists_124 hpos hd h25
  · exact exists_125 hpos hd h25
  · exact exists_126 hpos hd h25
  · exact exists_127 hpos hd h25
  · exact exists_128 hpos hd h25
  · exact exists_129 hpos hd h25
  · exact exists_130 hpos hd h25
  · exact exists_131 hpos hd h25
  · exact exists_132 hpos hd h25
  · exact exists_133 hpos hd h25
  · exact exists_134 hpos hd h25
  · exact exists_135 hpos hd h25
  · exact exists_136 hpos hd h25
  · exact exists_137 hpos hd h25
  · exact exists_138 hpos hd h25
  · exact exists_139 hpos hd h25
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  interval_cases n
  · exact exists_140 hpos hd h25
  · exact exists_141 hpos hd h25
  · exact exists_142 hpos hd h25
  · exact exists_143 hpos hd h25
  · exact exists_144 hpos hd h25
  · exact exists_145 hpos hd h25
  · exact exists_146 hpos hd h25
  · exact exists_147 hpos hd h25
  · exact exists_148 hpos hd h25
  · exact exists_149 hpos hd h25
  · exact exists_150 hpos hd h25

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hpos : 0<n) (hd : ∀ k : ℕ, 2≤k → ¬k^30 ∣ n) (h25 : ¬2^25 ∣ n) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hpos hd h25
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hpos hd h25
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hpos hd h25
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hpos hd h25
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hpos hd h25
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hpos hd h25
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hpos hd h25
  exact exists_block_140_150 n h140 hN hpos hd h25

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0<n → (∀ k : ℕ, 2≤k → ¬k^30 ∣ n) → ¬2^25 ∣ n → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0<n → (∀ k : ℕ, 2≤k → ¬k^30 ∣ n) → ¬2^25 ∣ n → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5

theorem H1_holds : H1 := by
  intro n hN hpos hd h25
  exact exists_of_range n (Nat.zero_le n) hN hpos hd h25

theorem main : H1 → H2 → OMA.R_oeis_a266985_R1.H1 := by
  intro h1 h2 n hpos hd h25
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hpos hd h25
  · exact h1 n h hpos hd h25

end OMA.R_oeis_a266985_R1_H1_R1
