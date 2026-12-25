import OMAReductions.R_oeis_a283269_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H4 of oeis-a283269.R2; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a283269_R2_H4_R1

private theorem exists_0 (ho : Odd 0) (h8 : 0 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(0 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_1 (ho : Odd 1) (h8 : 1 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(1 : ℤ) - 3*s^4 :=
  ⟨1, 1, 7, by norm_num⟩
private theorem exists_2 (ho : Odd 2) (h8 : 2 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(2 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) (h8 : 3 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(3 : ℤ) - 3*s^4 :=
  ⟨0, 3, 0, by norm_num⟩
private theorem exists_4 (ho : Odd 4) (h8 : 4 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(4 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) (h8 : 5 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(5 : ℤ) - 3*s^4 :=
  ⟨1, 1, 19, by norm_num⟩
private theorem exists_6 (ho : Odd 6) (h8 : 6 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(6 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) (h8 : 7 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(7 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_8 (ho : Odd 8) (h8 : 8 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(8 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) (h8 : 9 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(9 : ℤ) - 3*s^4 :=
  ⟨0, 1, 26, by norm_num⟩
private theorem exists_10 (ho : Odd 10) (h8 : 10 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(10 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) (h8 : 11 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(11 : ℤ) - 3*s^4 :=
  ⟨2, 1, 28, by norm_num⟩
private theorem exists_12 (ho : Odd 12) (h8 : 12 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(12 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) (h8 : 13 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(13 : ℤ) - 3*s^4 :=
  ⟨1, 5, 19, by norm_num⟩
private theorem exists_14 (ho : Odd 14) (h8 : 14 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(14 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) (h8 : 15 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(15 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_16 (ho : Odd 16) (h8 : 16 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(16 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) (h8 : 17 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(17 : ℤ) - 3*s^4 :=
  ⟨0, 5, 26, by norm_num⟩
private theorem exists_18 (ho : Odd 18) (h8 : 18 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(18 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) (h8 : 19 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(19 : ℤ) - 3*s^4 :=
  ⟨2, 5, 28, by norm_num⟩
private theorem exists_20 (ho : Odd 20) (h8 : 20 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(20 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) (h8 : 21 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(21 : ℤ) - 3*s^4 :=
  ⟨1, 7, 19, by norm_num⟩
private theorem exists_22 (ho : Odd 22) (h8 : 22 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(22 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) (h8 : 23 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(23 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_24 (ho : Odd 24) (h8 : 24 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(24 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) (h8 : 25 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(25 : ℤ) - 3*s^4 :=
  ⟨0, 7, 26, by norm_num⟩
private theorem exists_26 (ho : Odd 26) (h8 : 26 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(26 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) (h8 : 27 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(27 : ℤ) - 3*s^4 :=
  ⟨0, 9, 0, by norm_num⟩
private theorem exists_28 (ho : Odd 28) (h8 : 28 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(28 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) (h8 : 29 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(29 : ℤ) - 3*s^4 :=
  ⟨1, 3, 45, by norm_num⟩
private theorem exists_30 (ho : Odd 30) (h8 : 30 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(30 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) (h8 : 31 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(31 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_32 (ho : Odd 32) (h8 : 32 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(32 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) (h8 : 33 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(33 : ℤ) - 3*s^4 :=
  ⟨2, 1, 50, by norm_num⟩
private theorem exists_34 (ho : Odd 34) (h8 : 34 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(34 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) (h8 : 35 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(35 : ℤ) - 3*s^4 :=
  ⟨0, 1, 52, by norm_num⟩
private theorem exists_36 (ho : Odd 36) (h8 : 36 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(36 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) (h8 : 37 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(37 : ℤ) - 3*s^4 :=
  ⟨3, 7, 37, by norm_num⟩
private theorem exists_38 (ho : Odd 38) (h8 : 38 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(38 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) (h8 : 39 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(39 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_40 (ho : Odd 40) (h8 : 40 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(40 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) (h8 : 41 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(41 : ℤ) - 3*s^4 :=
  ⟨1, 9, 33, by norm_num⟩
private theorem exists_42 (ho : Odd 42) (h8 : 42 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(42 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) (h8 : 43 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(43 : ℤ) - 3*s^4 :=
  ⟨0, 5, 52, by norm_num⟩
private theorem exists_44 (ho : Odd 44) (h8 : 44 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(44 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) (h8 : 45 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(45 : ℤ) - 3*s^4 :=
  ⟨1, 1, 59, by norm_num⟩
private theorem exists_46 (ho : Odd 46) (h8 : 46 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(46 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) (h8 : 47 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(47 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_48 (ho : Odd 48) (h8 : 48 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(48 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) (h8 : 49 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(49 : ℤ) - 3*s^4 :=
  ⟨0, 11, 26, by norm_num⟩
private theorem exists_50 (ho : Odd 50) (h8 : 50 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(50 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) (h8 : 51 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(51 : ℤ) - 3*s^4 :=
  ⟨0, 7, 52, by norm_num⟩
private theorem exists_52 (ho : Odd 52) (h8 : 52 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(52 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) (h8 : 53 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(53 : ℤ) - 3*s^4 :=
  ⟨1, 5, 59, by norm_num⟩
private theorem exists_54 (ho : Odd 54) (h8 : 54 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(54 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) (h8 : 55 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(55 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_56 (ho : Odd 56) (h8 : 56 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(56 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) (h8 : 57 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(57 : ℤ) - 3*s^4 :=
  ⟨1, 13, 7, by norm_num⟩
private theorem exists_58 (ho : Odd 58) (h8 : 58 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(58 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) (h8 : 59 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(59 : ℤ) - 3*s^4 :=
  ⟨4, 3, 60, by norm_num⟩
private theorem exists_60 (ho : Odd 60) (h8 : 60 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(60 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) (h8 : 61 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(61 : ℤ) - 3*s^4 :=
  ⟨1, 7, 59, by norm_num⟩
private theorem exists_62 (ho : Odd 62) (h8 : 62 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(62 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) (h8 : 63 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(63 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_64 (ho : Odd 64) (h8 : 64 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(64 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) (h8 : 65 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(65 : ℤ) - 3*s^4 :=
  ⟨0, 13, 26, by norm_num⟩
private theorem exists_66 (ho : Odd 66) (h8 : 66 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(66 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) (h8 : 67 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(67 : ℤ) - 3*s^4 :=
  ⟨2, 13, 28, by norm_num⟩
private theorem exists_68 (ho : Odd 68) (h8 : 68 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(68 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) (h8 : 69 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(69 : ℤ) - 3*s^4 :=
  ⟨3, 5, 67, by norm_num⟩
private theorem exists_70 (ho : Odd 70) (h8 : 70 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(70 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) (h8 : 71 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(71 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_72 (ho : Odd 72) (h8 : 72 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(72 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) (h8 : 73 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(73 : ℤ) - 3*s^4 :=
  ⟨1, 5, 71, by norm_num⟩
private theorem exists_74 (ho : Odd 74) (h8 : 74 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(74 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) (h8 : 75 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(75 : ℤ) - 3*s^4 :=
  ⟨0, 11, 52, by norm_num⟩
private theorem exists_76 (ho : Odd 76) (h8 : 76 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(76 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) (h8 : 77 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(77 : ℤ) - 3*s^4 :=
  ⟨3, 7, 67, by norm_num⟩
private theorem exists_78 (ho : Odd 78) (h8 : 78 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(78 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) (h8 : 79 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(79 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_80 (ho : Odd 80) (h8 : 80 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(80 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) (h8 : 81 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(81 : ℤ) - 3*s^4 :=
  ⟨0, 3, 78, by norm_num⟩
private theorem exists_82 (ho : Odd 82) (h8 : 82 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(82 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) (h8 : 83 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(83 : ℤ) - 3*s^4 :=
  ⟨2, 1, 80, by norm_num⟩
private theorem exists_84 (ho : Odd 84) (h8 : 84 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(84 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) (h8 : 85 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(85 : ℤ) - 3*s^4 :=
  ⟨1, 11, 59, by norm_num⟩
private theorem exists_86 (ho : Odd 86) (h8 : 86 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(86 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) (h8 : 87 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(87 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_88 (ho : Odd 88) (h8 : 88 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(88 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) (h8 : 89 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(89 : ℤ) - 3*s^4 :=
  ⟨1, 15, 33, by norm_num⟩
private theorem exists_90 (ho : Odd 90) (h8 : 90 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(90 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) (h8 : 91 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(91 : ℤ) - 3*s^4 :=
  ⟨0, 13, 52, by norm_num⟩
private theorem exists_92 (ho : Odd 92) (h8 : 92 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(92 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) (h8 : 93 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(93 : ℤ) - 3*s^4 :=
  ⟨1, 1, 85, by norm_num⟩
private theorem exists_94 (ho : Odd 94) (h8 : 94 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(94 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) (h8 : 95 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(95 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_96 (ho : Odd 96) (h8 : 96 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(96 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) (h8 : 97 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(97 : ℤ) - 3*s^4 :=
  ⟨1, 17, 7, by norm_num⟩
private theorem exists_98 (ho : Odd 98) (h8 : 98 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(98 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) (h8 : 99 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(99 : ℤ) - 3*s^4 :=
  ⟨2, 7, 80, by norm_num⟩
private theorem exists_100 (ho : Odd 100) (h8 : 100 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(100 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) (h8 : 101 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(101 : ℤ) - 3*s^4 :=
  ⟨1, 5, 85, by norm_num⟩
private theorem exists_102 (ho : Odd 102) (h8 : 102 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(102 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) (h8 : 103 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(103 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_104 (ho : Odd 104) (h8 : 104 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(104 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) (h8 : 105 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(105 : ℤ) - 3*s^4 :=
  ⟨0, 9, 78, by norm_num⟩
private theorem exists_106 (ho : Odd 106) (h8 : 106 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(106 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) (h8 : 107 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(107 : ℤ) - 3*s^4 :=
  ⟨2, 17, 28, by norm_num⟩
private theorem exists_108 (ho : Odd 108) (h8 : 108 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(108 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) (h8 : 109 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(109 : ℤ) - 3*s^4 :=
  ⟨1, 7, 85, by norm_num⟩
private theorem exists_110 (ho : Odd 110) (h8 : 110 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(110 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) (h8 : 111 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(111 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_112 (ho : Odd 112) (h8 : 112 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(112 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) (h8 : 113 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(113 : ℤ) - 3*s^4 :=
  ⟨2, 15, 54, by norm_num⟩
private theorem exists_114 (ho : Odd 114) (h8 : 114 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(114 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) (h8 : 115 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(115 : ℤ) - 3*s^4 :=
  ⟨2, 11, 76, by norm_num⟩
private theorem exists_116 (ho : Odd 116) (h8 : 116 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(116 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) (h8 : 117 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(117 : ℤ) - 3*s^4 :=
  ⟨3, 3, 93, by norm_num⟩
private theorem exists_118 (ho : Odd 118) (h8 : 118 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(118 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) (h8 : 119 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(119 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_120 (ho : Odd 120) (h8 : 120 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(120 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) (h8 : 121 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(121 : ℤ) - 3*s^4 :=
  ⟨1, 1, 97, by norm_num⟩
private theorem exists_122 (ho : Odd 122) (h8 : 122 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(122 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) (h8 : 123 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(123 : ℤ) - 3*s^4 :=
  ⟨2, 11, 80, by norm_num⟩
private theorem exists_124 (ho : Odd 124) (h8 : 124 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(124 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) (h8 : 125 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(125 : ℤ) - 3*s^4 :=
  ⟨1, 19, 19, by norm_num⟩
private theorem exists_126 (ho : Odd 126) (h8 : 126 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(126 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) (h8 : 127 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(127 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_128 (ho : Odd 128) (h8 : 128 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(128 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) (h8 : 129 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(129 : ℤ) - 3*s^4 :=
  ⟨0, 19, 26, by norm_num⟩
private theorem exists_130 (ho : Odd 130) (h8 : 130 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(130 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) (h8 : 131 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(131 : ℤ) - 3*s^4 :=
  ⟨0, 17, 52, by norm_num⟩
private theorem exists_132 (ho : Odd 132) (h8 : 132 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(132 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) (h8 : 133 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(133 : ℤ) - 3*s^4 :=
  ⟨1, 11, 85, by norm_num⟩
private theorem exists_134 (ho : Odd 134) (h8 : 134 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(134 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) (h8 : 135 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(135 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_136 (ho : Odd 136) (h8 : 136 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(136 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) (h8 : 137 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(137 : ℤ) - 3*s^4 :=
  ⟨1, 7, 97, by norm_num⟩
private theorem exists_138 (ho : Odd 138) (h8 : 138 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(138 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) (h8 : 139 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(139 : ℤ) - 3*s^4 :=
  ⟨0, 1, 104, by norm_num⟩
private theorem exists_140 (ho : Odd 140) (h8 : 140 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(140 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) (h8 : 141 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(141 : ℤ) - 3*s^4 :=
  ⟨1, 17, 59, by norm_num⟩
private theorem exists_142 (ho : Odd 142) (h8 : 142 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(142 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) (h8 : 143 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(143 : ℤ) - 3*s^4 :=
  absurd rfl h8
private theorem exists_144 (ho : Odd 144) (h8 : 144 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(144 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) (h8 : 145 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(145 : ℤ) - 3*s^4 :=
  ⟨2, 1, 106, by norm_num⟩
private theorem exists_146 (ho : Odd 146) (h8 : 146 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(146 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) (h8 : 147 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(147 : ℤ) - 3*s^4 :=
  ⟨0, 5, 104, by norm_num⟩
private theorem exists_148 (ho : Odd 148) (h8 : 148 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(148 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) (h8 : 149 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(149 : ℤ) - 3*s^4 :=
  ⟨1, 13, 85, by norm_num⟩
private theorem exists_150 (ho : Odd 150) (h8 : 150 % 8 ≠ 7) : ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(150 : ℤ) - 3*s^4 :=
  absurd ho (by decide)
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_0 ho h8
  · exact exists_1 ho h8
  · exact exists_2 ho h8
  · exact exists_3 ho h8
  · exact exists_4 ho h8
  · exact exists_5 ho h8
  · exact exists_6 ho h8
  · exact exists_7 ho h8
  · exact exists_8 ho h8
  · exact exists_9 ho h8
  · exact exists_10 ho h8
  · exact exists_11 ho h8
  · exact exists_12 ho h8
  · exact exists_13 ho h8
  · exact exists_14 ho h8
  · exact exists_15 ho h8
  · exact exists_16 ho h8
  · exact exists_17 ho h8
  · exact exists_18 ho h8
  · exact exists_19 ho h8
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_20 ho h8
  · exact exists_21 ho h8
  · exact exists_22 ho h8
  · exact exists_23 ho h8
  · exact exists_24 ho h8
  · exact exists_25 ho h8
  · exact exists_26 ho h8
  · exact exists_27 ho h8
  · exact exists_28 ho h8
  · exact exists_29 ho h8
  · exact exists_30 ho h8
  · exact exists_31 ho h8
  · exact exists_32 ho h8
  · exact exists_33 ho h8
  · exact exists_34 ho h8
  · exact exists_35 ho h8
  · exact exists_36 ho h8
  · exact exists_37 ho h8
  · exact exists_38 ho h8
  · exact exists_39 ho h8
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_40 ho h8
  · exact exists_41 ho h8
  · exact exists_42 ho h8
  · exact exists_43 ho h8
  · exact exists_44 ho h8
  · exact exists_45 ho h8
  · exact exists_46 ho h8
  · exact exists_47 ho h8
  · exact exists_48 ho h8
  · exact exists_49 ho h8
  · exact exists_50 ho h8
  · exact exists_51 ho h8
  · exact exists_52 ho h8
  · exact exists_53 ho h8
  · exact exists_54 ho h8
  · exact exists_55 ho h8
  · exact exists_56 ho h8
  · exact exists_57 ho h8
  · exact exists_58 ho h8
  · exact exists_59 ho h8
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_60 ho h8
  · exact exists_61 ho h8
  · exact exists_62 ho h8
  · exact exists_63 ho h8
  · exact exists_64 ho h8
  · exact exists_65 ho h8
  · exact exists_66 ho h8
  · exact exists_67 ho h8
  · exact exists_68 ho h8
  · exact exists_69 ho h8
  · exact exists_70 ho h8
  · exact exists_71 ho h8
  · exact exists_72 ho h8
  · exact exists_73 ho h8
  · exact exists_74 ho h8
  · exact exists_75 ho h8
  · exact exists_76 ho h8
  · exact exists_77 ho h8
  · exact exists_78 ho h8
  · exact exists_79 ho h8
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_80 ho h8
  · exact exists_81 ho h8
  · exact exists_82 ho h8
  · exact exists_83 ho h8
  · exact exists_84 ho h8
  · exact exists_85 ho h8
  · exact exists_86 ho h8
  · exact exists_87 ho h8
  · exact exists_88 ho h8
  · exact exists_89 ho h8
  · exact exists_90 ho h8
  · exact exists_91 ho h8
  · exact exists_92 ho h8
  · exact exists_93 ho h8
  · exact exists_94 ho h8
  · exact exists_95 ho h8
  · exact exists_96 ho h8
  · exact exists_97 ho h8
  · exact exists_98 ho h8
  · exact exists_99 ho h8
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_100 ho h8
  · exact exists_101 ho h8
  · exact exists_102 ho h8
  · exact exists_103 ho h8
  · exact exists_104 ho h8
  · exact exists_105 ho h8
  · exact exists_106 ho h8
  · exact exists_107 ho h8
  · exact exists_108 ho h8
  · exact exists_109 ho h8
  · exact exists_110 ho h8
  · exact exists_111 ho h8
  · exact exists_112 ho h8
  · exact exists_113 ho h8
  · exact exists_114 ho h8
  · exact exists_115 ho h8
  · exact exists_116 ho h8
  · exact exists_117 ho h8
  · exact exists_118 ho h8
  · exact exists_119 ho h8
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_120 ho h8
  · exact exists_121 ho h8
  · exact exists_122 ho h8
  · exact exists_123 ho h8
  · exact exists_124 ho h8
  · exact exists_125 ho h8
  · exact exists_126 ho h8
  · exact exists_127 ho h8
  · exact exists_128 ho h8
  · exact exists_129 ho h8
  · exact exists_130 ho h8
  · exact exists_131 ho h8
  · exact exists_132 ho h8
  · exact exists_133 ho h8
  · exact exists_134 ho h8
  · exact exists_135 ho h8
  · exact exists_136 ho h8
  · exact exists_137 ho h8
  · exact exists_138 ho h8
  · exact exists_139 ho h8
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  interval_cases n
  · exact exists_140 ho h8
  · exact exists_141 ho h8
  · exact exists_142 ho h8
  · exact exists_143 ho h8
  · exact exists_144 ho h8
  · exact exists_145 ho h8
  · exact exists_146 ho h8
  · exact exists_147 ho h8
  · exact exists_148 ho h8
  · exact exists_149 ho h8
  · exact exists_150 ho h8

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (ho : Odd n) (h8 : n % 8 ≠ 7) :
    ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) ho h8
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) ho h8
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) ho h8
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) ho h8
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) ho h8
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) ho h8
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) ho h8
  exact exists_block_140_150 n h140 hN ho h8

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Odd n → n % 8 ≠ 7 → ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → Odd n → n % 8 ≠ 7 → ∃ s V W : ℤ, 26*V^2 + W^2 = 78*(n : ℤ) - 3*s^4

theorem H1_holds : H1 := by
  intro n hN ho h8
  exact exists_of_range n (Nat.zero_le n) hN ho h8

theorem main : H1 → H2 → OMA.R_oeis_a283269_R2.H4 := by
  intro h1 h2 n ho h8
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h ho h8
  · exact h1 n h ho h8

end OMA.R_oeis_a283269_R2_H4_R1
