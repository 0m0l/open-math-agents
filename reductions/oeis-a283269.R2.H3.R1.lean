import OMAReductions.R_oeis_a283269_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H3 of oeis-a283269.R2; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a283269_R2_H3_R1

private theorem exists_0 (hc : 0 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(0 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 1, by norm_num⟩
private theorem exists_1 (hc : 1 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(1 : ℤ)+1) - 2*s^4 :=
  ⟨1, 2, 8, by norm_num⟩
private theorem exists_2 (hc : 2 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(2 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 6, by norm_num⟩
private theorem exists_3 (hc : 3 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(3 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 13, by norm_num⟩
private theorem exists_4 (hc : 4 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(4 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 15, by norm_num⟩
private theorem exists_5 (hc : 5 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(5 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 15, by norm_num⟩
private theorem exists_6 (hc : 6 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(6 : ℤ)+1) - 2*s^4 :=
  ⟨3, 13, 9, by norm_num⟩
private theorem exists_7 (hc : 7 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(7 : ℤ)+1) - 2*s^4 :=
  ⟨1, 2, 20, by norm_num⟩
private theorem exists_8 (hc : 8 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(8 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 15, by norm_num⟩
private theorem exists_9 (hc : 9 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(9 : ℤ)+1) - 2*s^4 :=
  ⟨1, 18, 8, by norm_num⟩
private theorem exists_10 (hc : 10 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(10 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 22, by norm_num⟩
private theorem exists_11 (hc : 11 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(11 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 15, by norm_num⟩
private theorem exists_12 (hc : 12 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(12 : ℤ)+1) - 2*s^4 :=
  ⟨1, 12, 22, by norm_num⟩
private theorem exists_13 (hc : 13 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(13 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 27, by norm_num⟩
private theorem exists_14 (hc : 14 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(14 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 27, by norm_num⟩
private theorem exists_15 (hc : 15 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(15 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 29, by norm_num⟩
private theorem exists_16 (hc : 16 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(16 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 29, by norm_num⟩
private theorem exists_17 (hc : 17 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(17 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 27, by norm_num⟩
private theorem exists_18 (hc : 18 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(18 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 1, by norm_num⟩
private theorem exists_19 (hc : 19 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(19 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 29, by norm_num⟩
private theorem exists_20 (hc : 20 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(20 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 27, by norm_num⟩
private theorem exists_21 (hc : 21 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(21 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 13, by norm_num⟩
private theorem exists_22 (hc : 22 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(22 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 34, by norm_num⟩
private theorem exists_23 (hc : 23 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(23 : ℤ)+1) - 2*s^4 :=
  ⟨1, 2, 36, by norm_num⟩
private theorem exists_24 (hc : 24 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(24 : ℤ)+1) - 2*s^4 :=
  ⟨1, 12, 34, by norm_num⟩
private theorem exists_25 (hc : 25 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(25 : ℤ)+1) - 2*s^4 :=
  ⟨3, 3, 37, by norm_num⟩
private theorem exists_26 (hc : 26 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(26 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 27, by norm_num⟩
private theorem exists_27 (hc : 27 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(27 : ℤ)+1) - 2*s^4 :=
  ⟨1, 33, 1, by norm_num⟩
private theorem exists_28 (hc : 28 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(28 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 29, by norm_num⟩
private theorem exists_29 (hc : 29 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(29 : ℤ)+1) - 2*s^4 :=
  ⟨3, 2, 40, by norm_num⟩
private theorem exists_30 (hc : 30 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(30 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 41, by norm_num⟩
private theorem exists_31 (hc : 31 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(31 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 41, by norm_num⟩
private theorem exists_32 (hc : 32 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(32 : ℤ)+1) - 2*s^4 :=
  ⟨3, 17, 37, by norm_num⟩
private theorem exists_33 (hc : 33 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(33 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 43, by norm_num⟩
private theorem exists_34 (hc : 34 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(34 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 43, by norm_num⟩
private theorem exists_35 (hc : 35 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(35 : ℤ)+1) - 2*s^4 :=
  ⟨1, 22, 36, by norm_num⟩
private theorem exists_36 (hc : 36 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(36 : ℤ)+1) - 2*s^4 :=
  ⟨3, 28, 30, by norm_num⟩
private theorem exists_37 (hc : 37 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(37 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 43, by norm_num⟩
private theorem exists_38 (hc : 38 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(38 : ℤ)+1) - 2*s^4 :=
  ⟨1, 37, 15, by norm_num⟩
private theorem exists_39 (hc : 39 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(39 : ℤ)+1) - 2*s^4 :=
  ⟨3, 38, 12, by norm_num⟩
private theorem exists_40 (hc : 40 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(40 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 43, by norm_num⟩
private theorem exists_41 (hc : 41 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(41 : ℤ)+1) - 2*s^4 :=
  ⟨1, 2, 48, by norm_num⟩
private theorem exists_42 (hc : 42 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(42 : ℤ)+1) - 2*s^4 :=
  ⟨1, 33, 29, by norm_num⟩
private theorem exists_43 (hc : 43 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(43 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 41, by norm_num⟩
private theorem exists_44 (hc : 44 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(44 : ℤ)+1) - 2*s^4 :=
  ⟨3, 13, 47, by norm_num⟩
private theorem exists_45 (hc : 45 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(45 : ℤ)+1) - 2*s^4 :=
  ⟨1, 42, 8, by norm_num⟩
private theorem exists_46 (hc : 46 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(46 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 50, by norm_num⟩
private theorem exists_47 (hc : 47 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(47 : ℤ)+1) - 2*s^4 :=
  ⟨1, 37, 27, by norm_num⟩
private theorem exists_48 (hc : 48 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(48 : ℤ)+1) - 2*s^4 :=
  ⟨1, 12, 50, by norm_num⟩
private theorem exists_49 (hc : 49 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(49 : ℤ)+1) - 2*s^4 :=
  ⟨1, 18, 48, by norm_num⟩
private theorem exists_50 (hc : 50 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(50 : ℤ)+1) - 2*s^4 :=
  ⟨1, 43, 15, by norm_num⟩
private theorem exists_51 (hc : 51 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(51 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 43, by norm_num⟩
private theorem exists_52 (hc : 52 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(52 : ℤ)+1) - 2*s^4 :=
  ⟨3, 33, 37, by norm_num⟩
private theorem exists_53 (hc : 53 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(53 : ℤ)+1) - 2*s^4 :=
  ⟨1, 22, 48, by norm_num⟩
private theorem exists_54 (hc : 54 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(54 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 55, by norm_num⟩
private theorem exists_55 (hc : 55 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(55 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 55, by norm_num⟩
private theorem exists_56 (hc : 56 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(56 : ℤ)+1) - 2*s^4 :=
  ⟨3, 12, 54, by norm_num⟩
private theorem exists_57 (hc : 57 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(57 : ℤ)+1) - 2*s^4 :=
  ⟨1, 33, 41, by norm_num⟩
private theorem exists_58 (hc : 58 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(58 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 57, by norm_num⟩
private theorem exists_59 (hc : 59 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(59 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 57, by norm_num⟩
private theorem exists_60 (hc : 60 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(60 : ℤ)+1) - 2*s^4 :=
  ⟨1, 33, 43, by norm_num⟩
private theorem exists_61 (hc : 61 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(61 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 55, by norm_num⟩
private theorem exists_62 (hc : 62 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(62 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 57, by norm_num⟩
private theorem exists_63 (hc : 63 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(63 : ℤ)+1) - 2*s^4 :=
  absurd rfl hc
private theorem exists_64 (hc : 64 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(64 : ℤ)+1) - 2*s^4 :=
  ⟨1, 28, 50, by norm_num⟩
private theorem exists_65 (hc : 65 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(65 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 57, by norm_num⟩
private theorem exists_66 (hc : 66 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(66 : ℤ)+1) - 2*s^4 :=
  ⟨1, 48, 22, by norm_num⟩
private theorem exists_67 (hc : 67 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(67 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 55, by norm_num⟩
private theorem exists_68 (hc : 68 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(68 : ℤ)+1) - 2*s^4 :=
  ⟨1, 47, 27, by norm_num⟩
private theorem exists_69 (hc : 69 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(69 : ℤ)+1) - 2*s^4 :=
  ⟨9, 22, 24, by norm_num⟩
private theorem exists_70 (hc : 70 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(70 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 62, by norm_num⟩
private theorem exists_71 (hc : 71 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(71 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 57, by norm_num⟩
private theorem exists_72 (hc : 72 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(72 : ℤ)+1) - 2*s^4 :=
  ⟨1, 12, 62, by norm_num⟩
private theorem exists_73 (hc : 73 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(73 : ℤ)+1) - 2*s^4 :=
  ⟨1, 2, 64, by norm_num⟩
private theorem exists_74 (hc : 74 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(74 : ℤ)+1) - 2*s^4 :=
  ⟨1, 53, 15, by norm_num⟩
private theorem exists_75 (hc : 75 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(75 : ℤ)+1) - 2*s^4 :=
  ⟨3, 47, 33, by norm_num⟩
private theorem exists_76 (hc : 76 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(76 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 57, by norm_num⟩
private theorem exists_77 (hc : 77 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(77 : ℤ)+1) - 2*s^4 :=
  ⟨1, 38, 48, by norm_num⟩
private theorem exists_78 (hc : 78 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(78 : ℤ)+1) - 2*s^4 :=
  ⟨1, 48, 34, by norm_num⟩
private theorem exists_79 (hc : 79 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(79 : ℤ)+1) - 2*s^4 :=
  ⟨1, 43, 43, by norm_num⟩
private theorem exists_80 (hc : 80 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(80 : ℤ)+1) - 2*s^4 :=
  ⟨3, 13, 65, by norm_num⟩
private theorem exists_81 (hc : 81 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(81 : ℤ)+1) - 2*s^4 :=
  ⟨1, 18, 64, by norm_num⟩
private theorem exists_82 (hc : 82 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(82 : ℤ)+1) - 2*s^4 :=
  ⟨3, 57, 5, by norm_num⟩
private theorem exists_83 (hc : 83 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(83 : ℤ)+1) - 2*s^4 :=
  ⟨1, 53, 27, by norm_num⟩
private theorem exists_84 (hc : 84 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(84 : ℤ)+1) - 2*s^4 :=
  ⟨1, 57, 13, by norm_num⟩
private theorem exists_85 (hc : 85 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(85 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 69, by norm_num⟩
private theorem exists_86 (hc : 86 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(86 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 69, by norm_num⟩
private theorem exists_87 (hc : 87 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(87 : ℤ)+1) - 2*s^4 :=
  ⟨3, 58, 12, by norm_num⟩
private theorem exists_88 (hc : 88 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(88 : ℤ)+1) - 2*s^4 :=
  ⟨1, 28, 62, by norm_num⟩
private theorem exists_89 (hc : 89 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(89 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 69, by norm_num⟩
private theorem exists_90 (hc : 90 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(90 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 71, by norm_num⟩
private theorem exists_91 (hc : 91 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(91 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 71, by norm_num⟩
private theorem exists_92 (hc : 92 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(92 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 69, by norm_num⟩
private theorem exists_93 (hc : 93 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(93 : ℤ)+1) - 2*s^4 :=
  ⟨3, 2, 72, by norm_num⟩
private theorem exists_94 (hc : 94 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(94 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 71, by norm_num⟩
private theorem exists_95 (hc : 95 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(95 : ℤ)+1) - 2*s^4 :=
  ⟨3, 22, 68, by norm_num⟩
private theorem exists_96 (hc : 96 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(96 : ℤ)+1) - 2*s^4 :=
  ⟨1, 57, 29, by norm_num⟩
private theorem exists_97 (hc : 97 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(97 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 71, by norm_num⟩
private theorem exists_98 (hc : 98 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(98 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 69, by norm_num⟩
private theorem exists_99 (hc : 99 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(99 : ℤ)+1) - 2*s^4 :=
  ⟨1, 63, 1, by norm_num⟩
private theorem exists_100 (hc : 100 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(100 : ℤ)+1) - 2*s^4 :=
  ⟨1, 43, 55, by norm_num⟩
private theorem exists_101 (hc : 101 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(101 : ℤ)+1) - 2*s^4 :=
  ⟨3, 3, 75, by norm_num⟩
private theorem exists_102 (hc : 102 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(102 : ℤ)+1) - 2*s^4 :=
  ⟨1, 48, 50, by norm_num⟩
private theorem exists_103 (hc : 103 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(103 : ℤ)+1) - 2*s^4 :=
  ⟨1, 2, 76, by norm_num⟩
private theorem exists_104 (hc : 104 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(104 : ℤ)+1) - 2*s^4 :=
  ⟨1, 43, 57, by norm_num⟩
private theorem exists_105 (hc : 105 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(105 : ℤ)+1) - 2*s^4 :=
  ⟨3, 13, 75, by norm_num⟩
private theorem exists_106 (hc : 106 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(106 : ℤ)+1) - 2*s^4 :=
  ⟨3, 57, 37, by norm_num⟩
private theorem exists_107 (hc : 107 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(107 : ℤ)+1) - 2*s^4 :=
  ⟨1, 58, 36, by norm_num⟩
private theorem exists_108 (hc : 108 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(108 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 71, by norm_num⟩
private theorem exists_109 (hc : 109 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(109 : ℤ)+1) - 2*s^4 :=
  ⟨1, 38, 64, by norm_num⟩
private theorem exists_110 (hc : 110 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(110 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 78, by norm_num⟩
private theorem exists_111 (hc : 111 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(111 : ℤ)+1) - 2*s^4 :=
  ⟨1, 18, 76, by norm_num⟩
private theorem exists_112 (hc : 112 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(112 : ℤ)+1) - 2*s^4 :=
  ⟨1, 12, 78, by norm_num⟩
private theorem exists_113 (hc : 113 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(113 : ℤ)+1) - 2*s^4 :=
  ⟨1, 47, 57, by norm_num⟩
private theorem exists_114 (hc : 114 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(114 : ℤ)+1) - 2*s^4 :=
  ⟨1, 57, 43, by norm_num⟩
private theorem exists_115 (hc : 115 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(115 : ℤ)+1) - 2*s^4 :=
  ⟨1, 22, 76, by norm_num⟩
private theorem exists_116 (hc : 116 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(116 : ℤ)+1) - 2*s^4 :=
  ⟨1, 67, 15, by norm_num⟩
private theorem exists_117 (hc : 117 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(117 : ℤ)+1) - 2*s^4 :=
  ⟨1, 33, 71, by norm_num⟩
private theorem exists_118 (hc : 118 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(118 : ℤ)+1) - 2*s^4 :=
  ⟨3, 48, 58, by norm_num⟩
private theorem exists_119 (hc : 119 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(119 : ℤ)+1) - 2*s^4 :=
  ⟨1, 37, 69, by norm_num⟩
private theorem exists_120 (hc : 120 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(120 : ℤ)+1) - 2*s^4 :=
  ⟨3, 52, 54, by norm_num⟩
private theorem exists_121 (hc : 121 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(121 : ℤ)+1) - 2*s^4 :=
  ⟨3, 57, 47, by norm_num⟩
private theorem exists_122 (hc : 122 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(122 : ℤ)+1) - 2*s^4 :=
  ⟨3, 8, 82, by norm_num⟩
private theorem exists_123 (hc : 123 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(123 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 83, by norm_num⟩
private theorem exists_124 (hc : 124 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(124 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 83, by norm_num⟩
private theorem exists_125 (hc : 125 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(125 : ℤ)+1) - 2*s^4 :=
  ⟨1, 58, 48, by norm_num⟩
private theorem exists_126 (hc : 126 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(126 : ℤ)+1) - 2*s^4 :=
  ⟨1, 48, 62, by norm_num⟩
private theorem exists_127 (hc : 127 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(127 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 83, by norm_num⟩
private theorem exists_128 (hc : 128 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(128 : ℤ)+1) - 2*s^4 :=
  ⟨1, 28, 78, by norm_num⟩
private theorem exists_129 (hc : 129 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(129 : ℤ)+1) - 2*s^4 :=
  ⟨1, 3, 85, by norm_num⟩
private theorem exists_130 (hc : 130 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(130 : ℤ)+1) - 2*s^4 :=
  ⟨1, 7, 85, by norm_num⟩
private theorem exists_131 (hc : 131 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(131 : ℤ)+1) - 2*s^4 :=
  ⟨1, 43, 69, by norm_num⟩
private theorem exists_132 (hc : 132 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(132 : ℤ)+1) - 2*s^4 :=
  ⟨1, 63, 43, by norm_num⟩
private theorem exists_133 (hc : 133 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(133 : ℤ)+1) - 2*s^4 :=
  ⟨1, 13, 85, by norm_num⟩
private theorem exists_134 (hc : 134 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(134 : ℤ)+1) - 2*s^4 :=
  ⟨1, 32, 78, by norm_num⟩
private theorem exists_135 (hc : 135 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(135 : ℤ)+1) - 2*s^4 :=
  ⟨1, 57, 55, by norm_num⟩
private theorem exists_136 (hc : 136 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(136 : ℤ)+1) - 2*s^4 :=
  ⟨1, 17, 85, by norm_num⟩
private theorem exists_137 (hc : 137 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(137 : ℤ)+1) - 2*s^4 :=
  ⟨1, 62, 48, by norm_num⟩
private theorem exists_138 (hc : 138 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(138 : ℤ)+1) - 2*s^4 :=
  ⟨1, 72, 22, by norm_num⟩
private theorem exists_139 (hc : 139 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(139 : ℤ)+1) - 2*s^4 :=
  ⟨1, 38, 76, by norm_num⟩
private theorem exists_140 (hc : 140 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(140 : ℤ)+1) - 2*s^4 :=
  ⟨1, 47, 69, by norm_num⟩
private theorem exists_141 (hc : 141 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(141 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 83, by norm_num⟩
private theorem exists_142 (hc : 142 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(142 : ℤ)+1) - 2*s^4 :=
  ⟨1, 23, 85, by norm_num⟩
private theorem exists_143 (hc : 143 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(143 : ℤ)+1) - 2*s^4 :=
  ⟨3, 7, 89, by norm_num⟩
private theorem exists_144 (hc : 144 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(144 : ℤ)+1) - 2*s^4 :=
  ⟨9, 28, 66, by norm_num⟩
private theorem exists_145 (hc : 145 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(145 : ℤ)+1) - 2*s^4 :=
  ⟨1, 47, 71, by norm_num⟩
private theorem exists_146 (hc : 146 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(146 : ℤ)+1) - 2*s^4 :=
  ⟨1, 8, 90, by norm_num⟩
private theorem exists_147 (hc : 147 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(147 : ℤ)+1) - 2*s^4 :=
  ⟨1, 27, 85, by norm_num⟩
private theorem exists_148 (hc : 148 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(148 : ℤ)+1) - 2*s^4 :=
  ⟨1, 12, 90, by norm_num⟩
private theorem exists_149 (hc : 149 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(149 : ℤ)+1) - 2*s^4 :=
  ⟨3, 17, 89, by norm_num⟩
private theorem exists_150 (hc : 150 ≠ 63) : ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(150 : ℤ)+1) - 2*s^4 :=
  ⟨1, 33, 83, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_0 hc
  · exact exists_1 hc
  · exact exists_2 hc
  · exact exists_3 hc
  · exact exists_4 hc
  · exact exists_5 hc
  · exact exists_6 hc
  · exact exists_7 hc
  · exact exists_8 hc
  · exact exists_9 hc
  · exact exists_10 hc
  · exact exists_11 hc
  · exact exists_12 hc
  · exact exists_13 hc
  · exact exists_14 hc
  · exact exists_15 hc
  · exact exists_16 hc
  · exact exists_17 hc
  · exact exists_18 hc
  · exact exists_19 hc
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_20 hc
  · exact exists_21 hc
  · exact exists_22 hc
  · exact exists_23 hc
  · exact exists_24 hc
  · exact exists_25 hc
  · exact exists_26 hc
  · exact exists_27 hc
  · exact exists_28 hc
  · exact exists_29 hc
  · exact exists_30 hc
  · exact exists_31 hc
  · exact exists_32 hc
  · exact exists_33 hc
  · exact exists_34 hc
  · exact exists_35 hc
  · exact exists_36 hc
  · exact exists_37 hc
  · exact exists_38 hc
  · exact exists_39 hc
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_40 hc
  · exact exists_41 hc
  · exact exists_42 hc
  · exact exists_43 hc
  · exact exists_44 hc
  · exact exists_45 hc
  · exact exists_46 hc
  · exact exists_47 hc
  · exact exists_48 hc
  · exact exists_49 hc
  · exact exists_50 hc
  · exact exists_51 hc
  · exact exists_52 hc
  · exact exists_53 hc
  · exact exists_54 hc
  · exact exists_55 hc
  · exact exists_56 hc
  · exact exists_57 hc
  · exact exists_58 hc
  · exact exists_59 hc
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_60 hc
  · exact exists_61 hc
  · exact exists_62 hc
  · exact exists_63 hc
  · exact exists_64 hc
  · exact exists_65 hc
  · exact exists_66 hc
  · exact exists_67 hc
  · exact exists_68 hc
  · exact exists_69 hc
  · exact exists_70 hc
  · exact exists_71 hc
  · exact exists_72 hc
  · exact exists_73 hc
  · exact exists_74 hc
  · exact exists_75 hc
  · exact exists_76 hc
  · exact exists_77 hc
  · exact exists_78 hc
  · exact exists_79 hc
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_80 hc
  · exact exists_81 hc
  · exact exists_82 hc
  · exact exists_83 hc
  · exact exists_84 hc
  · exact exists_85 hc
  · exact exists_86 hc
  · exact exists_87 hc
  · exact exists_88 hc
  · exact exists_89 hc
  · exact exists_90 hc
  · exact exists_91 hc
  · exact exists_92 hc
  · exact exists_93 hc
  · exact exists_94 hc
  · exact exists_95 hc
  · exact exists_96 hc
  · exact exists_97 hc
  · exact exists_98 hc
  · exact exists_99 hc
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_100 hc
  · exact exists_101 hc
  · exact exists_102 hc
  · exact exists_103 hc
  · exact exists_104 hc
  · exact exists_105 hc
  · exact exists_106 hc
  · exact exists_107 hc
  · exact exists_108 hc
  · exact exists_109 hc
  · exact exists_110 hc
  · exact exists_111 hc
  · exact exists_112 hc
  · exact exists_113 hc
  · exact exists_114 hc
  · exact exists_115 hc
  · exact exists_116 hc
  · exact exists_117 hc
  · exact exists_118 hc
  · exact exists_119 hc
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_120 hc
  · exact exists_121 hc
  · exact exists_122 hc
  · exact exists_123 hc
  · exact exists_124 hc
  · exact exists_125 hc
  · exact exists_126 hc
  · exact exists_127 hc
  · exact exists_128 hc
  · exact exists_129 hc
  · exact exists_130 hc
  · exact exists_131 hc
  · exact exists_132 hc
  · exact exists_133 hc
  · exact exists_134 hc
  · exact exists_135 hc
  · exact exists_136 hc
  · exact exists_137 hc
  · exact exists_138 hc
  · exact exists_139 hc
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  interval_cases n
  · exact exists_140 hc
  · exact exists_141 hc
  · exact exists_142 hc
  · exact exists_143 hc
  · exact exists_144 hc
  · exact exists_145 hc
  · exact exists_146 hc
  · exact exists_147 hc
  · exact exists_148 hc
  · exact exists_149 hc
  · exact exists_150 hc

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hc : n ≠ 63) :
    ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hc
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hc
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hc
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hc
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hc
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hc
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hc
  exact exists_block_140_150 n h140 hN hc

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n ≠ 63 → ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≠ 63 → ∃ s V W : ℤ, 7*V^2 + 5*W^2 = 70*(4*(n : ℤ)+1) - 2*s^4

theorem H1_holds : H1 := by
  intro n hN hc
  exact exists_of_range n (Nat.zero_le n) hN hc

theorem main : H1 → H2 → OMA.R_oeis_a283269_R2.H3 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc
  · exact h1 n h hc

end OMA.R_oeis_a283269_R2_H3_R1
