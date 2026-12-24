import OMAReductions.R_oeis_a391563_R2
import Mathlib

/-
  Every n with 11 < n ≤ 170 satisfies the leftover claim H1 of oeis-a391563.R2, by explicit witnesses.
  The leftover is every n > 170.
-/

namespace OMA.R_oeis_a391563_R2_H1_R1

private theorem exists_12 (hc1 : Even 12) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 12 :=
  by exact ⟨7, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_13 (hc1 : Even 13) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 13 :=
  by exact absurd hc1 (by decide)
private theorem exists_14 (hc1 : Even 14) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 14 :=
  by exact ⟨11, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_15 (hc1 : Even 15) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 15 :=
  by exact absurd hc1 (by decide)
private theorem exists_16 (hc1 : Even 16) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 16 :=
  by exact ⟨13, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_17 (hc1 : Even 17) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 17 :=
  by exact absurd hc1 (by decide)
private theorem exists_18 (hc1 : Even 18) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 18 :=
  by exact ⟨13, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_19 (hc1 : Even 19) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 19 :=
  by exact absurd hc1 (by decide)
private theorem exists_20 (hc1 : Even 20) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 20 :=
  by exact ⟨17, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_21 (hc1 : Even 21) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 21 :=
  by exact absurd hc1 (by decide)
private theorem exists_22 (hc1 : Even 22) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 22 :=
  by exact ⟨19, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_23 (hc1 : Even 23) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 23 :=
  by exact absurd hc1 (by decide)
private theorem exists_24 (hc1 : Even 24) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 24 :=
  by exact ⟨19, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_25 (hc1 : Even 25) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 25 :=
  by exact absurd hc1 (by decide)
private theorem exists_26 (hc1 : Even 26) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 26 :=
  by exact ⟨23, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_27 (hc1 : Even 27) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 27 :=
  by exact absurd hc1 (by decide)
private theorem exists_28 (hc1 : Even 28) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 28 :=
  by exact ⟨23, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_29 (hc1 : Even 29) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 29 :=
  by exact absurd hc1 (by decide)
private theorem exists_30 (hc1 : Even 30) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 30 :=
  by exact ⟨23, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_31 (hc1 : Even 31) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 31 :=
  by exact absurd hc1 (by decide)
private theorem exists_32 (hc1 : Even 32) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 32 :=
  by exact ⟨29, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_33 (hc1 : Even 33) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 33 :=
  by exact absurd hc1 (by decide)
private theorem exists_34 (hc1 : Even 34) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 34 :=
  by exact ⟨31, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_35 (hc1 : Even 35) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 35 :=
  by exact absurd hc1 (by decide)
private theorem exists_36 (hc1 : Even 36) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 36 :=
  by exact ⟨31, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_37 (hc1 : Even 37) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 37 :=
  by exact absurd hc1 (by decide)
private theorem exists_38 (hc1 : Even 38) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 38 :=
  by exact ⟨31, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_39 (hc1 : Even 39) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 39 :=
  by exact absurd hc1 (by decide)
private theorem exists_40 (hc1 : Even 40) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 40 :=
  by exact ⟨37, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_41 (hc1 : Even 41) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 41 :=
  by exact absurd hc1 (by decide)
private theorem exists_42 (hc1 : Even 42) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 42 :=
  by exact ⟨37, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_43 (hc1 : Even 43) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 43 :=
  by exact absurd hc1 (by decide)
private theorem exists_44 (hc1 : Even 44) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 44 :=
  by exact ⟨41, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_45 (hc1 : Even 45) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 45 :=
  by exact absurd hc1 (by decide)
private theorem exists_46 (hc1 : Even 46) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 46 :=
  by exact ⟨43, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_47 (hc1 : Even 47) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 47 :=
  by exact absurd hc1 (by decide)
private theorem exists_48 (hc1 : Even 48) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 48 :=
  by exact ⟨43, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_49 (hc1 : Even 49) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 49 :=
  by exact absurd hc1 (by decide)
private theorem exists_50 (hc1 : Even 50) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 50 :=
  by exact ⟨47, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_51 (hc1 : Even 51) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 51 :=
  by exact absurd hc1 (by decide)
private theorem exists_52 (hc1 : Even 52) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 52 :=
  by exact ⟨47, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_53 (hc1 : Even 53) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 53 :=
  by exact absurd hc1 (by decide)
private theorem exists_54 (hc1 : Even 54) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 54 :=
  by exact ⟨47, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_55 (hc1 : Even 55) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 55 :=
  by exact absurd hc1 (by decide)
private theorem exists_56 (hc1 : Even 56) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 56 :=
  by exact ⟨53, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_57 (hc1 : Even 57) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 57 :=
  by exact absurd hc1 (by decide)
private theorem exists_58 (hc1 : Even 58) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 58 :=
  by exact ⟨53, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_59 (hc1 : Even 59) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 59 :=
  by exact absurd hc1 (by decide)
private theorem exists_60 (hc1 : Even 60) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 60 :=
  by exact ⟨53, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_61 (hc1 : Even 61) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 61 :=
  by exact absurd hc1 (by decide)
private theorem exists_62 (hc1 : Even 62) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 62 :=
  by exact ⟨59, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_63 (hc1 : Even 63) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 63 :=
  by exact absurd hc1 (by decide)
private theorem exists_64 (hc1 : Even 64) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 64 :=
  by exact ⟨61, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_65 (hc1 : Even 65) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 65 :=
  by exact absurd hc1 (by decide)
private theorem exists_66 (hc1 : Even 66) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 66 :=
  by exact ⟨61, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_67 (hc1 : Even 67) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 67 :=
  by exact absurd hc1 (by decide)
private theorem exists_68 (hc1 : Even 68) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 68 :=
  by exact ⟨61, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_69 (hc1 : Even 69) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 69 :=
  by exact absurd hc1 (by decide)
private theorem exists_70 (hc1 : Even 70) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 70 :=
  by exact ⟨67, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_71 (hc1 : Even 71) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 71 :=
  by exact absurd hc1 (by decide)
private theorem exists_72 (hc1 : Even 72) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 72 :=
  by exact ⟨67, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_73 (hc1 : Even 73) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 73 :=
  by exact absurd hc1 (by decide)
private theorem exists_74 (hc1 : Even 74) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 74 :=
  by exact ⟨71, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_75 (hc1 : Even 75) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 75 :=
  by exact absurd hc1 (by decide)
private theorem exists_76 (hc1 : Even 76) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 76 :=
  by exact ⟨73, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_77 (hc1 : Even 77) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 77 :=
  by exact absurd hc1 (by decide)
private theorem exists_78 (hc1 : Even 78) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 78 :=
  by exact ⟨73, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_79 (hc1 : Even 79) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 79 :=
  by exact absurd hc1 (by decide)
private theorem exists_80 (hc1 : Even 80) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 80 :=
  by exact ⟨73, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_81 (hc1 : Even 81) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 81 :=
  by exact absurd hc1 (by decide)
private theorem exists_82 (hc1 : Even 82) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 82 :=
  by exact ⟨79, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_83 (hc1 : Even 83) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 83 :=
  by exact absurd hc1 (by decide)
private theorem exists_84 (hc1 : Even 84) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 84 :=
  by exact ⟨79, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_85 (hc1 : Even 85) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 85 :=
  by exact absurd hc1 (by decide)
private theorem exists_86 (hc1 : Even 86) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 86 :=
  by exact ⟨83, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_87 (hc1 : Even 87) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 87 :=
  by exact absurd hc1 (by decide)
private theorem exists_88 (hc1 : Even 88) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 88 :=
  by exact ⟨83, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_89 (hc1 : Even 89) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 89 :=
  by exact absurd hc1 (by decide)
private theorem exists_90 (hc1 : Even 90) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 90 :=
  by exact ⟨83, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_91 (hc1 : Even 91) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 91 :=
  by exact absurd hc1 (by decide)
private theorem exists_92 (hc1 : Even 92) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 92 :=
  by exact ⟨89, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_93 (hc1 : Even 93) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 93 :=
  by exact absurd hc1 (by decide)
private theorem exists_94 (hc1 : Even 94) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 94 :=
  by exact ⟨89, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_95 (hc1 : Even 95) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 95 :=
  by exact absurd hc1 (by decide)
private theorem exists_96 (hc1 : Even 96) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 96 :=
  by exact ⟨89, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_97 (hc1 : Even 97) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 97 :=
  by exact absurd hc1 (by decide)
private theorem exists_98 (hc1 : Even 98) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 98 :=
  by exact ⟨67, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_99 (hc1 : Even 99) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 99 :=
  by exact absurd hc1 (by decide)
private theorem exists_100 (hc1 : Even 100) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 100 :=
  by exact ⟨97, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_101 (hc1 : Even 101) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 101 :=
  by exact absurd hc1 (by decide)
private theorem exists_102 (hc1 : Even 102) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 102 :=
  by exact ⟨97, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_103 (hc1 : Even 103) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 103 :=
  by exact absurd hc1 (by decide)
private theorem exists_104 (hc1 : Even 104) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 104 :=
  by exact ⟨101, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_105 (hc1 : Even 105) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 105 :=
  by exact absurd hc1 (by decide)
private theorem exists_106 (hc1 : Even 106) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 106 :=
  by exact ⟨103, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_107 (hc1 : Even 107) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 107 :=
  by exact absurd hc1 (by decide)
private theorem exists_108 (hc1 : Even 108) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 108 :=
  by exact ⟨103, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_109 (hc1 : Even 109) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 109 :=
  by exact absurd hc1 (by decide)
private theorem exists_110 (hc1 : Even 110) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 110 :=
  by exact ⟨107, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_111 (hc1 : Even 111) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 111 :=
  by exact absurd hc1 (by decide)
private theorem exists_112 (hc1 : Even 112) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 112 :=
  by exact ⟨109, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_113 (hc1 : Even 113) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 113 :=
  by exact absurd hc1 (by decide)
private theorem exists_114 (hc1 : Even 114) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 114 :=
  by exact ⟨109, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_115 (hc1 : Even 115) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 115 :=
  by exact absurd hc1 (by decide)
private theorem exists_116 (hc1 : Even 116) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 116 :=
  by exact ⟨113, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_117 (hc1 : Even 117) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 117 :=
  by exact absurd hc1 (by decide)
private theorem exists_118 (hc1 : Even 118) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 118 :=
  by exact ⟨113, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_119 (hc1 : Even 119) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 119 :=
  by exact absurd hc1 (by decide)
private theorem exists_120 (hc1 : Even 120) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 120 :=
  by exact ⟨113, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_121 (hc1 : Even 121) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 121 :=
  by exact absurd hc1 (by decide)
private theorem exists_122 (hc1 : Even 122) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 122 :=
  by exact ⟨31, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_123 (hc1 : Even 123) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 123 :=
  by exact absurd hc1 (by decide)
private theorem exists_124 (hc1 : Even 124) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 124 :=
  by exact ⟨113, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_125 (hc1 : Even 125) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 125 :=
  by exact absurd hc1 (by decide)
private theorem exists_126 (hc1 : Even 126) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 126 :=
  by exact ⟨113, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_127 (hc1 : Even 127) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 127 :=
  by exact absurd hc1 (by decide)
private theorem exists_128 (hc1 : Even 128) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 128 :=
  by exact ⟨97, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_129 (hc1 : Even 129) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 129 :=
  by exact absurd hc1 (by decide)
private theorem exists_130 (hc1 : Even 130) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 130 :=
  by exact ⟨127, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_131 (hc1 : Even 131) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 131 :=
  by exact absurd hc1 (by decide)
private theorem exists_132 (hc1 : Even 132) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 132 :=
  by exact ⟨127, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_133 (hc1 : Even 133) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 133 :=
  by exact absurd hc1 (by decide)
private theorem exists_134 (hc1 : Even 134) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 134 :=
  by exact ⟨131, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_135 (hc1 : Even 135) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 135 :=
  by exact absurd hc1 (by decide)
private theorem exists_136 (hc1 : Even 136) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 136 :=
  by exact ⟨131, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_137 (hc1 : Even 137) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 137 :=
  by exact absurd hc1 (by decide)
private theorem exists_138 (hc1 : Even 138) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 138 :=
  by exact ⟨131, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_139 (hc1 : Even 139) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 139 :=
  by exact absurd hc1 (by decide)
private theorem exists_140 (hc1 : Even 140) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 140 :=
  by exact ⟨137, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_141 (hc1 : Even 141) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 141 :=
  by exact absurd hc1 (by decide)
private theorem exists_142 (hc1 : Even 142) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 142 :=
  by exact ⟨139, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_143 (hc1 : Even 143) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 143 :=
  by exact absurd hc1 (by decide)
private theorem exists_144 (hc1 : Even 144) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 144 :=
  by exact ⟨139, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_145 (hc1 : Even 145) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 145 :=
  by exact absurd hc1 (by decide)
private theorem exists_146 (hc1 : Even 146) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 146 :=
  by exact ⟨139, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_147 (hc1 : Even 147) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 147 :=
  by exact absurd hc1 (by decide)
private theorem exists_148 (hc1 : Even 148) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 148 :=
  by exact ⟨137, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_149 (hc1 : Even 149) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 149 :=
  by exact absurd hc1 (by decide)
private theorem exists_150 (hc1 : Even 150) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 150 :=
  by exact ⟨139, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_151 (hc1 : Even 151) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 151 :=
  by exact absurd hc1 (by decide)
private theorem exists_152 (hc1 : Even 152) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 152 :=
  by exact ⟨149, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_153 (hc1 : Even 153) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 153 :=
  by exact absurd hc1 (by decide)
private theorem exists_154 (hc1 : Even 154) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 154 :=
  by exact ⟨151, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_155 (hc1 : Even 155) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 155 :=
  by exact absurd hc1 (by decide)
private theorem exists_156 (hc1 : Even 156) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 156 :=
  by exact ⟨151, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_157 (hc1 : Even 157) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 157 :=
  by exact absurd hc1 (by decide)
private theorem exists_158 (hc1 : Even 158) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 158 :=
  by exact ⟨151, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_159 (hc1 : Even 159) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 159 :=
  by exact absurd hc1 (by decide)
private theorem exists_160 (hc1 : Even 160) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 160 :=
  by exact ⟨157, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_161 (hc1 : Even 161) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 161 :=
  by exact absurd hc1 (by decide)
private theorem exists_162 (hc1 : Even 162) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 162 :=
  by exact ⟨157, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_163 (hc1 : Even 163) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 163 :=
  by exact absurd hc1 (by decide)
private theorem exists_164 (hc1 : Even 164) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 164 :=
  by exact ⟨157, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_165 (hc1 : Even 165) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 165 :=
  by exact absurd hc1 (by decide)
private theorem exists_166 (hc1 : Even 166) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 166 :=
  by exact ⟨163, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_167 (hc1 : Even 167) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 167 :=
  by exact absurd hc1 (by decide)
private theorem exists_168 (hc1 : Even 168) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 168 :=
  by exact ⟨163, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_169 (hc1 : Even 169) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 169 :=
  by exact absurd hc1 (by decide)
private theorem exists_170 (hc1 : Even 170) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 170 :=
  by exact ⟨167, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_block_12_31 (n : ℕ) (hlo : 12 ≤ n) (hhi : n ≤ 31) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_12 hc1
  · exact exists_13 hc1
  · exact exists_14 hc1
  · exact exists_15 hc1
  · exact exists_16 hc1
  · exact exists_17 hc1
  · exact exists_18 hc1
  · exact exists_19 hc1
  · exact exists_20 hc1
  · exact exists_21 hc1
  · exact exists_22 hc1
  · exact exists_23 hc1
  · exact exists_24 hc1
  · exact exists_25 hc1
  · exact exists_26 hc1
  · exact exists_27 hc1
  · exact exists_28 hc1
  · exact exists_29 hc1
  · exact exists_30 hc1
  · exact exists_31 hc1
private theorem exists_block_32_51 (n : ℕ) (hlo : 32 ≤ n) (hhi : n ≤ 51) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_32 hc1
  · exact exists_33 hc1
  · exact exists_34 hc1
  · exact exists_35 hc1
  · exact exists_36 hc1
  · exact exists_37 hc1
  · exact exists_38 hc1
  · exact exists_39 hc1
  · exact exists_40 hc1
  · exact exists_41 hc1
  · exact exists_42 hc1
  · exact exists_43 hc1
  · exact exists_44 hc1
  · exact exists_45 hc1
  · exact exists_46 hc1
  · exact exists_47 hc1
  · exact exists_48 hc1
  · exact exists_49 hc1
  · exact exists_50 hc1
  · exact exists_51 hc1
private theorem exists_block_52_71 (n : ℕ) (hlo : 52 ≤ n) (hhi : n ≤ 71) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_52 hc1
  · exact exists_53 hc1
  · exact exists_54 hc1
  · exact exists_55 hc1
  · exact exists_56 hc1
  · exact exists_57 hc1
  · exact exists_58 hc1
  · exact exists_59 hc1
  · exact exists_60 hc1
  · exact exists_61 hc1
  · exact exists_62 hc1
  · exact exists_63 hc1
  · exact exists_64 hc1
  · exact exists_65 hc1
  · exact exists_66 hc1
  · exact exists_67 hc1
  · exact exists_68 hc1
  · exact exists_69 hc1
  · exact exists_70 hc1
  · exact exists_71 hc1
private theorem exists_block_72_91 (n : ℕ) (hlo : 72 ≤ n) (hhi : n ≤ 91) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_72 hc1
  · exact exists_73 hc1
  · exact exists_74 hc1
  · exact exists_75 hc1
  · exact exists_76 hc1
  · exact exists_77 hc1
  · exact exists_78 hc1
  · exact exists_79 hc1
  · exact exists_80 hc1
  · exact exists_81 hc1
  · exact exists_82 hc1
  · exact exists_83 hc1
  · exact exists_84 hc1
  · exact exists_85 hc1
  · exact exists_86 hc1
  · exact exists_87 hc1
  · exact exists_88 hc1
  · exact exists_89 hc1
  · exact exists_90 hc1
  · exact exists_91 hc1
private theorem exists_block_92_111 (n : ℕ) (hlo : 92 ≤ n) (hhi : n ≤ 111) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_92 hc1
  · exact exists_93 hc1
  · exact exists_94 hc1
  · exact exists_95 hc1
  · exact exists_96 hc1
  · exact exists_97 hc1
  · exact exists_98 hc1
  · exact exists_99 hc1
  · exact exists_100 hc1
  · exact exists_101 hc1
  · exact exists_102 hc1
  · exact exists_103 hc1
  · exact exists_104 hc1
  · exact exists_105 hc1
  · exact exists_106 hc1
  · exact exists_107 hc1
  · exact exists_108 hc1
  · exact exists_109 hc1
  · exact exists_110 hc1
  · exact exists_111 hc1
private theorem exists_block_112_131 (n : ℕ) (hlo : 112 ≤ n) (hhi : n ≤ 131) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_112 hc1
  · exact exists_113 hc1
  · exact exists_114 hc1
  · exact exists_115 hc1
  · exact exists_116 hc1
  · exact exists_117 hc1
  · exact exists_118 hc1
  · exact exists_119 hc1
  · exact exists_120 hc1
  · exact exists_121 hc1
  · exact exists_122 hc1
  · exact exists_123 hc1
  · exact exists_124 hc1
  · exact exists_125 hc1
  · exact exists_126 hc1
  · exact exists_127 hc1
  · exact exists_128 hc1
  · exact exists_129 hc1
  · exact exists_130 hc1
  · exact exists_131 hc1
private theorem exists_block_132_151 (n : ℕ) (hlo : 132 ≤ n) (hhi : n ≤ 151) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_132 hc1
  · exact exists_133 hc1
  · exact exists_134 hc1
  · exact exists_135 hc1
  · exact exists_136 hc1
  · exact exists_137 hc1
  · exact exists_138 hc1
  · exact exists_139 hc1
  · exact exists_140 hc1
  · exact exists_141 hc1
  · exact exists_142 hc1
  · exact exists_143 hc1
  · exact exists_144 hc1
  · exact exists_145 hc1
  · exact exists_146 hc1
  · exact exists_147 hc1
  · exact exists_148 hc1
  · exact exists_149 hc1
  · exact exists_150 hc1
  · exact exists_151 hc1
private theorem exists_block_152_170 (n : ℕ) (hlo : 152 ≤ n) (hhi : n ≤ 170) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_152 hc1
  · exact exists_153 hc1
  · exact exists_154 hc1
  · exact exists_155 hc1
  · exact exists_156 hc1
  · exact exists_157 hc1
  · exact exists_158 hc1
  · exact exists_159 hc1
  · exact exists_160 hc1
  · exact exists_161 hc1
  · exact exists_162 hc1
  · exact exists_163 hc1
  · exact exists_164 hc1
  · exact exists_165 hc1
  · exact exists_166 hc1
  · exact exists_167 hc1
  · exact exists_168 hc1
  · exact exists_169 hc1
  · exact exists_170 hc1

private theorem exists_of_range (n : ℕ) (hn : 11 < n) (hN : n ≤ 170) (hc1 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 32 with h32 | h32
  · exact exists_block_12_31 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h32) hc1
  rcases Nat.lt_or_ge n 52 with h52 | h52
  · exact exists_block_32_51 n h32 (Nat.lt_succ_iff.mp h52) hc1
  rcases Nat.lt_or_ge n 72 with h72 | h72
  · exact exists_block_52_71 n h52 (Nat.lt_succ_iff.mp h72) hc1
  rcases Nat.lt_or_ge n 92 with h92 | h92
  · exact exists_block_72_91 n h72 (Nat.lt_succ_iff.mp h92) hc1
  rcases Nat.lt_or_ge n 112 with h112 | h112
  · exact exists_block_92_111 n h92 (Nat.lt_succ_iff.mp h112) hc1
  rcases Nat.lt_or_ge n 132 with h132 | h132
  · exact exists_block_112_131 n h112 (Nat.lt_succ_iff.mp h132) hc1
  rcases Nat.lt_or_ge n 152 with h152 | h152
  · exact exists_block_132_151 n h132 (Nat.lt_succ_iff.mp h152) hc1
  exact exists_block_152_170 n h152 hN hc1

def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n ≤ 170 → Even n →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop :=
  ∀ n : ℕ, 170 < n → Even n →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hn hN hc1
  exact exists_of_range n hn hN hc1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2.H1 := by
  intro h1 h2 n hn hc1
  rcases Nat.lt_or_ge 170 n with h | h
  · exact h2 n h hc1
  · exact h1 n (by omega) h hc1

end OMA.R_oeis_a391563_R2_H1_R1
