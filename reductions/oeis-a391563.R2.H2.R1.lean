import OMAReductions.R_oeis_a391563_R2
import Mathlib

/-
  Every n with 11 < n ≤ 170 satisfies the leftover claim H2 of oeis-a391563.R2, by explicit witnesses.
  The leftover is every n > 170.
-/

namespace OMA.R_oeis_a391563_R2_H2_R1

private theorem exists_12 (hc1 : Odd 12) (hc2 : ¬ (12 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 12 :=
  by exact absurd hc1 (by decide)
private theorem exists_13 (hc1 : Odd 13) (hc2 : ¬ (13 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 13 :=
  by exact absurd (by norm_num : (13 - 2).Prime) hc2
private theorem exists_14 (hc1 : Odd 14) (hc2 : ¬ (14 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 14 :=
  by exact absurd hc1 (by decide)
private theorem exists_15 (hc1 : Odd 15) (hc2 : ¬ (15 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 15 :=
  by exact absurd (by norm_num : (15 - 2).Prime) hc2
private theorem exists_16 (hc1 : Odd 16) (hc2 : ¬ (16 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 16 :=
  by exact absurd hc1 (by decide)
private theorem exists_17 (hc1 : Odd 17) (hc2 : ¬ (17 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 17 :=
  by exact ⟨3, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_18 (hc1 : Odd 18) (hc2 : ¬ (18 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 18 :=
  by exact absurd hc1 (by decide)
private theorem exists_19 (hc1 : Odd 19) (hc2 : ¬ (19 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 19 :=
  by exact absurd (by norm_num : (19 - 2).Prime) hc2
private theorem exists_20 (hc1 : Odd 20) (hc2 : ¬ (20 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 20 :=
  by exact absurd hc1 (by decide)
private theorem exists_21 (hc1 : Odd 21) (hc2 : ¬ (21 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 21 :=
  by exact absurd (by norm_num : (21 - 2).Prime) hc2
private theorem exists_22 (hc1 : Odd 22) (hc2 : ¬ (22 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 22 :=
  by exact absurd hc1 (by decide)
private theorem exists_23 (hc1 : Odd 23) (hc2 : ¬ (23 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 23 :=
  by exact ⟨7, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_24 (hc1 : Odd 24) (hc2 : ¬ (24 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 24 :=
  by exact absurd hc1 (by decide)
private theorem exists_25 (hc1 : Odd 25) (hc2 : ¬ (25 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 25 :=
  by exact absurd (by norm_num : (25 - 2).Prime) hc2
private theorem exists_26 (hc1 : Odd 26) (hc2 : ¬ (26 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 26 :=
  by exact absurd hc1 (by decide)
private theorem exists_27 (hc1 : Odd 27) (hc2 : ¬ (27 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 27 :=
  by exact ⟨13, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_28 (hc1 : Odd 28) (hc2 : ¬ (28 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 28 :=
  by exact absurd hc1 (by decide)
private theorem exists_29 (hc1 : Odd 29) (hc2 : ¬ (29 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 29 :=
  by exact ⟨13, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_30 (hc1 : Odd 30) (hc2 : ¬ (30 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 30 :=
  by exact absurd hc1 (by decide)
private theorem exists_31 (hc1 : Odd 31) (hc2 : ¬ (31 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 31 :=
  by exact absurd (by norm_num : (31 - 2).Prime) hc2
private theorem exists_32 (hc1 : Odd 32) (hc2 : ¬ (32 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 32 :=
  by exact absurd hc1 (by decide)
private theorem exists_33 (hc1 : Odd 33) (hc2 : ¬ (33 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 33 :=
  by exact absurd (by norm_num : (33 - 2).Prime) hc2
private theorem exists_34 (hc1 : Odd 34) (hc2 : ¬ (34 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 34 :=
  by exact absurd hc1 (by decide)
private theorem exists_35 (hc1 : Odd 35) (hc2 : ¬ (35 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 35 :=
  by exact ⟨3, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_36 (hc1 : Odd 36) (hc2 : ¬ (36 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 36 :=
  by exact absurd hc1 (by decide)
private theorem exists_37 (hc1 : Odd 37) (hc2 : ¬ (37 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 37 :=
  by exact ⟨5, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_38 (hc1 : Odd 38) (hc2 : ¬ (38 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 38 :=
  by exact absurd hc1 (by decide)
private theorem exists_39 (hc1 : Odd 39) (hc2 : ¬ (39 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 39 :=
  by exact absurd (by norm_num : (39 - 2).Prime) hc2
private theorem exists_40 (hc1 : Odd 40) (hc2 : ¬ (40 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 40 :=
  by exact absurd hc1 (by decide)
private theorem exists_41 (hc1 : Odd 41) (hc2 : ¬ (41 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 41 :=
  by exact ⟨7, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_42 (hc1 : Odd 42) (hc2 : ¬ (42 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 42 :=
  by exact absurd hc1 (by decide)
private theorem exists_43 (hc1 : Odd 43) (hc2 : ¬ (43 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 43 :=
  by exact absurd (by norm_num : (43 - 2).Prime) hc2
private theorem exists_44 (hc1 : Odd 44) (hc2 : ¬ (44 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 44 :=
  by exact absurd hc1 (by decide)
private theorem exists_45 (hc1 : Odd 45) (hc2 : ¬ (45 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 45 :=
  by exact absurd (by norm_num : (45 - 2).Prime) hc2
private theorem exists_46 (hc1 : Odd 46) (hc2 : ¬ (46 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 46 :=
  by exact absurd hc1 (by decide)
private theorem exists_47 (hc1 : Odd 47) (hc2 : ¬ (47 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 47 :=
  by exact ⟨13, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_48 (hc1 : Odd 48) (hc2 : ¬ (48 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 48 :=
  by exact absurd hc1 (by decide)
private theorem exists_49 (hc1 : Odd 49) (hc2 : ¬ (49 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 49 :=
  by exact absurd (by norm_num : (49 - 2).Prime) hc2
private theorem exists_50 (hc1 : Odd 50) (hc2 : ¬ (50 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 50 :=
  by exact absurd hc1 (by decide)
private theorem exists_51 (hc1 : Odd 51) (hc2 : ¬ (51 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 51 :=
  by exact ⟨19, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_52 (hc1 : Odd 52) (hc2 : ¬ (52 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 52 :=
  by exact absurd hc1 (by decide)
private theorem exists_53 (hc1 : Odd 53) (hc2 : ¬ (53 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 53 :=
  by exact ⟨19, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_54 (hc1 : Odd 54) (hc2 : ¬ (54 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 54 :=
  by exact absurd hc1 (by decide)
private theorem exists_55 (hc1 : Odd 55) (hc2 : ¬ (55 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 55 :=
  by exact absurd (by norm_num : (55 - 2).Prime) hc2
private theorem exists_56 (hc1 : Odd 56) (hc2 : ¬ (56 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 56 :=
  by exact absurd hc1 (by decide)
private theorem exists_57 (hc1 : Odd 57) (hc2 : ¬ (57 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 57 :=
  by exact ⟨43, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_58 (hc1 : Odd 58) (hc2 : ¬ (58 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 58 :=
  by exact absurd hc1 (by decide)
private theorem exists_59 (hc1 : Odd 59) (hc2 : ¬ (59 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 59 :=
  by exact ⟨43, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_60 (hc1 : Odd 60) (hc2 : ¬ (60 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 60 :=
  by exact absurd hc1 (by decide)
private theorem exists_61 (hc1 : Odd 61) (hc2 : ¬ (61 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 61 :=
  by exact absurd (by norm_num : (61 - 2).Prime) hc2
private theorem exists_62 (hc1 : Odd 62) (hc2 : ¬ (62 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 62 :=
  by exact absurd hc1 (by decide)
private theorem exists_63 (hc1 : Odd 63) (hc2 : ¬ (63 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 63 :=
  by exact absurd (by norm_num : (63 - 2).Prime) hc2
private theorem exists_64 (hc1 : Odd 64) (hc2 : ¬ (64 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 64 :=
  by exact absurd hc1 (by decide)
private theorem exists_65 (hc1 : Odd 65) (hc2 : ¬ (65 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 65 :=
  by exact ⟨31, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_66 (hc1 : Odd 66) (hc2 : ¬ (66 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 66 :=
  by exact absurd hc1 (by decide)
private theorem exists_67 (hc1 : Odd 67) (hc2 : ¬ (67 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 67 :=
  by exact ⟨53, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_68 (hc1 : Odd 68) (hc2 : ¬ (68 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 68 :=
  by exact absurd hc1 (by decide)
private theorem exists_69 (hc1 : Odd 69) (hc2 : ¬ (69 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 69 :=
  by exact absurd (by norm_num : (69 - 2).Prime) hc2
private theorem exists_70 (hc1 : Odd 70) (hc2 : ¬ (70 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 70 :=
  by exact absurd hc1 (by decide)
private theorem exists_71 (hc1 : Odd 71) (hc2 : ¬ (71 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 71 :=
  by exact ⟨37, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_72 (hc1 : Odd 72) (hc2 : ¬ (72 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 72 :=
  by exact absurd hc1 (by decide)
private theorem exists_73 (hc1 : Odd 73) (hc2 : ¬ (73 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 73 :=
  by exact absurd (by norm_num : (73 - 2).Prime) hc2
private theorem exists_74 (hc1 : Odd 74) (hc2 : ¬ (74 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 74 :=
  by exact absurd hc1 (by decide)
private theorem exists_75 (hc1 : Odd 75) (hc2 : ¬ (75 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 75 :=
  by exact absurd (by norm_num : (75 - 2).Prime) hc2
private theorem exists_76 (hc1 : Odd 76) (hc2 : ¬ (76 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 76 :=
  by exact absurd hc1 (by decide)
private theorem exists_77 (hc1 : Odd 77) (hc2 : ¬ (77 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 77 :=
  by exact ⟨43, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_78 (hc1 : Odd 78) (hc2 : ¬ (78 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 78 :=
  by exact absurd hc1 (by decide)
private theorem exists_79 (hc1 : Odd 79) (hc2 : ¬ (79 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 79 :=
  by exact ⟨47, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_80 (hc1 : Odd 80) (hc2 : ¬ (80 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 80 :=
  by exact absurd hc1 (by decide)
private theorem exists_81 (hc1 : Odd 81) (hc2 : ¬ (81 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 81 :=
  by exact absurd (by norm_num : (81 - 2).Prime) hc2
private theorem exists_82 (hc1 : Odd 82) (hc2 : ¬ (82 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 82 :=
  by exact absurd hc1 (by decide)
private theorem exists_83 (hc1 : Odd 83) (hc2 : ¬ (83 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 83 :=
  by exact ⟨67, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_84 (hc1 : Odd 84) (hc2 : ¬ (84 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 84 :=
  by exact absurd hc1 (by decide)
private theorem exists_85 (hc1 : Odd 85) (hc2 : ¬ (85 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 85 :=
  by exact absurd (by norm_num : (85 - 2).Prime) hc2
private theorem exists_86 (hc1 : Odd 86) (hc2 : ¬ (86 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 86 :=
  by exact absurd hc1 (by decide)
private theorem exists_87 (hc1 : Odd 87) (hc2 : ¬ (87 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 87 :=
  by exact ⟨73, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_88 (hc1 : Odd 88) (hc2 : ¬ (88 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 88 :=
  by exact absurd hc1 (by decide)
private theorem exists_89 (hc1 : Odd 89) (hc2 : ¬ (89 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 89 :=
  by exact ⟨73, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_90 (hc1 : Odd 90) (hc2 : ¬ (90 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 90 :=
  by exact absurd hc1 (by decide)
private theorem exists_91 (hc1 : Odd 91) (hc2 : ¬ (91 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 91 :=
  by exact absurd (by norm_num : (91 - 2).Prime) hc2
private theorem exists_92 (hc1 : Odd 92) (hc2 : ¬ (92 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 92 :=
  by exact absurd hc1 (by decide)
private theorem exists_93 (hc1 : Odd 93) (hc2 : ¬ (93 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 93 :=
  by exact ⟨2, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_94 (hc1 : Odd 94) (hc2 : ¬ (94 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 94 :=
  by exact absurd hc1 (by decide)
private theorem exists_95 (hc1 : Odd 95) (hc2 : ¬ (95 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 95 :=
  by exact ⟨3, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_96 (hc1 : Odd 96) (hc2 : ¬ (96 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 96 :=
  by exact absurd hc1 (by decide)
private theorem exists_97 (hc1 : Odd 97) (hc2 : ¬ (97 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 97 :=
  by exact ⟨5, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_98 (hc1 : Odd 98) (hc2 : ¬ (98 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 98 :=
  by exact absurd hc1 (by decide)
private theorem exists_99 (hc1 : Odd 99) (hc2 : ¬ (99 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 99 :=
  by exact absurd (by norm_num : (99 - 2).Prime) hc2
private theorem exists_100 (hc1 : Odd 100) (hc2 : ¬ (100 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 100 :=
  by exact absurd hc1 (by decide)
private theorem exists_101 (hc1 : Odd 101) (hc2 : ¬ (101 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 101 :=
  by exact ⟨67, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_102 (hc1 : Odd 102) (hc2 : ¬ (102 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 102 :=
  by exact absurd hc1 (by decide)
private theorem exists_103 (hc1 : Odd 103) (hc2 : ¬ (103 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 103 :=
  by exact absurd (by norm_num : (103 - 2).Prime) hc2
private theorem exists_104 (hc1 : Odd 104) (hc2 : ¬ (104 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 104 :=
  by exact absurd hc1 (by decide)
private theorem exists_105 (hc1 : Odd 105) (hc2 : ¬ (105 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 105 :=
  by exact absurd (by norm_num : (105 - 2).Prime) hc2
private theorem exists_106 (hc1 : Odd 106) (hc2 : ¬ (106 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 106 :=
  by exact absurd hc1 (by decide)
private theorem exists_107 (hc1 : Odd 107) (hc2 : ¬ (107 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 107 :=
  by exact ⟨73, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_108 (hc1 : Odd 108) (hc2 : ¬ (108 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 108 :=
  by exact absurd hc1 (by decide)
private theorem exists_109 (hc1 : Odd 109) (hc2 : ¬ (109 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 109 :=
  by exact absurd (by norm_num : (109 - 2).Prime) hc2
private theorem exists_110 (hc1 : Odd 110) (hc2 : ¬ (110 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 110 :=
  by exact absurd hc1 (by decide)
private theorem exists_111 (hc1 : Odd 111) (hc2 : ¬ (111 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 111 :=
  by exact absurd (by norm_num : (111 - 2).Prime) hc2
private theorem exists_112 (hc1 : Odd 112) (hc2 : ¬ (112 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 112 :=
  by exact absurd hc1 (by decide)
private theorem exists_113 (hc1 : Odd 113) (hc2 : ¬ (113 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 113 :=
  by exact ⟨79, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_114 (hc1 : Odd 114) (hc2 : ¬ (114 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 114 :=
  by exact absurd hc1 (by decide)
private theorem exists_115 (hc1 : Odd 115) (hc2 : ¬ (115 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 115 :=
  by exact absurd (by norm_num : (115 - 2).Prime) hc2
private theorem exists_116 (hc1 : Odd 116) (hc2 : ¬ (116 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 116 :=
  by exact absurd hc1 (by decide)
private theorem exists_117 (hc1 : Odd 117) (hc2 : ¬ (117 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 117 :=
  by exact ⟨103, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_118 (hc1 : Odd 118) (hc2 : ¬ (118 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 118 :=
  by exact absurd hc1 (by decide)
private theorem exists_119 (hc1 : Odd 119) (hc2 : ¬ (119 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 119 :=
  by exact ⟨103, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_120 (hc1 : Odd 120) (hc2 : ¬ (120 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 120 :=
  by exact absurd hc1 (by decide)
private theorem exists_121 (hc1 : Odd 121) (hc2 : ¬ (121 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 121 :=
  by exact ⟨89, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_122 (hc1 : Odd 122) (hc2 : ¬ (122 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 122 :=
  by exact absurd hc1 (by decide)
private theorem exists_123 (hc1 : Odd 123) (hc2 : ¬ (123 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 123 :=
  by exact ⟨31, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_124 (hc1 : Odd 124) (hc2 : ¬ (124 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 124 :=
  by exact absurd hc1 (by decide)
private theorem exists_125 (hc1 : Odd 125) (hc2 : ¬ (125 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 125 :=
  by exact ⟨109, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_126 (hc1 : Odd 126) (hc2 : ¬ (126 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 126 :=
  by exact absurd hc1 (by decide)
private theorem exists_127 (hc1 : Odd 127) (hc2 : ¬ (127 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 127 :=
  by exact ⟨113, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_128 (hc1 : Odd 128) (hc2 : ¬ (128 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 128 :=
  by exact absurd hc1 (by decide)
private theorem exists_129 (hc1 : Odd 129) (hc2 : ¬ (129 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 129 :=
  by exact absurd (by norm_num : (129 - 2).Prime) hc2
private theorem exists_130 (hc1 : Odd 130) (hc2 : ¬ (130 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 130 :=
  by exact absurd hc1 (by decide)
private theorem exists_131 (hc1 : Odd 131) (hc2 : ¬ (131 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 131 :=
  by exact ⟨97, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_132 (hc1 : Odd 132) (hc2 : ¬ (132 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 132 :=
  by exact absurd hc1 (by decide)
private theorem exists_133 (hc1 : Odd 133) (hc2 : ¬ (133 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 133 :=
  by exact absurd (by norm_num : (133 - 2).Prime) hc2
private theorem exists_134 (hc1 : Odd 134) (hc2 : ¬ (134 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 134 :=
  by exact absurd hc1 (by decide)
private theorem exists_135 (hc1 : Odd 135) (hc2 : ¬ (135 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 135 :=
  by exact ⟨103, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_136 (hc1 : Odd 136) (hc2 : ¬ (136 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 136 :=
  by exact absurd hc1 (by decide)
private theorem exists_137 (hc1 : Odd 137) (hc2 : ¬ (137 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 137 :=
  by exact ⟨103, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_138 (hc1 : Odd 138) (hc2 : ¬ (138 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 138 :=
  by exact absurd hc1 (by decide)
private theorem exists_139 (hc1 : Odd 139) (hc2 : ¬ (139 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 139 :=
  by exact absurd (by norm_num : (139 - 2).Prime) hc2
private theorem exists_140 (hc1 : Odd 140) (hc2 : ¬ (140 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 140 :=
  by exact absurd hc1 (by decide)
private theorem exists_141 (hc1 : Odd 141) (hc2 : ¬ (141 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 141 :=
  by exact absurd (by norm_num : (141 - 2).Prime) hc2
private theorem exists_142 (hc1 : Odd 142) (hc2 : ¬ (142 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 142 :=
  by exact absurd hc1 (by decide)
private theorem exists_143 (hc1 : Odd 143) (hc2 : ¬ (143 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 143 :=
  by exact ⟨109, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_144 (hc1 : Odd 144) (hc2 : ¬ (144 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 144 :=
  by exact absurd hc1 (by decide)
private theorem exists_145 (hc1 : Odd 145) (hc2 : ¬ (145 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 145 :=
  by exact ⟨113, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_146 (hc1 : Odd 146) (hc2 : ¬ (146 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 146 :=
  by exact absurd hc1 (by decide)
private theorem exists_147 (hc1 : Odd 147) (hc2 : ¬ (147 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 147 :=
  by exact ⟨113, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_148 (hc1 : Odd 148) (hc2 : ¬ (148 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 148 :=
  by exact absurd hc1 (by decide)
private theorem exists_149 (hc1 : Odd 149) (hc2 : ¬ (149 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 149 :=
  by exact ⟨73, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_150 (hc1 : Odd 150) (hc2 : ¬ (150 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 150 :=
  by exact absurd hc1 (by decide)
private theorem exists_151 (hc1 : Odd 151) (hc2 : ¬ (151 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 151 :=
  by exact absurd (by norm_num : (151 - 2).Prime) hc2
private theorem exists_152 (hc1 : Odd 152) (hc2 : ¬ (152 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 152 :=
  by exact absurd hc1 (by decide)
private theorem exists_153 (hc1 : Odd 153) (hc2 : ¬ (153 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 153 :=
  by exact absurd (by norm_num : (153 - 2).Prime) hc2
private theorem exists_154 (hc1 : Odd 154) (hc2 : ¬ (154 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 154 :=
  by exact absurd hc1 (by decide)
private theorem exists_155 (hc1 : Odd 155) (hc2 : ¬ (155 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 155 :=
  by exact ⟨139, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_156 (hc1 : Odd 156) (hc2 : ¬ (156 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 156 :=
  by exact absurd hc1 (by decide)
private theorem exists_157 (hc1 : Odd 157) (hc2 : ¬ (157 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 157 :=
  by exact ⟨83, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_158 (hc1 : Odd 158) (hc2 : ¬ (158 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 158 :=
  by exact absurd hc1 (by decide)
private theorem exists_159 (hc1 : Odd 159) (hc2 : ¬ (159 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 159 :=
  by exact absurd (by norm_num : (159 - 2).Prime) hc2
private theorem exists_160 (hc1 : Odd 160) (hc2 : ¬ (160 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 160 :=
  by exact absurd hc1 (by decide)
private theorem exists_161 (hc1 : Odd 161) (hc2 : ¬ (161 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 161 :=
  by exact ⟨127, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_162 (hc1 : Odd 162) (hc2 : ¬ (162 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 162 :=
  by exact absurd hc1 (by decide)
private theorem exists_163 (hc1 : Odd 163) (hc2 : ¬ (163 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 163 :=
  by exact ⟨131, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_164 (hc1 : Odd 164) (hc2 : ¬ (164 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 164 :=
  by exact absurd hc1 (by decide)
private theorem exists_165 (hc1 : Odd 165) (hc2 : ¬ (165 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 165 :=
  by exact absurd (by norm_num : (165 - 2).Prime) hc2
private theorem exists_166 (hc1 : Odd 166) (hc2 : ¬ (166 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 166 :=
  by exact absurd hc1 (by decide)
private theorem exists_167 (hc1 : Odd 167) (hc2 : ¬ (167 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 167 :=
  by exact ⟨151, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_168 (hc1 : Odd 168) (hc2 : ¬ (168 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 168 :=
  by exact absurd hc1 (by decide)
private theorem exists_169 (hc1 : Odd 169) (hc2 : ¬ (169 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 169 :=
  by exact absurd (by norm_num : (169 - 2).Prime) hc2
private theorem exists_170 (hc1 : Odd 170) (hc2 : ¬ (170 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 170 :=
  by exact absurd hc1 (by decide)
private theorem exists_block_12_31 (n : ℕ) (hlo : 12 ≤ n) (hhi : n ≤ 31) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_12 hc1 hc2
  · exact exists_13 hc1 hc2
  · exact exists_14 hc1 hc2
  · exact exists_15 hc1 hc2
  · exact exists_16 hc1 hc2
  · exact exists_17 hc1 hc2
  · exact exists_18 hc1 hc2
  · exact exists_19 hc1 hc2
  · exact exists_20 hc1 hc2
  · exact exists_21 hc1 hc2
  · exact exists_22 hc1 hc2
  · exact exists_23 hc1 hc2
  · exact exists_24 hc1 hc2
  · exact exists_25 hc1 hc2
  · exact exists_26 hc1 hc2
  · exact exists_27 hc1 hc2
  · exact exists_28 hc1 hc2
  · exact exists_29 hc1 hc2
  · exact exists_30 hc1 hc2
  · exact exists_31 hc1 hc2
private theorem exists_block_32_51 (n : ℕ) (hlo : 32 ≤ n) (hhi : n ≤ 51) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_32 hc1 hc2
  · exact exists_33 hc1 hc2
  · exact exists_34 hc1 hc2
  · exact exists_35 hc1 hc2
  · exact exists_36 hc1 hc2
  · exact exists_37 hc1 hc2
  · exact exists_38 hc1 hc2
  · exact exists_39 hc1 hc2
  · exact exists_40 hc1 hc2
  · exact exists_41 hc1 hc2
  · exact exists_42 hc1 hc2
  · exact exists_43 hc1 hc2
  · exact exists_44 hc1 hc2
  · exact exists_45 hc1 hc2
  · exact exists_46 hc1 hc2
  · exact exists_47 hc1 hc2
  · exact exists_48 hc1 hc2
  · exact exists_49 hc1 hc2
  · exact exists_50 hc1 hc2
  · exact exists_51 hc1 hc2
private theorem exists_block_52_71 (n : ℕ) (hlo : 52 ≤ n) (hhi : n ≤ 71) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_52 hc1 hc2
  · exact exists_53 hc1 hc2
  · exact exists_54 hc1 hc2
  · exact exists_55 hc1 hc2
  · exact exists_56 hc1 hc2
  · exact exists_57 hc1 hc2
  · exact exists_58 hc1 hc2
  · exact exists_59 hc1 hc2
  · exact exists_60 hc1 hc2
  · exact exists_61 hc1 hc2
  · exact exists_62 hc1 hc2
  · exact exists_63 hc1 hc2
  · exact exists_64 hc1 hc2
  · exact exists_65 hc1 hc2
  · exact exists_66 hc1 hc2
  · exact exists_67 hc1 hc2
  · exact exists_68 hc1 hc2
  · exact exists_69 hc1 hc2
  · exact exists_70 hc1 hc2
  · exact exists_71 hc1 hc2
private theorem exists_block_72_91 (n : ℕ) (hlo : 72 ≤ n) (hhi : n ≤ 91) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_72 hc1 hc2
  · exact exists_73 hc1 hc2
  · exact exists_74 hc1 hc2
  · exact exists_75 hc1 hc2
  · exact exists_76 hc1 hc2
  · exact exists_77 hc1 hc2
  · exact exists_78 hc1 hc2
  · exact exists_79 hc1 hc2
  · exact exists_80 hc1 hc2
  · exact exists_81 hc1 hc2
  · exact exists_82 hc1 hc2
  · exact exists_83 hc1 hc2
  · exact exists_84 hc1 hc2
  · exact exists_85 hc1 hc2
  · exact exists_86 hc1 hc2
  · exact exists_87 hc1 hc2
  · exact exists_88 hc1 hc2
  · exact exists_89 hc1 hc2
  · exact exists_90 hc1 hc2
  · exact exists_91 hc1 hc2
private theorem exists_block_92_111 (n : ℕ) (hlo : 92 ≤ n) (hhi : n ≤ 111) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_92 hc1 hc2
  · exact exists_93 hc1 hc2
  · exact exists_94 hc1 hc2
  · exact exists_95 hc1 hc2
  · exact exists_96 hc1 hc2
  · exact exists_97 hc1 hc2
  · exact exists_98 hc1 hc2
  · exact exists_99 hc1 hc2
  · exact exists_100 hc1 hc2
  · exact exists_101 hc1 hc2
  · exact exists_102 hc1 hc2
  · exact exists_103 hc1 hc2
  · exact exists_104 hc1 hc2
  · exact exists_105 hc1 hc2
  · exact exists_106 hc1 hc2
  · exact exists_107 hc1 hc2
  · exact exists_108 hc1 hc2
  · exact exists_109 hc1 hc2
  · exact exists_110 hc1 hc2
  · exact exists_111 hc1 hc2
private theorem exists_block_112_131 (n : ℕ) (hlo : 112 ≤ n) (hhi : n ≤ 131) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_112 hc1 hc2
  · exact exists_113 hc1 hc2
  · exact exists_114 hc1 hc2
  · exact exists_115 hc1 hc2
  · exact exists_116 hc1 hc2
  · exact exists_117 hc1 hc2
  · exact exists_118 hc1 hc2
  · exact exists_119 hc1 hc2
  · exact exists_120 hc1 hc2
  · exact exists_121 hc1 hc2
  · exact exists_122 hc1 hc2
  · exact exists_123 hc1 hc2
  · exact exists_124 hc1 hc2
  · exact exists_125 hc1 hc2
  · exact exists_126 hc1 hc2
  · exact exists_127 hc1 hc2
  · exact exists_128 hc1 hc2
  · exact exists_129 hc1 hc2
  · exact exists_130 hc1 hc2
  · exact exists_131 hc1 hc2
private theorem exists_block_132_151 (n : ℕ) (hlo : 132 ≤ n) (hhi : n ≤ 151) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_132 hc1 hc2
  · exact exists_133 hc1 hc2
  · exact exists_134 hc1 hc2
  · exact exists_135 hc1 hc2
  · exact exists_136 hc1 hc2
  · exact exists_137 hc1 hc2
  · exact exists_138 hc1 hc2
  · exact exists_139 hc1 hc2
  · exact exists_140 hc1 hc2
  · exact exists_141 hc1 hc2
  · exact exists_142 hc1 hc2
  · exact exists_143 hc1 hc2
  · exact exists_144 hc1 hc2
  · exact exists_145 hc1 hc2
  · exact exists_146 hc1 hc2
  · exact exists_147 hc1 hc2
  · exact exists_148 hc1 hc2
  · exact exists_149 hc1 hc2
  · exact exists_150 hc1 hc2
  · exact exists_151 hc1 hc2
private theorem exists_block_152_170 (n : ℕ) (hlo : 152 ≤ n) (hhi : n ≤ 170) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_152 hc1 hc2
  · exact exists_153 hc1 hc2
  · exact exists_154 hc1 hc2
  · exact exists_155 hc1 hc2
  · exact exists_156 hc1 hc2
  · exact exists_157 hc1 hc2
  · exact exists_158 hc1 hc2
  · exact exists_159 hc1 hc2
  · exact exists_160 hc1 hc2
  · exact exists_161 hc1 hc2
  · exact exists_162 hc1 hc2
  · exact exists_163 hc1 hc2
  · exact exists_164 hc1 hc2
  · exact exists_165 hc1 hc2
  · exact exists_166 hc1 hc2
  · exact exists_167 hc1 hc2
  · exact exists_168 hc1 hc2
  · exact exists_169 hc1 hc2
  · exact exists_170 hc1 hc2

private theorem exists_of_range (n : ℕ) (hn : 11 < n) (hN : n ≤ 170) (hc1 : Odd n) (hc2 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 32 with h32 | h32
  · exact exists_block_12_31 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h32) hc1 hc2
  rcases Nat.lt_or_ge n 52 with h52 | h52
  · exact exists_block_32_51 n h32 (Nat.lt_succ_iff.mp h52) hc1 hc2
  rcases Nat.lt_or_ge n 72 with h72 | h72
  · exact exists_block_52_71 n h52 (Nat.lt_succ_iff.mp h72) hc1 hc2
  rcases Nat.lt_or_ge n 92 with h92 | h92
  · exact exists_block_72_91 n h72 (Nat.lt_succ_iff.mp h92) hc1 hc2
  rcases Nat.lt_or_ge n 112 with h112 | h112
  · exact exists_block_92_111 n h92 (Nat.lt_succ_iff.mp h112) hc1 hc2
  rcases Nat.lt_or_ge n 132 with h132 | h132
  · exact exists_block_112_131 n h112 (Nat.lt_succ_iff.mp h132) hc1 hc2
  rcases Nat.lt_or_ge n 152 with h152 | h152
  · exact exists_block_132_151 n h132 (Nat.lt_succ_iff.mp h152) hc1 hc2
  exact exists_block_152_170 n h152 hN hc1 hc2

def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n ≤ 170 → Odd n → ¬ (n - 2).Prime →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop :=
  ∀ n : ℕ, 170 < n → Odd n → ¬ (n - 2).Prime →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hn hN hc1 hc2
  exact exists_of_range n hn hN hc1 hc2

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2.H2 := by
  intro h1 h2 n hn hc1 hc2
  rcases Nat.lt_or_ge 170 n with h | h
  · exact h2 n h hc1 hc2
  · exact h1 n (by omega) h hc1 hc2

end OMA.R_oeis_a391563_R2_H2_R1
