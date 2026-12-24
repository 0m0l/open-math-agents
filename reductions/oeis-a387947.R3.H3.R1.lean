import OMAReductions.R_oeis_a387947_R3
import Mathlib

/-
  Every n with 1 ≤ n ≤ 160 satisfies the leftover claim H3 of oeis-a387947.R3, by explicit witnesses.
  The leftover is every n > 160.
-/

namespace OMA.R_oeis_a387947_R3_H3_R1

private theorem exists_1 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 1 then 8 else 16)*1 ∧ 1 ∣ a*(b+a) :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_2 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 2 then 8 else 16)*2 ∧ 2 ∣ a*(b+a) :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_3 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 3 then 8 else 16)*3 ∧ 3 ∣ a*(b+a) :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_4 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 4 then 8 else 16)*4 ∧ 4 ∣ a*(b+a) :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_5 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 5 then 8 else 16)*5 ∧ 5 ∣ a*(b+a) :=
  ⟨1, 9, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_6 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 6 then 8 else 16)*6 ∧ 6 ∣ a*(b+a) :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_7 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 7 then 8 else 16)*7 ∧ 7 ∣ a*(b+a) :=
  ⟨1, 6, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_8 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 8 then 8 else 16)*8 ∧ 8 ∣ a*(b+a) :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_9 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 9 then 8 else 16)*9 ∧ 9 ∣ a*(b+a) :=
  ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_10 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 10 then 8 else 16)*10 ∧ 10 ∣ a*(b+a) :=
  ⟨1, 9, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_11 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 11 then 8 else 16)*11 ∧ 11 ∣ a*(b+a) :=
  ⟨1, 21, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_12 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 12 then 8 else 16)*12 ∧ 12 ∣ a*(b+a) :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_13 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 13 then 8 else 16)*13 ∧ 13 ∣ a*(b+a) :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_14 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 14 then 8 else 16)*14 ∧ 14 ∣ a*(b+a) :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_15 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 15 then 8 else 16)*15 ∧ 15 ∣ a*(b+a) :=
  ⟨3, 2, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_16 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 16 then 8 else 16)*16 ∧ 16 ∣ a*(b+a) :=
  ⟨1, 63, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_17 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 17 then 8 else 16)*17 ∧ 17 ∣ a*(b+a) :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_18 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 18 then 8 else 16)*18 ∧ 18 ∣ a*(b+a) :=
  ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_19 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 19 then 8 else 16)*19 ∧ 19 ∣ a*(b+a) :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_20 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 20 then 8 else 16)*20 ∧ 20 ∣ a*(b+a) :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_21 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 21 then 8 else 16)*21 ∧ 21 ∣ a*(b+a) :=
  ⟨6, 8, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_22 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 22 then 8 else 16)*22 ∧ 22 ∣ a*(b+a) :=
  ⟨1, 21, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_23 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 23 then 8 else 16)*23 ∧ 23 ∣ a*(b+a) :=
  ⟨2, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_24 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 24 then 8 else 16)*24 ∧ 24 ∣ a*(b+a) :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_25 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 25 then 8 else 16)*25 ∧ 25 ∣ a*(b+a) :=
  ⟨4, 21, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_26 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 26 then 8 else 16)*26 ∧ 26 ∣ a*(b+a) :=
  ⟨1, 51, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_27 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 27 then 8 else 16)*27 ∧ 27 ∣ a*(b+a) :=
  ⟨3, 15, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_28 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 28 then 8 else 16)*28 ∧ 28 ∣ a*(b+a) :=
  ⟨1, 111, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_29 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 29 then 8 else 16)*29 ∧ 29 ∣ a*(b+a) :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_30 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 30 then 8 else 16)*30 ∧ 30 ∣ a*(b+a) :=
  ⟨5, 1, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_31 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 31 then 8 else 16)*31 ∧ 31 ∣ a*(b+a) :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_32 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 32 then 8 else 16)*32 ∧ 32 ∣ a*(b+a) :=
  ⟨1, 63, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_33 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 33 then 8 else 16)*33 ∧ 33 ∣ a*(b+a) :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_34 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 34 then 8 else 16)*34 ∧ 34 ∣ a*(b+a) :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_35 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 35 then 8 else 16)*35 ∧ 35 ∣ a*(b+a) :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_36 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 36 then 8 else 16)*36 ∧ 36 ∣ a*(b+a) :=
  ⟨3, 9, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_37 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 37 then 8 else 16)*37 ∧ 37 ∣ a*(b+a) :=
  ⟨2, 35, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_38 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 38 then 8 else 16)*38 ∧ 38 ∣ a*(b+a) :=
  ⟨1, 189, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_39 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 39 then 8 else 16)*39 ∧ 39 ∣ a*(b+a) :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_40 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 40 then 8 else 16)*40 ∧ 40 ∣ a*(b+a) :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_41 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 41 then 8 else 16)*41 ∧ 41 ∣ a*(b+a) :=
  ⟨1, 81, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_42 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 42 then 8 else 16)*42 ∧ 42 ∣ a*(b+a) :=
  ⟨6, 8, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_43 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 43 then 8 else 16)*43 ∧ 43 ∣ a*(b+a) :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_44 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 44 then 8 else 16)*44 ∧ 44 ∣ a*(b+a) :=
  ⟨1, 219, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_45 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 45 then 8 else 16)*45 ∧ 45 ∣ a*(b+a) :=
  ⟨6, 9, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_46 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 46 then 8 else 16)*46 ∧ 46 ∣ a*(b+a) :=
  ⟨1, 321, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_47 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 47 then 8 else 16)*47 ∧ 47 ∣ a*(b+a) :=
  ⟨3, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_48 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 48 then 8 else 16)*48 ∧ 48 ∣ a*(b+a) :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_49 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 49 then 8 else 16)*49 ∧ 49 ∣ a*(b+a) :=
  ⟨1, 48, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_50 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 50 then 8 else 16)*50 ∧ 50 ∣ a*(b+a) :=
  ⟨1, 249, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_51 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 51 then 8 else 16)*51 ∧ 51 ∣ a*(b+a) :=
  ⟨3, 14, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_52 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 52 then 8 else 16)*52 ∧ 52 ∣ a*(b+a) :=
  ⟨1, 51, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_53 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 53 then 8 else 16)*53 ∧ 53 ∣ a*(b+a) :=
  ⟨3, 50, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_54 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 54 then 8 else 16)*54 ∧ 54 ∣ a*(b+a) :=
  ⟨3, 15, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_55 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 55 then 8 else 16)*55 ∧ 55 ∣ a*(b+a) :=
  ⟨1, 54, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_56 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 56 then 8 else 16)*56 ∧ 56 ∣ a*(b+a) :=
  ⟨1, 111, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_57 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 57 then 8 else 16)*57 ∧ 57 ∣ a*(b+a) :=
  ⟨3, 35, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_58 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 58 then 8 else 16)*58 ∧ 58 ∣ a*(b+a) :=
  ⟨1, 231, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_59 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 59 then 8 else 16)*59 ∧ 59 ∣ a*(b+a) :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_60 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 60 then 8 else 16)*60 ∧ 60 ∣ a*(b+a) :=
  ⟨6, 14, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_61 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 61 then 8 else 16)*61 ∧ 61 ∣ a*(b+a) :=
  ⟨3, 119, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_62 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 62 then 8 else 16)*62 ∧ 62 ∣ a*(b+a) :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_63 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 63 then 8 else 16)*63 ∧ 63 ∣ a*(b+a) :=
  ⟨6, 36, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_64 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 64 then 8 else 16)*64 ∧ 64 ∣ a*(b+a) :=
  ⟨1, 63, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_65 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 65 then 8 else 16)*65 ∧ 65 ∣ a*(b+a) :=
  ⟨5, 8, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_66 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 66 then 8 else 16)*66 ∧ 66 ∣ a*(b+a) :=
  ⟨3, 63, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_67 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 67 then 8 else 16)*67 ∧ 67 ∣ a*(b+a) :=
  ⟨2, 65, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_68 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 68 then 8 else 16)*68 ∧ 68 ∣ a*(b+a) :=
  ⟨2, 134, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_69 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 69 then 8 else 16)*69 ∧ 69 ∣ a*(b+a) :=
  ⟨3, 20, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_70 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 70 then 8 else 16)*70 ∧ 70 ∣ a*(b+a) :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_71 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 71 then 8 else 16)*71 ∧ 71 ∣ a*(b+a) :=
  ⟨3, 68, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_72 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 72 then 8 else 16)*72 ∧ 72 ∣ a*(b+a) :=
  ⟨3, 69, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_73 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 73 then 8 else 16)*73 ∧ 73 ∣ a*(b+a) :=
  ⟨5, 68, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_74 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 74 then 8 else 16)*74 ∧ 74 ∣ a*(b+a) :=
  ⟨1, 369, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_75 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 75 then 8 else 16)*75 ∧ 75 ∣ a*(b+a) :=
  ⟨6, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_76 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 76 then 8 else 16)*76 ∧ 76 ∣ a*(b+a) :=
  ⟨2, 74, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_77 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 77 then 8 else 16)*77 ∧ 77 ∣ a*(b+a) :=
  ⟨1, 153, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_78 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 78 then 8 else 16)*78 ∧ 78 ∣ a*(b+a) :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_79 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 79 then 8 else 16)*79 ∧ 79 ∣ a*(b+a) :=
  ⟨4, 75, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_80 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 80 then 8 else 16)*80 ∧ 80 ∣ a*(b+a) :=
  ⟨4, 36, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_81 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 81 then 8 else 16)*81 ∧ 81 ∣ a*(b+a) :=
  ⟨3, 105, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_82 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 82 then 8 else 16)*82 ∧ 82 ∣ a*(b+a) :=
  ⟨1, 81, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_83 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 83 then 8 else 16)*83 ∧ 83 ∣ a*(b+a) :=
  ⟨8, 158, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_84 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 84 then 8 else 16)*84 ∧ 84 ∣ a*(b+a) :=
  ⟨6, 8, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_85 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 85 then 8 else 16)*85 ∧ 85 ∣ a*(b+a) :=
  ⟨4, 81, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_86 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 86 then 8 else 16)*86 ∧ 86 ∣ a*(b+a) :=
  ⟨1, 429, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_87 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 87 then 8 else 16)*87 ∧ 87 ∣ a*(b+a) :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_88 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 88 then 8 else 16)*88 ∧ 88 ∣ a*(b+a) :=
  ⟨2, 86, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_89 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 89 then 8 else 16)*89 ∧ 89 ∣ a*(b+a) :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_90 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 90 then 8 else 16)*90 ∧ 90 ∣ a*(b+a) :=
  ⟨6, 9, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_91 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 91 then 8 else 16)*91 ∧ 91 ∣ a*(b+a) :=
  ⟨5, 86, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_92 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 92 then 8 else 16)*92 ∧ 92 ∣ a*(b+a) :=
  ⟨2, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_93 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 93 then 8 else 16)*93 ∧ 93 ∣ a*(b+a) :=
  ⟨3, 90, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_94 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 94 then 8 else 16)*94 ∧ 94 ∣ a*(b+a) :=
  ⟨2, 515, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_95 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 95 then 8 else 16)*95 ∧ 95 ∣ a*(b+a) :=
  ⟨1, 189, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_96 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 96 then 8 else 16)*96 ∧ 96 ∣ a*(b+a) :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_97 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 97 then 8 else 16)*97 ∧ 97 ∣ a*(b+a) :=
  ⟨1, 96, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_98 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 98 then 8 else 16)*98 ∧ 98 ∣ a*(b+a) :=
  ⟨2, 194, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_99 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 99 then 8 else 16)*99 ∧ 99 ∣ a*(b+a) :=
  ⟨3, 30, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_100 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 100 then 8 else 16)*100 ∧ 100 ∣ a*(b+a) :=
  ⟨4, 21, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_101 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 101 then 8 else 16)*101 ∧ 101 ∣ a*(b+a) :=
  ⟨2, 200, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_102 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 102 then 8 else 16)*102 ∧ 102 ∣ a*(b+a) :=
  ⟨3, 99, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_103 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 103 then 8 else 16)*103 ∧ 103 ∣ a*(b+a) :=
  ⟨6, 303, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_104 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 104 then 8 else 16)*104 ∧ 104 ∣ a*(b+a) :=
  ⟨2, 50, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_105 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 105 then 8 else 16)*105 ∧ 105 ∣ a*(b+a) :=
  ⟨6, 29, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_106 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 106 then 8 else 16)*106 ∧ 106 ∣ a*(b+a) :=
  ⟨1, 741, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_107 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 107 then 8 else 16)*107 ∧ 107 ∣ a*(b+a) :=
  ⟨5, 209, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_108 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 108 then 8 else 16)*108 ∧ 108 ∣ a*(b+a) :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_109 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 109 then 8 else 16)*109 ∧ 109 ∣ a*(b+a) :=
  ⟨3, 215, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_110 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 110 then 8 else 16)*110 ∧ 110 ∣ a*(b+a) :=
  ⟨1, 219, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_111 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 111 then 8 else 16)*111 ∧ 111 ∣ a*(b+a) :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_112 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 112 then 8 else 16)*112 ∧ 112 ∣ a*(b+a) :=
  ⟨1, 111, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_113 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 113 then 8 else 16)*113 ∧ 113 ∣ a*(b+a) :=
  ⟨2, 224, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_114 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 114 then 8 else 16)*114 ∧ 114 ∣ a*(b+a) :=
  ⟨3, 35, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_115 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 115 then 8 else 16)*115 ∧ 115 ∣ a*(b+a) :=
  ⟨1, 114, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_116 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 116 then 8 else 16)*116 ∧ 116 ∣ a*(b+a) :=
  ⟨1, 231, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_117 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 117 then 8 else 16)*117 ∧ 117 ∣ a*(b+a) :=
  ⟨3, 75, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_118 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 118 then 8 else 16)*118 ∧ 118 ∣ a*(b+a) :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_119 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 119 then 8 else 16)*119 ∧ 119 ∣ a*(b+a) :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_120 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 120 then 8 else 16)*120 ∧ 120 ∣ a*(b+a) :=
  ⟨6, 14, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_121 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 121 then 8 else 16)*121 ∧ 121 ∣ a*(b+a) :=
  ⟨3, 239, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_122 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 122 then 8 else 16)*122 ∧ 122 ∣ a*(b+a) :=
  ⟨1, 243, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_123 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 123 then 8 else 16)*123 ∧ 123 ∣ a*(b+a) :=
  ⟨3, 243, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_124 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 124 then 8 else 16)*124 ∧ 124 ∣ a*(b+a) :=
  ⟨2, 866, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_125 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 125 then 8 else 16)*125 ∧ 125 ∣ a*(b+a) :=
  ⟨1, 249, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_126 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 126 then 8 else 16)*126 ∧ 126 ∣ a*(b+a) :=
  ⟨6, 36, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_127 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 127 then 8 else 16)*127 ∧ 127 ∣ a*(b+a) :=
  ⟨3, 378, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_128 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 128 then 8 else 16)*128 ∧ 128 ∣ a*(b+a) :=
  ⟨1, 639, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_129 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 129 then 8 else 16)*129 ∧ 129 ∣ a*(b+a) :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_130 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 130 then 8 else 16)*130 ∧ 130 ∣ a*(b+a) :=
  ⟨4, 321, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_131 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 131 then 8 else 16)*131 ∧ 131 ∣ a*(b+a) :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_132 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 132 then 8 else 16)*132 ∧ 132 ∣ a*(b+a) :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_133 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 133 then 8 else 16)*133 ∧ 133 ∣ a*(b+a) :=
  ⟨2, 131, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_134 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 134 then 8 else 16)*134 ∧ 134 ∣ a*(b+a) :=
  ⟨2, 65, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_135 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 135 then 8 else 16)*135 ∧ 135 ∣ a*(b+a) :=
  ⟨6, 39, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_136 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 136 then 8 else 16)*136 ∧ 136 ∣ a*(b+a) :=
  ⟨1, 543, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_137 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 137 then 8 else 16)*137 ∧ 137 ∣ a*(b+a) :=
  ⟨3, 134, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_138 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 138 then 8 else 16)*138 ∧ 138 ∣ a*(b+a) :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_139 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 139 then 8 else 16)*139 ∧ 139 ∣ a*(b+a) :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_140 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 140 then 8 else 16)*140 ∧ 140 ∣ a*(b+a) :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_141 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 141 then 8 else 16)*141 ∧ 141 ∣ a*(b+a) :=
  ⟨3, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_142 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 142 then 8 else 16)*142 ∧ 142 ∣ a*(b+a) :=
  ⟨2, 779, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_143 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 143 then 8 else 16)*143 ∧ 143 ∣ a*(b+a) :=
  ⟨2, 284, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_144 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 144 then 8 else 16)*144 ∧ 144 ∣ a*(b+a) :=
  ⟨3, 525, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_145 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 145 then 8 else 16)*145 ∧ 145 ∣ a*(b+a) :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_146 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 146 then 8 else 16)*146 ∧ 146 ∣ a*(b+a) :=
  ⟨3, 873, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_147 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 147 then 8 else 16)*147 ∧ 147 ∣ a*(b+a) :=
  ⟨6, 141, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_148 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 148 then 8 else 16)*148 ∧ 148 ∣ a*(b+a) :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_149 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 149 then 8 else 16)*149 ∧ 149 ∣ a*(b+a) :=
  ⟨2, 296, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_150 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 150 then 8 else 16)*150 ∧ 150 ∣ a*(b+a) :=
  ⟨6, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_151 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 151 then 8 else 16)*151 ∧ 151 ∣ a*(b+a) :=
  ⟨5, 146, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_152 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 152 then 8 else 16)*152 ∧ 152 ∣ a*(b+a) :=
  ⟨2, 74, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_153 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 153 then 8 else 16)*153 ∧ 153 ∣ a*(b+a) :=
  ⟨3, 48, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_154 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 154 then 8 else 16)*154 ∧ 154 ∣ a*(b+a) :=
  ⟨1, 153, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_155 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 155 then 8 else 16)*155 ∧ 155 ∣ a*(b+a) :=
  ⟨5, 26, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_156 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 156 then 8 else 16)*156 ∧ 156 ∣ a*(b+a) :=
  ⟨3, 309, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_157 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 157 then 8 else 16)*157 ∧ 157 ∣ a*(b+a) :=
  ⟨1, 156, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_158 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 158 then 8 else 16)*158 ∧ 158 ∣ a*(b+a) :=
  ⟨1, 789, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_159 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 159 then 8 else 16)*159 ∧ 159 ∣ a*(b+a) :=
  ⟨3, 50, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_160 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd 160 then 8 else 16)*160 ∧ 160 ∣ a*(b+a) :=
  ⟨1, 639, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160

private theorem exists_of_range (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 160) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hn (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_160 n h141 hN

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 160 → 0 < n →
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a)

def H2 : Prop :=
  ∀ n : ℕ, 160 < n → 0 < n →
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a)

theorem H1_holds : H1 := by
  intro n hn hN hl
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3.H3 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 160 n with h | h
  · exact h2 n h hl
  · exact h1 n (by omega) h hl

end OMA.R_oeis_a387947_R3_H3_R1
