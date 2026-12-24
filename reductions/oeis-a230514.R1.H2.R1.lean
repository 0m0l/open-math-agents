import OMAReductions.R_oeis_a230514_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 satisfies the leftover claim H2 of oeis-a230514.R1, by explicit witnesses.
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a230514_R1_H2_R1

open OMA.S_oeis_a230514
private theorem exists_1001 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1001 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 48, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1002 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1002 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 50, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1003 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1003 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 153, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1004 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1004 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 501, 501, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1005 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1005 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 501, 501, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1006 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1006 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 54, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1007 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1007 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 240, 765, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1008 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1008 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 38, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1009 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1009 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 39, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1010 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1010 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 309, 699, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1011 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1011 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 59, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1012 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1012 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 126, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1013 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1013 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 246, 765, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1014 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1014 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 131, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1015 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1015 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 45, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1016 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1016 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 306, 708, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1017 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1017 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 131, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1018 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1018 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 48, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1019 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1019 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 231, 786, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1020 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1020 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 50, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1021 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1021 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 240, 779, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1022 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1022 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 471, 549, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1023 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1023 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 218, 803, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1024 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1024 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 54, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1025 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1025 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 93, 930, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1026 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1026 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 176, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1027 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1027 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 144, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1028 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1028 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 240, 786, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1029 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1029 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 59, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1030 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1030 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 144, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1031 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1031 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 231, 798, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1032 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1032 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 149, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1033 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1033 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 285, 746, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1034 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1034 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 246, 786, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1035 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1035 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 149, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1036 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1036 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 153, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1037 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1037 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 396, 639, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1038 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1038 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 396, 639, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1039 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1039 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 153, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1040 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1040 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 240, 798, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1041 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1041 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 236, 803, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1042 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1042 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 231, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1043 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1043 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 231, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1044 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1044 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 263, 779, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1045 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1045 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 93, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1046 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1046 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 246, 798, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1047 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1047 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 236, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1048 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1048 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 248, 798, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1049 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1049 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 248, 798, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1050 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1050 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨5, 236, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1051 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1051 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 240, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1052 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1052 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 285, 765, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1053 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1053 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 248, 803, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1054 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1054 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 2, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1055 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1055 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 3, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1056 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1056 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 395, 659, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1057 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1057 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 5, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1058 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1058 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 6, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1059 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1059 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 176, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1060 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1060 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 174, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1061 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1061 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 9, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1062 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1062 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 176, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1063 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1063 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 11, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1064 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1064 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 423, 639, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1065 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1065 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 380, 683, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1066 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1066 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 285, 779, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1067 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1067 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 15, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1068 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1068 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 218, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1069 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1069 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 419, 648, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1070 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1070 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 419, 648, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1071 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1071 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨5, 218, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1072 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1072 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 20, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1073 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1073 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 285, 786, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1074 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1074 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 263, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1075 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1075 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 330, 743, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1076 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1076 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 144, 930, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1077 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1077 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 144, 930, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1078 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1078 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 126, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1079 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1079 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 126, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1080 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1080 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 335, 743, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1081 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1081 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 149, 930, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1082 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1082 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 149, 930, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1083 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1083 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 131, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1084 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1084 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 306, 776, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1085 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1085 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 153, 930, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1086 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1086 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 236, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1087 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1087 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 306, 779, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1088 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1088 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 306, 779, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1089 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1089 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨5, 236, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1090 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1090 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 38, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1091 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1091 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 39, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1092 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1092 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 39, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1093 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1093 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨5, 38, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1094 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1094 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 306, 786, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1095 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1095 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 306, 786, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1096 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1096 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 126, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1097 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1097 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 45, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1098 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1098 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 248, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1099 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1099 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 449, 648, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1100 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1100 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 48, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1101 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1101 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 131, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1102 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1102 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 50, 1050, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1103 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1103 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 468, 633, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1104 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1104 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 218, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1105 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1105 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 2, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1106 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1106 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 3, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1107 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1107 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 3, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1108 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1108 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 2, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1109 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1109 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 3, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1110 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1110 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 449, 659, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1111 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1111 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 5, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1112 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1112 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 6, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1113 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1113 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 263, 848, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1114 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1114 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 11, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1115 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1115 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 9, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1116 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1116 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 335, 779, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1117 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1117 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 11, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1118 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1118 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 15, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1119 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1119 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 149, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1120 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1120 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 309, 809, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1121 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1121 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 15, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1122 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1122 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 236, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1123 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1123 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 20, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1124 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1124 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 423, 699, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1125 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1125 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 380, 743, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1126 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1126 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 20, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1127 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1127 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 20, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1128 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1128 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 176, 950, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1129 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1129 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 246, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1130 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1130 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 330, 798, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1131 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1131 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 248, 881, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1132 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1132 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 246, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1133 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1133 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 423, 708, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1134 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1134 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 248, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1135 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1135 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 2, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1136 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1136 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 3, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1137 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1137 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨3, 3, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1138 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1138 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 5, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1139 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1139 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 6, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1140 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1140 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 335, 803, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1141 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1141 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 38, 1101, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1142 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1142 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 9, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1143 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1143 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 395, 746, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1144 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1144 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 11, 1131, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1145 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1145 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 39, 1104, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1146 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1146 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 176, 968, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1147 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1147 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 2, 1143, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1148 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1148 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 3, 1143, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1149 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1149 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 263, 884, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_1150 :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1150 ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) :=
  by refine ⟨2, 5, 1143, by norm_num, by norm_num, by norm_num, by norm_num, ?s1, ?s2, ?s3⟩ <;> (unfold OMA.S_oeis_a230514.IsSophieGermain; norm_num)
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
private theorem exists_block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
private theorem exists_block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
private theorem exists_block_1081_1100 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1100) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem exists_block_1101_1120 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1120) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
private theorem exists_block_1121_1140 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1140) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
private theorem exists_block_1141_1150 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1150) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  interval_cases n
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1150) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1) := by
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact exists_block_1001_1020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021)
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact exists_block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041)
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061)
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact exists_block_1061_1080 n h1061 (Nat.lt_succ_iff.mp h1081)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1081_1100 n h1081 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact exists_block_1101_1120 n h1101 (Nat.lt_succ_iff.mp h1121)
  rcases Nat.lt_or_ge n 1141 with h1141 | h1141
  · exact exists_block_1121_1140 n h1121 (Nat.lt_succ_iff.mp h1141)
  exact exists_block_1141_1150 n h1141 hN

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230514_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230514_R1_H2_R1
