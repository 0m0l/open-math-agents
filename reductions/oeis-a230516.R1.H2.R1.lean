import OMAReductions.R_oeis_a230516_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1200 is a sum of three twin-pair indices a ≤ b ≤ c.
  The leftover is every n > 1200.
-/

namespace OMA.R_oeis_a230516_R1_H2_R1

open OMA.S_oeis_a230516

private theorem exists_1001 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1001 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 24, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1002 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1002 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 50, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1003 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1003 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 20, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1004 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1004 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 21, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1005 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1005 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 2, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1006 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1006 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 3, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1007 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1007 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 24, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1008 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1008 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 5, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1009 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1009 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 6, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1010 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1010 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 288, 720, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1011 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1011 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 8, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1012 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1012 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 290, 720, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1013 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1013 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 290, 720, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1014 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1014 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 38, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1015 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1015 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 188, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1016 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1016 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 188, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1017 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1017 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 41, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1018 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1018 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 15, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1019 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1019 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 15, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1020 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1020 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 2, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1021 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1021 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 3, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1022 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1022 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 3, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1023 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1023 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 5, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1024 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1024 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 6, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1025 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1025 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 6, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1026 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1026 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 8, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1027 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1027 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 24, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1028 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1028 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 24, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1029 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1029 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨5, 8, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1030 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1030 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 54, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1031 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1031 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 231, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1032 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1032 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 500, 530, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1033 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1033 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 15, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1034 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1034 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 15, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1035 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1035 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 59, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1036 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1036 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 209, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1037 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1037 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 54, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1038 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1038 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 20, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1039 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1039 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 21, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1040 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1040 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 21, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1041 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1041 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 38, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1042 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1042 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 24, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1043 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1043 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 24, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1044 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1044 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 41, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1045 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1045 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 153, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1046 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1046 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 246, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1047 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1047 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 155, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1048 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1048 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 131, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1049 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1049 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 66, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1050 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1050 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 518, 530, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1051 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1051 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 288, 761, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1052 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1052 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 288, 761, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1053 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1053 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 50, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1054 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1054 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 309, 743, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1055 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1055 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 138, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1056 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1056 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 38, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1057 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1057 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 54, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1058 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1058 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 141, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1059 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1059 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 41, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1060 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1060 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 41, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1061 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1061 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨5, 141, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1062 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1062 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 59, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1063 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1063 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 236, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1064 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1064 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 236, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1065 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1065 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 89, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1066 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1066 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 378, 686, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1067 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1067 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 378, 686, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1068 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1068 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 50, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1069 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1069 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 66, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1070 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1070 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 153, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1071 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1071 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 518, 551, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1072 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1072 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 54, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1073 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1073 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 246, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1074 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1074 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 246, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1075 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1075 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 405, 668, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1076 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1076 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 405, 668, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1077 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1077 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 59, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1078 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1078 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 59, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1079 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1079 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 453, 624, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1080 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1080 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 188, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1081 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1081 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 164, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1082 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1082 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 456, 624, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1083 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1083 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 131, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1084 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1084 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 66, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1085 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1085 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 66, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1086 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1086 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨5, 131, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1087 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1087 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨5, 66, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1088 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1088 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 288, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1089 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1089 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 288, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1090 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1090 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 138, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1091 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1091 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 138, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1092 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1092 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 89, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1093 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1093 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 141, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1094 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1094 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 141, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1095 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1095 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 203, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1096 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1096 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 351, 743, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1097 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1097 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 351, 743, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1098 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1098 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 206, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1099 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1099 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 453, 644, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1100 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1100 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 378, 720, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1101 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1101 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 209, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1102 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1102 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 2, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1103 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1103 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 3, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1104 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1104 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 101, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1105 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1105 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 5, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1106 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1106 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 6, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1107 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1107 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 89, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1108 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1108 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 8, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1109 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1109 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 309, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1110 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1110 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 218, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1111 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1111 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 218, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1112 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1112 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨5, 309, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1113 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1113 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 551, 560, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1114 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1114 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 131, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1115 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1115 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 15, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1116 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1116 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 164, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1117 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1117 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 141, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1118 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1118 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 141, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1119 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1119 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 101, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1120 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1120 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 20, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1121 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1121 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 21, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1122 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1122 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 560, 560, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1123 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1123 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 206, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1124 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1124 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 24, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1125 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1125 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 395, 728, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1126 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1126 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 209, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1127 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1127 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 405, 720, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1128 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1128 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 176, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1129 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1129 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 153, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1130 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1130 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 153, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1131 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1131 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 155, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1132 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1132 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 215, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1133 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1133 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 215, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1134 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1134 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 2, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1135 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1135 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 3, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1136 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1136 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 153, 981, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1137 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1137 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 5, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1138 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1138 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 6, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1139 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1139 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 6, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1140 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1140 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 8, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1141 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1141 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 41, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1142 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1142 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 41, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1143 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1143 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 455, 686, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1144 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1144 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 141, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1145 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1145 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 141, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1146 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1146 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 500, 644, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1147 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1147 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 15, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1148 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1148 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 231, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1149 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1149 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 131, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1150 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1150 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 50, 1098, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1151 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1151 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 351, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1152 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1152 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 20, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1153 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1153 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 2, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1154 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1154 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 3, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1155 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1155 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 203, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1156 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1156 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 5, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1157 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1157 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 6, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1158 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1158 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 155, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1159 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1159 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 8, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1160 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1160 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 8, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1161 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1161 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 209, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1162 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1162 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 209, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1163 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1163 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 246, 915, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1164 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1164 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 188, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1165 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1165 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 495, 668, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1166 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1166 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 15, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1167 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1167 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 164, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1168 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1168 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 405, 761, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1169 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1169 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 405, 761, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1170 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1170 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 38, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1171 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1171 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 20, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1172 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1172 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 21, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1173 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1173 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 41, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1174 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1174 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 41, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1175 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1175 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 24, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1176 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1176 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 530, 644, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1177 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1177 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 455, 720, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1178 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1178 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 351, 825, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1179 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1179 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 176, 1001, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1180 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1180 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 288, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1181 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1181 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 288, 890, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1182 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1182 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 50, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1183 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1183 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 231, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1184 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1184 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 231, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1185 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1185 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 209, 974, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1186 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1186 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 54, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1187 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1187 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 54, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1188 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1188 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 236, 950, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1189 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1189 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 38, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1190 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1190 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 38, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1191 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1191 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 59, 1130, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1192 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1192 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 41, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1193 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1193 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 41, 1149, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1194 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1194 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 176, 1016, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1195 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1195 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 395, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1196 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1196 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 395, 798, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1197 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1197 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 2, 1193, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1198 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1198 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 3, 1193, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1199 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1199 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨3, 3, 1193, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1200 : ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 1200 ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  ⟨2, 5, 1193, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
private theorem exists_block_1141_1160 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1160) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
private theorem exists_block_1161_1180 (n : ℕ) (hlo : 1161 ≤ n) (hhi : n ≤ 1180) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
  interval_cases n
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
private theorem exists_block_1181_1200 (n : ℕ) (hlo : 1181 ≤ n) (hhi : n ≤ 1200) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
  interval_cases n
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1200) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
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
  rcases Nat.lt_or_ge n 1161 with h1161 | h1161
  · exact exists_block_1141_1160 n h1141 (Nat.lt_succ_iff.mp h1161)
  rcases Nat.lt_or_ge n 1181 with h1181 | h1181
  · exact exists_block_1161_1180 n h1161 (Nat.lt_succ_iff.mp h1181)
  exact exists_block_1181_1200 n h1181 hN

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1200 → ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230516_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1200 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230516_R1_H2_R1
