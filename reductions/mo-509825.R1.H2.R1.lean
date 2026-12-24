import OMAReductions.R_mo_509825_R1
import Mathlib

/-
  Every n with 1001 ≤ n ≤ 1150: some 0 < a, b < n with (a, b) ≠ (1, 1) have an + b and bn + a prime.
  The leftover is every n > 1150.
-/

namespace OMA.R_mo_509825_R1_H2_R1

private theorem exists_1001 : ∃ a b : ℕ, 0 < a ∧ a < 1001 ∧ 0 < b ∧ b < 1001 ∧ (a, b) ≠ (1, 1) ∧ (a * 1001 + b).Prime ∧ (b * 1001 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ a b : ℕ, 0 < a ∧ a < 1002 ∧ 0 < b ∧ b < 1002 ∧ (a, b) ≠ (1, 1) ∧ (a * 1002 + b).Prime ∧ (b * 1002 + a).Prime :=
  ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ a b : ℕ, 0 < a ∧ a < 1003 ∧ 0 < b ∧ b < 1003 ∧ (a, b) ≠ (1, 1) ∧ (a * 1003 + b).Prime ∧ (b * 1003 + a).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ a b : ℕ, 0 < a ∧ a < 1004 ∧ 0 < b ∧ b < 1004 ∧ (a, b) ≠ (1, 1) ∧ (a * 1004 + b).Prime ∧ (b * 1004 + a).Prime :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ a b : ℕ, 0 < a ∧ a < 1005 ∧ 0 < b ∧ b < 1005 ∧ (a, b) ≠ (1, 1) ∧ (a * 1005 + b).Prime ∧ (b * 1005 + a).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ a b : ℕ, 0 < a ∧ a < 1006 ∧ 0 < b ∧ b < 1006 ∧ (a, b) ≠ (1, 1) ∧ (a * 1006 + b).Prime ∧ (b * 1006 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ a b : ℕ, 0 < a ∧ a < 1007 ∧ 0 < b ∧ b < 1007 ∧ (a, b) ≠ (1, 1) ∧ (a * 1007 + b).Prime ∧ (b * 1007 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ a b : ℕ, 0 < a ∧ a < 1008 ∧ 0 < b ∧ b < 1008 ∧ (a, b) ≠ (1, 1) ∧ (a * 1008 + b).Prime ∧ (b * 1008 + a).Prime :=
  ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ a b : ℕ, 0 < a ∧ a < 1009 ∧ 0 < b ∧ b < 1009 ∧ (a, b) ≠ (1, 1) ∧ (a * 1009 + b).Prime ∧ (b * 1009 + a).Prime :=
  ⟨2, 21, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ a b : ℕ, 0 < a ∧ a < 1010 ∧ 0 < b ∧ b < 1010 ∧ (a, b) ≠ (1, 1) ∧ (a * 1010 + b).Prime ∧ (b * 1010 + a).Prime :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ a b : ℕ, 0 < a ∧ a < 1011 ∧ 0 < b ∧ b < 1011 ∧ (a, b) ≠ (1, 1) ∧ (a * 1011 + b).Prime ∧ (b * 1011 + a).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ a b : ℕ, 0 < a ∧ a < 1012 ∧ 0 < b ∧ b < 1012 ∧ (a, b) ≠ (1, 1) ∧ (a * 1012 + b).Prime ∧ (b * 1012 + a).Prime :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ a b : ℕ, 0 < a ∧ a < 1013 ∧ 0 < b ∧ b < 1013 ∧ (a, b) ≠ (1, 1) ∧ (a * 1013 + b).Prime ∧ (b * 1013 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ a b : ℕ, 0 < a ∧ a < 1014 ∧ 0 < b ∧ b < 1014 ∧ (a, b) ≠ (1, 1) ∧ (a * 1014 + b).Prime ∧ (b * 1014 + a).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ a b : ℕ, 0 < a ∧ a < 1015 ∧ 0 < b ∧ b < 1015 ∧ (a, b) ≠ (1, 1) ∧ (a * 1015 + b).Prime ∧ (b * 1015 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ a b : ℕ, 0 < a ∧ a < 1016 ∧ 0 < b ∧ b < 1016 ∧ (a, b) ≠ (1, 1) ∧ (a * 1016 + b).Prime ∧ (b * 1016 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ a b : ℕ, 0 < a ∧ a < 1017 ∧ 0 < b ∧ b < 1017 ∧ (a, b) ≠ (1, 1) ∧ (a * 1017 + b).Prime ∧ (b * 1017 + a).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ a b : ℕ, 0 < a ∧ a < 1018 ∧ 0 < b ∧ b < 1018 ∧ (a, b) ≠ (1, 1) ∧ (a * 1018 + b).Prime ∧ (b * 1018 + a).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ a b : ℕ, 0 < a ∧ a < 1019 ∧ 0 < b ∧ b < 1019 ∧ (a, b) ≠ (1, 1) ∧ (a * 1019 + b).Prime ∧ (b * 1019 + a).Prime :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ a b : ℕ, 0 < a ∧ a < 1020 ∧ 0 < b ∧ b < 1020 ∧ (a, b) ≠ (1, 1) ∧ (a * 1020 + b).Prime ∧ (b * 1020 + a).Prime :=
  ⟨7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ a b : ℕ, 0 < a ∧ a < 1021 ∧ 0 < b ∧ b < 1021 ∧ (a, b) ≠ (1, 1) ∧ (a * 1021 + b).Prime ∧ (b * 1021 + a).Prime :=
  ⟨2, 39, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ a b : ℕ, 0 < a ∧ a < 1022 ∧ 0 < b ∧ b < 1022 ∧ (a, b) ≠ (1, 1) ∧ (a * 1022 + b).Prime ∧ (b * 1022 + a).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ a b : ℕ, 0 < a ∧ a < 1023 ∧ 0 < b ∧ b < 1023 ∧ (a, b) ≠ (1, 1) ∧ (a * 1023 + b).Prime ∧ (b * 1023 + a).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ a b : ℕ, 0 < a ∧ a < 1024 ∧ 0 < b ∧ b < 1024 ∧ (a, b) ≠ (1, 1) ∧ (a * 1024 + b).Prime ∧ (b * 1024 + a).Prime :=
  ⟨3, 47, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ a b : ℕ, 0 < a ∧ a < 1025 ∧ 0 < b ∧ b < 1025 ∧ (a, b) ≠ (1, 1) ∧ (a * 1025 + b).Prime ∧ (b * 1025 + a).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ a b : ℕ, 0 < a ∧ a < 1026 ∧ 0 < b ∧ b < 1026 ∧ (a, b) ≠ (1, 1) ∧ (a * 1026 + b).Prime ∧ (b * 1026 + a).Prime :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ a b : ℕ, 0 < a ∧ a < 1027 ∧ 0 < b ∧ b < 1027 ∧ (a, b) ≠ (1, 1) ∧ (a * 1027 + b).Prime ∧ (b * 1027 + a).Prime :=
  ⟨2, 33, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ a b : ℕ, 0 < a ∧ a < 1028 ∧ 0 < b ∧ b < 1028 ∧ (a, b) ≠ (1, 1) ∧ (a * 1028 + b).Prime ∧ (b * 1028 + a).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ a b : ℕ, 0 < a ∧ a < 1029 ∧ 0 < b ∧ b < 1029 ∧ (a, b) ≠ (1, 1) ∧ (a * 1029 + b).Prime ∧ (b * 1029 + a).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ a b : ℕ, 0 < a ∧ a < 1030 ∧ 0 < b ∧ b < 1030 ∧ (a, b) ≠ (1, 1) ∧ (a * 1030 + b).Prime ∧ (b * 1030 + a).Prime :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ a b : ℕ, 0 < a ∧ a < 1031 ∧ 0 < b ∧ b < 1031 ∧ (a, b) ≠ (1, 1) ∧ (a * 1031 + b).Prime ∧ (b * 1031 + a).Prime :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ a b : ℕ, 0 < a ∧ a < 1032 ∧ 0 < b ∧ b < 1032 ∧ (a, b) ≠ (1, 1) ∧ (a * 1032 + b).Prime ∧ (b * 1032 + a).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ a b : ℕ, 0 < a ∧ a < 1033 ∧ 0 < b ∧ b < 1033 ∧ (a, b) ≠ (1, 1) ∧ (a * 1033 + b).Prime ∧ (b * 1033 + a).Prime :=
  ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ a b : ℕ, 0 < a ∧ a < 1034 ∧ 0 < b ∧ b < 1034 ∧ (a, b) ≠ (1, 1) ∧ (a * 1034 + b).Prime ∧ (b * 1034 + a).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ a b : ℕ, 0 < a ∧ a < 1035 ∧ 0 < b ∧ b < 1035 ∧ (a, b) ≠ (1, 1) ∧ (a * 1035 + b).Prime ∧ (b * 1035 + a).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ a b : ℕ, 0 < a ∧ a < 1036 ∧ 0 < b ∧ b < 1036 ∧ (a, b) ≠ (1, 1) ∧ (a * 1036 + b).Prime ∧ (b * 1036 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ a b : ℕ, 0 < a ∧ a < 1037 ∧ 0 < b ∧ b < 1037 ∧ (a, b) ≠ (1, 1) ∧ (a * 1037 + b).Prime ∧ (b * 1037 + a).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ a b : ℕ, 0 < a ∧ a < 1038 ∧ 0 < b ∧ b < 1038 ∧ (a, b) ≠ (1, 1) ∧ (a * 1038 + b).Prime ∧ (b * 1038 + a).Prime :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ a b : ℕ, 0 < a ∧ a < 1039 ∧ 0 < b ∧ b < 1039 ∧ (a, b) ≠ (1, 1) ∧ (a * 1039 + b).Prime ∧ (b * 1039 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ a b : ℕ, 0 < a ∧ a < 1040 ∧ 0 < b ∧ b < 1040 ∧ (a, b) ≠ (1, 1) ∧ (a * 1040 + b).Prime ∧ (b * 1040 + a).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ a b : ℕ, 0 < a ∧ a < 1041 ∧ 0 < b ∧ b < 1041 ∧ (a, b) ≠ (1, 1) ∧ (a * 1041 + b).Prime ∧ (b * 1041 + a).Prime :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ a b : ℕ, 0 < a ∧ a < 1042 ∧ 0 < b ∧ b < 1042 ∧ (a, b) ≠ (1, 1) ∧ (a * 1042 + b).Prime ∧ (b * 1042 + a).Prime :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ a b : ℕ, 0 < a ∧ a < 1043 ∧ 0 < b ∧ b < 1043 ∧ (a, b) ≠ (1, 1) ∧ (a * 1043 + b).Prime ∧ (b * 1043 + a).Prime :=
  ⟨2, 27, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ a b : ℕ, 0 < a ∧ a < 1044 ∧ 0 < b ∧ b < 1044 ∧ (a, b) ≠ (1, 1) ∧ (a * 1044 + b).Prime ∧ (b * 1044 + a).Prime :=
  ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ a b : ℕ, 0 < a ∧ a < 1045 ∧ 0 < b ∧ b < 1045 ∧ (a, b) ≠ (1, 1) ∧ (a * 1045 + b).Prime ∧ (b * 1045 + a).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ a b : ℕ, 0 < a ∧ a < 1046 ∧ 0 < b ∧ b < 1046 ∧ (a, b) ≠ (1, 1) ∧ (a * 1046 + b).Prime ∧ (b * 1046 + a).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ a b : ℕ, 0 < a ∧ a < 1047 ∧ 0 < b ∧ b < 1047 ∧ (a, b) ≠ (1, 1) ∧ (a * 1047 + b).Prime ∧ (b * 1047 + a).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ a b : ℕ, 0 < a ∧ a < 1048 ∧ 0 < b ∧ b < 1048 ∧ (a, b) ≠ (1, 1) ∧ (a * 1048 + b).Prime ∧ (b * 1048 + a).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ a b : ℕ, 0 < a ∧ a < 1049 ∧ 0 < b ∧ b < 1049 ∧ (a, b) ≠ (1, 1) ∧ (a * 1049 + b).Prime ∧ (b * 1049 + a).Prime :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ a b : ℕ, 0 < a ∧ a < 1050 ∧ 0 < b ∧ b < 1050 ∧ (a, b) ≠ (1, 1) ∧ (a * 1050 + b).Prime ∧ (b * 1050 + a).Prime :=
  ⟨11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ a b : ℕ, 0 < a ∧ a < 1051 ∧ 0 < b ∧ b < 1051 ∧ (a, b) ≠ (1, 1) ∧ (a * 1051 + b).Prime ∧ (b * 1051 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ a b : ℕ, 0 < a ∧ a < 1052 ∧ 0 < b ∧ b < 1052 ∧ (a, b) ≠ (1, 1) ∧ (a * 1052 + b).Prime ∧ (b * 1052 + a).Prime :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ a b : ℕ, 0 < a ∧ a < 1053 ∧ 0 < b ∧ b < 1053 ∧ (a, b) ≠ (1, 1) ∧ (a * 1053 + b).Prime ∧ (b * 1053 + a).Prime :=
  ⟨2, 35, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ a b : ℕ, 0 < a ∧ a < 1054 ∧ 0 < b ∧ b < 1054 ∧ (a, b) ≠ (1, 1) ∧ (a * 1054 + b).Prime ∧ (b * 1054 + a).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ a b : ℕ, 0 < a ∧ a < 1055 ∧ 0 < b ∧ b < 1055 ∧ (a, b) ≠ (1, 1) ∧ (a * 1055 + b).Prime ∧ (b * 1055 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ a b : ℕ, 0 < a ∧ a < 1056 ∧ 0 < b ∧ b < 1056 ∧ (a, b) ≠ (1, 1) ∧ (a * 1056 + b).Prime ∧ (b * 1056 + a).Prime :=
  ⟨5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ a b : ℕ, 0 < a ∧ a < 1057 ∧ 0 < b ∧ b < 1057 ∧ (a, b) ≠ (1, 1) ∧ (a * 1057 + b).Prime ∧ (b * 1057 + a).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ a b : ℕ, 0 < a ∧ a < 1058 ∧ 0 < b ∧ b < 1058 ∧ (a, b) ≠ (1, 1) ∧ (a * 1058 + b).Prime ∧ (b * 1058 + a).Prime :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ a b : ℕ, 0 < a ∧ a < 1059 ∧ 0 < b ∧ b < 1059 ∧ (a, b) ≠ (1, 1) ∧ (a * 1059 + b).Prime ∧ (b * 1059 + a).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ a b : ℕ, 0 < a ∧ a < 1060 ∧ 0 < b ∧ b < 1060 ∧ (a, b) ≠ (1, 1) ∧ (a * 1060 + b).Prime ∧ (b * 1060 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ a b : ℕ, 0 < a ∧ a < 1061 ∧ 0 < b ∧ b < 1061 ∧ (a, b) ≠ (1, 1) ∧ (a * 1061 + b).Prime ∧ (b * 1061 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ a b : ℕ, 0 < a ∧ a < 1062 ∧ 0 < b ∧ b < 1062 ∧ (a, b) ≠ (1, 1) ∧ (a * 1062 + b).Prime ∧ (b * 1062 + a).Prime :=
  ⟨5, 71, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ a b : ℕ, 0 < a ∧ a < 1063 ∧ 0 < b ∧ b < 1063 ∧ (a, b) ≠ (1, 1) ∧ (a * 1063 + b).Prime ∧ (b * 1063 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ a b : ℕ, 0 < a ∧ a < 1064 ∧ 0 < b ∧ b < 1064 ∧ (a, b) ≠ (1, 1) ∧ (a * 1064 + b).Prime ∧ (b * 1064 + a).Prime :=
  ⟨3, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ a b : ℕ, 0 < a ∧ a < 1065 ∧ 0 < b ∧ b < 1065 ∧ (a, b) ≠ (1, 1) ∧ (a * 1065 + b).Prime ∧ (b * 1065 + a).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ a b : ℕ, 0 < a ∧ a < 1066 ∧ 0 < b ∧ b < 1066 ∧ (a, b) ≠ (1, 1) ∧ (a * 1066 + b).Prime ∧ (b * 1066 + a).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ a b : ℕ, 0 < a ∧ a < 1067 ∧ 0 < b ∧ b < 1067 ∧ (a, b) ≠ (1, 1) ∧ (a * 1067 + b).Prime ∧ (b * 1067 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ a b : ℕ, 0 < a ∧ a < 1068 ∧ 0 < b ∧ b < 1068 ∧ (a, b) ≠ (1, 1) ∧ (a * 1068 + b).Prime ∧ (b * 1068 + a).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ a b : ℕ, 0 < a ∧ a < 1069 ∧ 0 < b ∧ b < 1069 ∧ (a, b) ≠ (1, 1) ∧ (a * 1069 + b).Prime ∧ (b * 1069 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ a b : ℕ, 0 < a ∧ a < 1070 ∧ 0 < b ∧ b < 1070 ∧ (a, b) ≠ (1, 1) ∧ (a * 1070 + b).Prime ∧ (b * 1070 + a).Prime :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ a b : ℕ, 0 < a ∧ a < 1071 ∧ 0 < b ∧ b < 1071 ∧ (a, b) ≠ (1, 1) ∧ (a * 1071 + b).Prime ∧ (b * 1071 + a).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ a b : ℕ, 0 < a ∧ a < 1072 ∧ 0 < b ∧ b < 1072 ∧ (a, b) ≠ (1, 1) ∧ (a * 1072 + b).Prime ∧ (b * 1072 + a).Prime :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ a b : ℕ, 0 < a ∧ a < 1073 ∧ 0 < b ∧ b < 1073 ∧ (a, b) ≠ (1, 1) ∧ (a * 1073 + b).Prime ∧ (b * 1073 + a).Prime :=
  ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ a b : ℕ, 0 < a ∧ a < 1074 ∧ 0 < b ∧ b < 1074 ∧ (a, b) ≠ (1, 1) ∧ (a * 1074 + b).Prime ∧ (b * 1074 + a).Prime :=
  ⟨5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ a b : ℕ, 0 < a ∧ a < 1075 ∧ 0 < b ∧ b < 1075 ∧ (a, b) ≠ (1, 1) ∧ (a * 1075 + b).Prime ∧ (b * 1075 + a).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ a b : ℕ, 0 < a ∧ a < 1076 ∧ 0 < b ∧ b < 1076 ∧ (a, b) ≠ (1, 1) ∧ (a * 1076 + b).Prime ∧ (b * 1076 + a).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ a b : ℕ, 0 < a ∧ a < 1077 ∧ 0 < b ∧ b < 1077 ∧ (a, b) ≠ (1, 1) ∧ (a * 1077 + b).Prime ∧ (b * 1077 + a).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ a b : ℕ, 0 < a ∧ a < 1078 ∧ 0 < b ∧ b < 1078 ∧ (a, b) ≠ (1, 1) ∧ (a * 1078 + b).Prime ∧ (b * 1078 + a).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ a b : ℕ, 0 < a ∧ a < 1079 ∧ 0 < b ∧ b < 1079 ∧ (a, b) ≠ (1, 1) ∧ (a * 1079 + b).Prime ∧ (b * 1079 + a).Prime :=
  ⟨2, 63, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ a b : ℕ, 0 < a ∧ a < 1080 ∧ 0 < b ∧ b < 1080 ∧ (a, b) ≠ (1, 1) ∧ (a * 1080 + b).Prime ∧ (b * 1080 + a).Prime :=
  ⟨7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ a b : ℕ, 0 < a ∧ a < 1081 ∧ 0 < b ∧ b < 1081 ∧ (a, b) ≠ (1, 1) ∧ (a * 1081 + b).Prime ∧ (b * 1081 + a).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ a b : ℕ, 0 < a ∧ a < 1082 ∧ 0 < b ∧ b < 1082 ∧ (a, b) ≠ (1, 1) ∧ (a * 1082 + b).Prime ∧ (b * 1082 + a).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ a b : ℕ, 0 < a ∧ a < 1083 ∧ 0 < b ∧ b < 1083 ∧ (a, b) ≠ (1, 1) ∧ (a * 1083 + b).Prime ∧ (b * 1083 + a).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ a b : ℕ, 0 < a ∧ a < 1084 ∧ 0 < b ∧ b < 1084 ∧ (a, b) ≠ (1, 1) ∧ (a * 1084 + b).Prime ∧ (b * 1084 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ a b : ℕ, 0 < a ∧ a < 1085 ∧ 0 < b ∧ b < 1085 ∧ (a, b) ≠ (1, 1) ∧ (a * 1085 + b).Prime ∧ (b * 1085 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ a b : ℕ, 0 < a ∧ a < 1086 ∧ 0 < b ∧ b < 1086 ∧ (a, b) ≠ (1, 1) ∧ (a * 1086 + b).Prime ∧ (b * 1086 + a).Prime :=
  ⟨5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ a b : ℕ, 0 < a ∧ a < 1087 ∧ 0 < b ∧ b < 1087 ∧ (a, b) ≠ (1, 1) ∧ (a * 1087 + b).Prime ∧ (b * 1087 + a).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ a b : ℕ, 0 < a ∧ a < 1088 ∧ 0 < b ∧ b < 1088 ∧ (a, b) ≠ (1, 1) ∧ (a * 1088 + b).Prime ∧ (b * 1088 + a).Prime :=
  ⟨3, 35, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ a b : ℕ, 0 < a ∧ a < 1089 ∧ 0 < b ∧ b < 1089 ∧ (a, b) ≠ (1, 1) ∧ (a * 1089 + b).Prime ∧ (b * 1089 + a).Prime :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ a b : ℕ, 0 < a ∧ a < 1090 ∧ 0 < b ∧ b < 1090 ∧ (a, b) ≠ (1, 1) ∧ (a * 1090 + b).Prime ∧ (b * 1090 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ a b : ℕ, 0 < a ∧ a < 1091 ∧ 0 < b ∧ b < 1091 ∧ (a, b) ≠ (1, 1) ∧ (a * 1091 + b).Prime ∧ (b * 1091 + a).Prime :=
  ⟨2, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ a b : ℕ, 0 < a ∧ a < 1092 ∧ 0 < b ∧ b < 1092 ∧ (a, b) ≠ (1, 1) ∧ (a * 1092 + b).Prime ∧ (b * 1092 + a).Prime :=
  ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ a b : ℕ, 0 < a ∧ a < 1093 ∧ 0 < b ∧ b < 1093 ∧ (a, b) ≠ (1, 1) ∧ (a * 1093 + b).Prime ∧ (b * 1093 + a).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ a b : ℕ, 0 < a ∧ a < 1094 ∧ 0 < b ∧ b < 1094 ∧ (a, b) ≠ (1, 1) ∧ (a * 1094 + b).Prime ∧ (b * 1094 + a).Prime :=
  ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ a b : ℕ, 0 < a ∧ a < 1095 ∧ 0 < b ∧ b < 1095 ∧ (a, b) ≠ (1, 1) ∧ (a * 1095 + b).Prime ∧ (b * 1095 + a).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ a b : ℕ, 0 < a ∧ a < 1096 ∧ 0 < b ∧ b < 1096 ∧ (a, b) ≠ (1, 1) ∧ (a * 1096 + b).Prime ∧ (b * 1096 + a).Prime :=
  ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ a b : ℕ, 0 < a ∧ a < 1097 ∧ 0 < b ∧ b < 1097 ∧ (a, b) ≠ (1, 1) ∧ (a * 1097 + b).Prime ∧ (b * 1097 + a).Prime :=
  ⟨2, 45, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ a b : ℕ, 0 < a ∧ a < 1098 ∧ 0 < b ∧ b < 1098 ∧ (a, b) ≠ (1, 1) ∧ (a * 1098 + b).Prime ∧ (b * 1098 + a).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ a b : ℕ, 0 < a ∧ a < 1099 ∧ 0 < b ∧ b < 1099 ∧ (a, b) ≠ (1, 1) ∧ (a * 1099 + b).Prime ∧ (b * 1099 + a).Prime :=
  ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ a b : ℕ, 0 < a ∧ a < 1100 ∧ 0 < b ∧ b < 1100 ∧ (a, b) ≠ (1, 1) ∧ (a * 1100 + b).Prime ∧ (b * 1100 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ a b : ℕ, 0 < a ∧ a < 1101 ∧ 0 < b ∧ b < 1101 ∧ (a, b) ≠ (1, 1) ∧ (a * 1101 + b).Prime ∧ (b * 1101 + a).Prime :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ a b : ℕ, 0 < a ∧ a < 1102 ∧ 0 < b ∧ b < 1102 ∧ (a, b) ≠ (1, 1) ∧ (a * 1102 + b).Prime ∧ (b * 1102 + a).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ a b : ℕ, 0 < a ∧ a < 1103 ∧ 0 < b ∧ b < 1103 ∧ (a, b) ≠ (1, 1) ∧ (a * 1103 + b).Prime ∧ (b * 1103 + a).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ a b : ℕ, 0 < a ∧ a < 1104 ∧ 0 < b ∧ b < 1104 ∧ (a, b) ≠ (1, 1) ∧ (a * 1104 + b).Prime ∧ (b * 1104 + a).Prime :=
  ⟨5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ a b : ℕ, 0 < a ∧ a < 1105 ∧ 0 < b ∧ b < 1105 ∧ (a, b) ≠ (1, 1) ∧ (a * 1105 + b).Prime ∧ (b * 1105 + a).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ a b : ℕ, 0 < a ∧ a < 1106 ∧ 0 < b ∧ b < 1106 ∧ (a, b) ≠ (1, 1) ∧ (a * 1106 + b).Prime ∧ (b * 1106 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ a b : ℕ, 0 < a ∧ a < 1107 ∧ 0 < b ∧ b < 1107 ∧ (a, b) ≠ (1, 1) ∧ (a * 1107 + b).Prime ∧ (b * 1107 + a).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ a b : ℕ, 0 < a ∧ a < 1108 ∧ 0 < b ∧ b < 1108 ∧ (a, b) ≠ (1, 1) ∧ (a * 1108 + b).Prime ∧ (b * 1108 + a).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ a b : ℕ, 0 < a ∧ a < 1109 ∧ 0 < b ∧ b < 1109 ∧ (a, b) ≠ (1, 1) ∧ (a * 1109 + b).Prime ∧ (b * 1109 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ a b : ℕ, 0 < a ∧ a < 1110 ∧ 0 < b ∧ b < 1110 ∧ (a, b) ≠ (1, 1) ∧ (a * 1110 + b).Prime ∧ (b * 1110 + a).Prime :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ a b : ℕ, 0 < a ∧ a < 1111 ∧ 0 < b ∧ b < 1111 ∧ (a, b) ≠ (1, 1) ∧ (a * 1111 + b).Prime ∧ (b * 1111 + a).Prime :=
  ⟨2, 21, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ a b : ℕ, 0 < a ∧ a < 1112 ∧ 0 < b ∧ b < 1112 ∧ (a, b) ≠ (1, 1) ∧ (a * 1112 + b).Prime ∧ (b * 1112 + a).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ a b : ℕ, 0 < a ∧ a < 1113 ∧ 0 < b ∧ b < 1113 ∧ (a, b) ≠ (1, 1) ∧ (a * 1113 + b).Prime ∧ (b * 1113 + a).Prime :=
  ⟨2, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ a b : ℕ, 0 < a ∧ a < 1114 ∧ 0 < b ∧ b < 1114 ∧ (a, b) ≠ (1, 1) ∧ (a * 1114 + b).Prime ∧ (b * 1114 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ a b : ℕ, 0 < a ∧ a < 1115 ∧ 0 < b ∧ b < 1115 ∧ (a, b) ≠ (1, 1) ∧ (a * 1115 + b).Prime ∧ (b * 1115 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ a b : ℕ, 0 < a ∧ a < 1116 ∧ 0 < b ∧ b < 1116 ∧ (a, b) ≠ (1, 1) ∧ (a * 1116 + b).Prime ∧ (b * 1116 + a).Prime :=
  ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ a b : ℕ, 0 < a ∧ a < 1117 ∧ 0 < b ∧ b < 1117 ∧ (a, b) ≠ (1, 1) ∧ (a * 1117 + b).Prime ∧ (b * 1117 + a).Prime :=
  ⟨2, 35, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ a b : ℕ, 0 < a ∧ a < 1118 ∧ 0 < b ∧ b < 1118 ∧ (a, b) ≠ (1, 1) ∧ (a * 1118 + b).Prime ∧ (b * 1118 + a).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ a b : ℕ, 0 < a ∧ a < 1119 ∧ 0 < b ∧ b < 1119 ∧ (a, b) ≠ (1, 1) ∧ (a * 1119 + b).Prime ∧ (b * 1119 + a).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ a b : ℕ, 0 < a ∧ a < 1120 ∧ 0 < b ∧ b < 1120 ∧ (a, b) ≠ (1, 1) ∧ (a * 1120 + b).Prime ∧ (b * 1120 + a).Prime :=
  ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ a b : ℕ, 0 < a ∧ a < 1121 ∧ 0 < b ∧ b < 1121 ∧ (a, b) ≠ (1, 1) ∧ (a * 1121 + b).Prime ∧ (b * 1121 + a).Prime :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ a b : ℕ, 0 < a ∧ a < 1122 ∧ 0 < b ∧ b < 1122 ∧ (a, b) ≠ (1, 1) ∧ (a * 1122 + b).Prime ∧ (b * 1122 + a).Prime :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ a b : ℕ, 0 < a ∧ a < 1123 ∧ 0 < b ∧ b < 1123 ∧ (a, b) ≠ (1, 1) ∧ (a * 1123 + b).Prime ∧ (b * 1123 + a).Prime :=
  ⟨2, 27, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ a b : ℕ, 0 < a ∧ a < 1124 ∧ 0 < b ∧ b < 1124 ∧ (a, b) ≠ (1, 1) ∧ (a * 1124 + b).Prime ∧ (b * 1124 + a).Prime :=
  ⟨3, 35, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ a b : ℕ, 0 < a ∧ a < 1125 ∧ 0 < b ∧ b < 1125 ∧ (a, b) ≠ (1, 1) ∧ (a * 1125 + b).Prime ∧ (b * 1125 + a).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ a b : ℕ, 0 < a ∧ a < 1126 ∧ 0 < b ∧ b < 1126 ∧ (a, b) ≠ (1, 1) ∧ (a * 1126 + b).Prime ∧ (b * 1126 + a).Prime :=
  ⟨3, 55, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ a b : ℕ, 0 < a ∧ a < 1127 ∧ 0 < b ∧ b < 1127 ∧ (a, b) ≠ (1, 1) ∧ (a * 1127 + b).Prime ∧ (b * 1127 + a).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ a b : ℕ, 0 < a ∧ a < 1128 ∧ 0 < b ∧ b < 1128 ∧ (a, b) ≠ (1, 1) ∧ (a * 1128 + b).Prime ∧ (b * 1128 + a).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ a b : ℕ, 0 < a ∧ a < 1129 ∧ 0 < b ∧ b < 1129 ∧ (a, b) ≠ (1, 1) ∧ (a * 1129 + b).Prime ∧ (b * 1129 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ a b : ℕ, 0 < a ∧ a < 1130 ∧ 0 < b ∧ b < 1130 ∧ (a, b) ≠ (1, 1) ∧ (a * 1130 + b).Prime ∧ (b * 1130 + a).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ a b : ℕ, 0 < a ∧ a < 1131 ∧ 0 < b ∧ b < 1131 ∧ (a, b) ≠ (1, 1) ∧ (a * 1131 + b).Prime ∧ (b * 1131 + a).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ a b : ℕ, 0 < a ∧ a < 1132 ∧ 0 < b ∧ b < 1132 ∧ (a, b) ≠ (1, 1) ∧ (a * 1132 + b).Prime ∧ (b * 1132 + a).Prime :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ a b : ℕ, 0 < a ∧ a < 1133 ∧ 0 < b ∧ b < 1133 ∧ (a, b) ≠ (1, 1) ∧ (a * 1133 + b).Prime ∧ (b * 1133 + a).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ a b : ℕ, 0 < a ∧ a < 1134 ∧ 0 < b ∧ b < 1134 ∧ (a, b) ≠ (1, 1) ∧ (a * 1134 + b).Prime ∧ (b * 1134 + a).Prime :=
  ⟨5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ a b : ℕ, 0 < a ∧ a < 1135 ∧ 0 < b ∧ b < 1135 ∧ (a, b) ≠ (1, 1) ∧ (a * 1135 + b).Prime ∧ (b * 1135 + a).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ a b : ℕ, 0 < a ∧ a < 1136 ∧ 0 < b ∧ b < 1136 ∧ (a, b) ≠ (1, 1) ∧ (a * 1136 + b).Prime ∧ (b * 1136 + a).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ a b : ℕ, 0 < a ∧ a < 1137 ∧ 0 < b ∧ b < 1137 ∧ (a, b) ≠ (1, 1) ∧ (a * 1137 + b).Prime ∧ (b * 1137 + a).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ a b : ℕ, 0 < a ∧ a < 1138 ∧ 0 < b ∧ b < 1138 ∧ (a, b) ≠ (1, 1) ∧ (a * 1138 + b).Prime ∧ (b * 1138 + a).Prime :=
  ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ a b : ℕ, 0 < a ∧ a < 1139 ∧ 0 < b ∧ b < 1139 ∧ (a, b) ≠ (1, 1) ∧ (a * 1139 + b).Prime ∧ (b * 1139 + a).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ a b : ℕ, 0 < a ∧ a < 1140 ∧ 0 < b ∧ b < 1140 ∧ (a, b) ≠ (1, 1) ∧ (a * 1140 + b).Prime ∧ (b * 1140 + a).Prime :=
  ⟨7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ a b : ℕ, 0 < a ∧ a < 1141 ∧ 0 < b ∧ b < 1141 ∧ (a, b) ≠ (1, 1) ∧ (a * 1141 + b).Prime ∧ (b * 1141 + a).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ a b : ℕ, 0 < a ∧ a < 1142 ∧ 0 < b ∧ b < 1142 ∧ (a, b) ≠ (1, 1) ∧ (a * 1142 + b).Prime ∧ (b * 1142 + a).Prime :=
  ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ a b : ℕ, 0 < a ∧ a < 1143 ∧ 0 < b ∧ b < 1143 ∧ (a, b) ≠ (1, 1) ∧ (a * 1143 + b).Prime ∧ (b * 1143 + a).Prime :=
  ⟨2, 65, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ a b : ℕ, 0 < a ∧ a < 1144 ∧ 0 < b ∧ b < 1144 ∧ (a, b) ≠ (1, 1) ∧ (a * 1144 + b).Prime ∧ (b * 1144 + a).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ a b : ℕ, 0 < a ∧ a < 1145 ∧ 0 < b ∧ b < 1145 ∧ (a, b) ≠ (1, 1) ∧ (a * 1145 + b).Prime ∧ (b * 1145 + a).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ a b : ℕ, 0 < a ∧ a < 1146 ∧ 0 < b ∧ b < 1146 ∧ (a, b) ≠ (1, 1) ∧ (a * 1146 + b).Prime ∧ (b * 1146 + a).Prime :=
  ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ a b : ℕ, 0 < a ∧ a < 1147 ∧ 0 < b ∧ b < 1147 ∧ (a, b) ≠ (1, 1) ∧ (a * 1147 + b).Prime ∧ (b * 1147 + a).Prime :=
  ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ a b : ℕ, 0 < a ∧ a < 1148 ∧ 0 < b ∧ b < 1148 ∧ (a, b) ≠ (1, 1) ∧ (a * 1148 + b).Prime ∧ (b * 1148 + a).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ a b : ℕ, 0 < a ∧ a < 1149 ∧ 0 < b ∧ b < 1149 ∧ (a, b) ≠ (1, 1) ∧ (a * 1149 + b).Prime ∧ (b * 1149 + a).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ a b : ℕ, 0 < a ∧ a < 1150 ∧ 0 < b ∧ b < 1150 ∧ (a, b) ≠ (1, 1) ∧ (a * 1150 + b).Prime ∧ (b * 1150 + a).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
    ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_mo_509825_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_mo_509825_R1_H2_R1
