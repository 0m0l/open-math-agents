import OMAReductions.R_OeisA227923_conjecture_4_R1
import Mathlib

/-
  Every n with 1001 < n ≤ 1151: n = x + y with x, y > 0 and 6x - 1, 12x - 1, 6y - 1, 6y + 5 prime.
  The leftover is every n > 1151.
-/

namespace OMA.R_OeisA227923_conjecture_4_R1_H2_R1

private theorem exists_1002 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1002 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1003 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1004 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1005 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1006 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1007 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1008 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1009 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1010 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1011 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1012 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1013 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1014 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1015 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1016 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1017 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1018 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨120, 898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1019 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1020 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1021 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1022 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1023 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1024 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1025 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1026 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1027 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1028 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨60, 968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1029 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1030 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1031 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨114, 917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1032 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1033 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨120, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1034 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1035 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1036 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1037 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1038 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1039 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1040 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1041 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨74, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1042 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1043 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨60, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1044 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1045 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1046 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1047 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1048 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1049 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1050 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1051 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1052 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1053 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1054 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1055 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1056 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1057 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1058 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1059 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1060 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1061 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1062 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1063 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1064 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1065 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1066 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1067 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1068 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1069 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1070 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨172, 898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1071 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1072 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1073 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1074 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1075 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1076 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1077 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨109, 968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1078 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1079 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨82, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1080 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1081 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1082 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1083 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1084 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1085 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1086 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1087 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1088 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1089 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1090 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1091 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1092 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1093 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1094 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1095 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1096 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1097 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨114, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1098 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1099 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1100 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1101 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1102 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨49, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1103 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1104 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨60, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1105 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1106 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1107 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨74, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1108 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1109 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1110 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1111 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1112 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨60, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1113 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1114 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1115 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1116 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1117 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨74, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1118 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨9, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1119 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨60, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1120 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨152, 968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1121 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨124, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1122 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1123 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨14, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1124 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨15, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1125 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1126 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1127 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨74, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1128 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨19, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1129 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1130 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨247, 883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1131 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1132 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨99, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1133 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨39, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1134 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1135 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨82, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1136 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨42, 1094, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1137 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨85, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1138 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨29, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1139 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1140 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1141 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1142 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1143 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1144 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1145 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1146 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1147 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1148 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1149 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1150 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1151 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1002_1021 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1021) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1021
private theorem exists_block_1022_1041 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1041) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1041
private theorem exists_block_1042_1061 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1061) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1061
private theorem exists_block_1062_1081 (n : ℕ) (hlo : 1062 ≤ n) (hhi : n ≤ 1081) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1081
private theorem exists_block_1082_1101 (n : ℕ) (hlo : 1082 ≤ n) (hhi : n ≤ 1101) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1101
private theorem exists_block_1102_1121 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1121) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1121
private theorem exists_block_1122_1141 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1141) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1141
private theorem exists_block_1142_1151 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1151) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 1001 < n) (hN : n ≤ 1151) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact exists_block_1002_1021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1022)
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact exists_block_1022_1041 n h1022 (Nat.lt_succ_iff.mp h1042)
  rcases Nat.lt_or_ge n 1062 with h1062 | h1062
  · exact exists_block_1042_1061 n h1042 (Nat.lt_succ_iff.mp h1062)
  rcases Nat.lt_or_ge n 1082 with h1082 | h1082
  · exact exists_block_1062_1081 n h1062 (Nat.lt_succ_iff.mp h1082)
  rcases Nat.lt_or_ge n 1102 with h1102 | h1102
  · exact exists_block_1082_1101 n h1082 (Nat.lt_succ_iff.mp h1102)
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact exists_block_1102_1121 n h1102 (Nat.lt_succ_iff.mp h1122)
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact exists_block_1122_1141 n h1122 (Nat.lt_succ_iff.mp h1142)
  exact exists_block_1142_1151 n h1142 hN

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1151 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1151 < n → n > 1 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_4_R1.H2 := by
  intro h1 h2 n hg hl
  rcases Nat.lt_or_ge 1151 n with h | h
  · exact h2 n h hg
  · exact h1 n hl h

end OMA.R_OeisA227923_conjecture_4_R1_H2_R1
