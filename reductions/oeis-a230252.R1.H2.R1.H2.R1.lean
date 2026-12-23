import OMAReductions.R_oeis_a230252_R1_H2_R1
import Mathlib

/-
  Every n with 1040 < n ≤ 1190 satisfies the leftover claim of oeis-a230252.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (890 < n ≤ 1040).
  The leftover is every n > 1190.
-/

namespace OMA.R_oeis_a230252_R1_H2_R1_H2_R1

private theorem exists_1041 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1041 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1042 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1043 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1044 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1045 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨155, 890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1046 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1047 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1048 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1049 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1050 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1051 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨50, 1001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1052 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1053 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1054 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨155, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1055 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1056 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1057 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 1016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1058 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨89, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1059 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1060 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1061 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1062 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1063 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1064 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1065 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨54, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1066 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1067 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1068 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1069 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1070 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1071 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1072 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1073 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1074 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1075 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1076 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1077 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1078 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1079 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1080 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1081 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1082 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1083 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1084 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1085 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1086 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1087 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 1067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1088 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1089 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1090 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1091 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1092 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1093 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1094 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1095 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1096 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1097 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1098 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1099 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1100 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1101 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1102 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1103 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1104 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1105 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1106 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1107 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1108 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1109 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1110 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1111 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1112 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1113 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1114 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨155, 959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1115 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1116 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨75, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1117 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1118 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1119 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1120 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1121 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1122 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1123 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1124 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1125 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1126 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1127 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1128 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1129 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨155, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1130 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1131 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1132 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1133 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1134 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1135 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1136 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1137 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1138 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1139 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1140 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1141 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1142 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨50, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1143 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1144 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1145 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1146 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1147 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1148 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1149 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1150 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1151 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1152 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1153 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1154 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1155 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1156 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1157 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1158 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1159 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1160 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1161 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1162 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1163 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1164 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1165 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1166 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1167 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1168 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1169 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1170 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1171 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1172 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨54, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1173 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨75, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1174 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 1133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1175 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1176 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨69, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1177 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1178 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1179 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1180 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨50, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1181 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 1148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1182 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1183 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1184 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1185 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1186 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1187 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1188 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1189 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1190 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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
private theorem exists_block_1181_1190 (n : ℕ) (hlo : 1181 ≤ n) (hhi : n ≤ 1190) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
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

private theorem exists_of_range (n : ℕ) (hn : 1040 < n) (hN : n ≤ 1190) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1061)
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
  exact exists_block_1181_1190 n h1181 hN

def H1 : Prop :=
  ∀ n : ℕ, 1040 < n → n ≤ 1190 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1190 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230252_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 1190 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a230252_R1_H2_R1_H2_R1
