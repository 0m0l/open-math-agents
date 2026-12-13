import OMAReductions.R_oeis_a020735_R1
import Mathlib

/-
  Every odd n with 1004 < n ≤ 1154 is m² + m + p for some prime p.
  The leftover is the same claim for every odd n > 1154.
-/

namespace OMA.R_oeis_a020735_R1_H2_R1

private theorem exists_1005 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1005 = m ^ 2 + m + p := by
  refine ⟨13, 823, by norm_num, by decide⟩
private theorem exists_1006 (hodd : 1006 % 2 = 1) (h5 : 5 ≤ 1006) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1006 = m ^ 2 + m + p := by
  omega
private theorem exists_1007 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1007 = m ^ 2 + m + p := by
  refine ⟨5, 977, by norm_num, by decide⟩
private theorem exists_1008 (hodd : 1008 % 2 = 1) (h5 : 5 ≤ 1008) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1008 = m ^ 2 + m + p := by
  omega
private theorem exists_1009 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1009 = m ^ 2 + m + p := by
  refine ⟨0, 1009, by norm_num, by decide⟩
private theorem exists_1010 (hodd : 1010 % 2 = 1) (h5 : 5 ≤ 1010) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1010 = m ^ 2 + m + p := by
  omega
private theorem exists_1011 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1011 = m ^ 2 + m + p := by
  refine ⟨1, 1009, by norm_num, by decide⟩
private theorem exists_1012 (hodd : 1012 % 2 = 1) (h5 : 5 ≤ 1012) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1012 = m ^ 2 + m + p := by
  omega
private theorem exists_1013 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1013 = m ^ 2 + m + p := by
  refine ⟨0, 1013, by norm_num, by decide⟩
private theorem exists_1014 (hodd : 1014 % 2 = 1) (h5 : 5 ≤ 1014) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1014 = m ^ 2 + m + p := by
  omega
private theorem exists_1015 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1015 = m ^ 2 + m + p := by
  refine ⟨1, 1013, by norm_num, by decide⟩
private theorem exists_1016 (hodd : 1016 % 2 = 1) (h5 : 5 ≤ 1016) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1016 = m ^ 2 + m + p := by
  omega
private theorem exists_1017 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1017 = m ^ 2 + m + p := by
  refine ⟨4, 997, by norm_num, by decide⟩
private theorem exists_1018 (hodd : 1018 % 2 = 1) (h5 : 5 ≤ 1018) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1018 = m ^ 2 + m + p := by
  omega
private theorem exists_1019 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1019 = m ^ 2 + m + p := by
  refine ⟨0, 1019, by norm_num, by decide⟩
private theorem exists_1020 (hodd : 1020 % 2 = 1) (h5 : 5 ≤ 1020) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1020 = m ^ 2 + m + p := by
  omega
private theorem exists_1021 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1021 = m ^ 2 + m + p := by
  refine ⟨0, 1021, by norm_num, by decide⟩
private theorem exists_1022 (hodd : 1022 % 2 = 1) (h5 : 5 ≤ 1022) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1022 = m ^ 2 + m + p := by
  omega
private theorem exists_1023 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1023 = m ^ 2 + m + p := by
  refine ⟨1, 1021, by norm_num, by decide⟩
private theorem exists_1024 (hodd : 1024 % 2 = 1) (h5 : 5 ≤ 1024) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1024 = m ^ 2 + m + p := by
  omega
private theorem exists_1025 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1025 = m ^ 2 + m + p := by
  refine ⟨2, 1019, by norm_num, by decide⟩
private theorem exists_1026 (hodd : 1026 % 2 = 1) (h5 : 5 ≤ 1026) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1026 = m ^ 2 + m + p := by
  omega
private theorem exists_1027 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1027 = m ^ 2 + m + p := by
  refine ⟨2, 1021, by norm_num, by decide⟩
private theorem exists_1028 (hodd : 1028 % 2 = 1) (h5 : 5 ≤ 1028) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1028 = m ^ 2 + m + p := by
  omega
private theorem exists_1029 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1029 = m ^ 2 + m + p := by
  refine ⟨4, 1009, by norm_num, by decide⟩
private theorem exists_1030 (hodd : 1030 % 2 = 1) (h5 : 5 ≤ 1030) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1030 = m ^ 2 + m + p := by
  omega
private theorem exists_1031 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1031 = m ^ 2 + m + p := by
  refine ⟨0, 1031, by norm_num, by decide⟩
private theorem exists_1032 (hodd : 1032 % 2 = 1) (h5 : 5 ≤ 1032) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1032 = m ^ 2 + m + p := by
  omega
private theorem exists_1033 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1033 = m ^ 2 + m + p := by
  refine ⟨0, 1033, by norm_num, by decide⟩
private theorem exists_1034 (hodd : 1034 % 2 = 1) (h5 : 5 ≤ 1034) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1034 = m ^ 2 + m + p := by
  omega
private theorem exists_1035 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1035 = m ^ 2 + m + p := by
  refine ⟨1, 1033, by norm_num, by decide⟩
private theorem exists_1036 (hodd : 1036 % 2 = 1) (h5 : 5 ≤ 1036) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1036 = m ^ 2 + m + p := by
  omega
private theorem exists_1037 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1037 = m ^ 2 + m + p := by
  refine ⟨2, 1031, by norm_num, by decide⟩
private theorem exists_1038 (hodd : 1038 % 2 = 1) (h5 : 5 ≤ 1038) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1038 = m ^ 2 + m + p := by
  omega
private theorem exists_1039 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1039 = m ^ 2 + m + p := by
  refine ⟨0, 1039, by norm_num, by decide⟩
private theorem exists_1040 (hodd : 1040 % 2 = 1) (h5 : 5 ≤ 1040) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1040 = m ^ 2 + m + p := by
  omega
private theorem exists_1041 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1041 = m ^ 2 + m + p := by
  refine ⟨1, 1039, by norm_num, by decide⟩
private theorem exists_1042 (hodd : 1042 % 2 = 1) (h5 : 5 ≤ 1042) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1042 = m ^ 2 + m + p := by
  omega
private theorem exists_1043 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1043 = m ^ 2 + m + p := by
  refine ⟨3, 1031, by norm_num, by decide⟩
private theorem exists_1044 (hodd : 1044 % 2 = 1) (h5 : 5 ≤ 1044) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1044 = m ^ 2 + m + p := by
  omega
private theorem exists_1045 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1045 = m ^ 2 + m + p := by
  refine ⟨2, 1039, by norm_num, by decide⟩
private theorem exists_1046 (hodd : 1046 % 2 = 1) (h5 : 5 ≤ 1046) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1046 = m ^ 2 + m + p := by
  omega
private theorem exists_1047 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1047 = m ^ 2 + m + p := by
  refine ⟨7, 991, by norm_num, by decide⟩
private theorem exists_1048 (hodd : 1048 % 2 = 1) (h5 : 5 ≤ 1048) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1048 = m ^ 2 + m + p := by
  omega
private theorem exists_1049 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1049 = m ^ 2 + m + p := by
  refine ⟨0, 1049, by norm_num, by decide⟩
private theorem exists_1050 (hodd : 1050 % 2 = 1) (h5 : 5 ≤ 1050) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1050 = m ^ 2 + m + p := by
  omega
private theorem exists_1051 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1051 = m ^ 2 + m + p := by
  refine ⟨0, 1051, by norm_num, by decide⟩
private theorem exists_1052 (hodd : 1052 % 2 = 1) (h5 : 5 ≤ 1052) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1052 = m ^ 2 + m + p := by
  omega
private theorem exists_1053 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1053 = m ^ 2 + m + p := by
  refine ⟨1, 1051, by norm_num, by decide⟩
private theorem exists_1054 (hodd : 1054 % 2 = 1) (h5 : 5 ≤ 1054) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1054 = m ^ 2 + m + p := by
  omega
private theorem exists_1055 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1055 = m ^ 2 + m + p := by
  refine ⟨2, 1049, by norm_num, by decide⟩
private theorem exists_1056 (hodd : 1056 % 2 = 1) (h5 : 5 ≤ 1056) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1056 = m ^ 2 + m + p := by
  omega
private theorem exists_1057 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1057 = m ^ 2 + m + p := by
  refine ⟨2, 1051, by norm_num, by decide⟩
private theorem exists_1058 (hodd : 1058 % 2 = 1) (h5 : 5 ≤ 1058) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1058 = m ^ 2 + m + p := by
  omega
private theorem exists_1059 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1059 = m ^ 2 + m + p := by
  refine ⟨4, 1039, by norm_num, by decide⟩
private theorem exists_1060 (hodd : 1060 % 2 = 1) (h5 : 5 ≤ 1060) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1060 = m ^ 2 + m + p := by
  omega
private theorem exists_1061 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1061 = m ^ 2 + m + p := by
  refine ⟨0, 1061, by norm_num, by decide⟩
private theorem exists_1062 (hodd : 1062 % 2 = 1) (h5 : 5 ≤ 1062) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1062 = m ^ 2 + m + p := by
  omega
private theorem exists_1063 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1063 = m ^ 2 + m + p := by
  refine ⟨0, 1063, by norm_num, by decide⟩
private theorem exists_1064 (hodd : 1064 % 2 = 1) (h5 : 5 ≤ 1064) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1064 = m ^ 2 + m + p := by
  omega
private theorem exists_1065 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1065 = m ^ 2 + m + p := by
  refine ⟨1, 1063, by norm_num, by decide⟩
private theorem exists_1066 (hodd : 1066 % 2 = 1) (h5 : 5 ≤ 1066) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1066 = m ^ 2 + m + p := by
  omega
private theorem exists_1067 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1067 = m ^ 2 + m + p := by
  refine ⟨2, 1061, by norm_num, by decide⟩
private theorem exists_1068 (hodd : 1068 % 2 = 1) (h5 : 5 ≤ 1068) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1068 = m ^ 2 + m + p := by
  omega
private theorem exists_1069 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1069 = m ^ 2 + m + p := by
  refine ⟨0, 1069, by norm_num, by decide⟩
private theorem exists_1070 (hodd : 1070 % 2 = 1) (h5 : 5 ≤ 1070) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1070 = m ^ 2 + m + p := by
  omega
private theorem exists_1071 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1071 = m ^ 2 + m + p := by
  refine ⟨1, 1069, by norm_num, by decide⟩
private theorem exists_1072 (hodd : 1072 % 2 = 1) (h5 : 5 ≤ 1072) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1072 = m ^ 2 + m + p := by
  omega
private theorem exists_1073 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1073 = m ^ 2 + m + p := by
  refine ⟨3, 1061, by norm_num, by decide⟩
private theorem exists_1074 (hodd : 1074 % 2 = 1) (h5 : 5 ≤ 1074) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1074 = m ^ 2 + m + p := by
  omega
private theorem exists_1075 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1075 = m ^ 2 + m + p := by
  refine ⟨2, 1069, by norm_num, by decide⟩
private theorem exists_1076 (hodd : 1076 % 2 = 1) (h5 : 5 ≤ 1076) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1076 = m ^ 2 + m + p := by
  omega
private theorem exists_1077 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1077 = m ^ 2 + m + p := by
  refine ⟨7, 1021, by norm_num, by decide⟩
private theorem exists_1078 (hodd : 1078 % 2 = 1) (h5 : 5 ≤ 1078) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1078 = m ^ 2 + m + p := by
  omega
private theorem exists_1079 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1079 = m ^ 2 + m + p := by
  refine ⟨5, 1049, by norm_num, by decide⟩
private theorem exists_1080 (hodd : 1080 % 2 = 1) (h5 : 5 ≤ 1080) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1080 = m ^ 2 + m + p := by
  omega
private theorem exists_1081 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1081 = m ^ 2 + m + p := by
  refine ⟨3, 1069, by norm_num, by decide⟩
private theorem exists_1082 (hodd : 1082 % 2 = 1) (h5 : 5 ≤ 1082) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1082 = m ^ 2 + m + p := by
  omega
private theorem exists_1083 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1083 = m ^ 2 + m + p := by
  refine ⟨4, 1063, by norm_num, by decide⟩
private theorem exists_1084 (hodd : 1084 % 2 = 1) (h5 : 5 ≤ 1084) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1084 = m ^ 2 + m + p := by
  omega
private theorem exists_1085 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1085 = m ^ 2 + m + p := by
  refine ⟨8, 1013, by norm_num, by decide⟩
private theorem exists_1086 (hodd : 1086 % 2 = 1) (h5 : 5 ≤ 1086) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1086 = m ^ 2 + m + p := by
  omega
private theorem exists_1087 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1087 = m ^ 2 + m + p := by
  refine ⟨0, 1087, by norm_num, by decide⟩
private theorem exists_1088 (hodd : 1088 % 2 = 1) (h5 : 5 ≤ 1088) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1088 = m ^ 2 + m + p := by
  omega
private theorem exists_1089 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1089 = m ^ 2 + m + p := by
  refine ⟨1, 1087, by norm_num, by decide⟩
private theorem exists_1090 (hodd : 1090 % 2 = 1) (h5 : 5 ≤ 1090) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1090 = m ^ 2 + m + p := by
  omega
private theorem exists_1091 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1091 = m ^ 2 + m + p := by
  refine ⟨0, 1091, by norm_num, by decide⟩
private theorem exists_1092 (hodd : 1092 % 2 = 1) (h5 : 5 ≤ 1092) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1092 = m ^ 2 + m + p := by
  omega
private theorem exists_1093 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1093 = m ^ 2 + m + p := by
  refine ⟨0, 1093, by norm_num, by decide⟩
private theorem exists_1094 (hodd : 1094 % 2 = 1) (h5 : 5 ≤ 1094) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1094 = m ^ 2 + m + p := by
  omega
private theorem exists_1095 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1095 = m ^ 2 + m + p := by
  refine ⟨1, 1093, by norm_num, by decide⟩
private theorem exists_1096 (hodd : 1096 % 2 = 1) (h5 : 5 ≤ 1096) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1096 = m ^ 2 + m + p := by
  omega
private theorem exists_1097 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1097 = m ^ 2 + m + p := by
  refine ⟨0, 1097, by norm_num, by decide⟩
private theorem exists_1098 (hodd : 1098 % 2 = 1) (h5 : 5 ≤ 1098) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1098 = m ^ 2 + m + p := by
  omega
private theorem exists_1099 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1099 = m ^ 2 + m + p := by
  refine ⟨1, 1097, by norm_num, by decide⟩
private theorem exists_1100 (hodd : 1100 % 2 = 1) (h5 : 5 ≤ 1100) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1100 = m ^ 2 + m + p := by
  omega
private theorem exists_1101 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1101 = m ^ 2 + m + p := by
  refine ⟨10, 991, by norm_num, by decide⟩
private theorem exists_1102 (hodd : 1102 % 2 = 1) (h5 : 5 ≤ 1102) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1102 = m ^ 2 + m + p := by
  omega
private theorem exists_1103 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1103 = m ^ 2 + m + p := by
  refine ⟨0, 1103, by norm_num, by decide⟩
private theorem exists_1104 (hodd : 1104 % 2 = 1) (h5 : 5 ≤ 1104) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1104 = m ^ 2 + m + p := by
  omega
private theorem exists_1105 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1105 = m ^ 2 + m + p := by
  refine ⟨1, 1103, by norm_num, by decide⟩
private theorem exists_1106 (hodd : 1106 % 2 = 1) (h5 : 5 ≤ 1106) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1106 = m ^ 2 + m + p := by
  omega
private theorem exists_1107 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1107 = m ^ 2 + m + p := by
  refine ⟨4, 1087, by norm_num, by decide⟩
private theorem exists_1108 (hodd : 1108 % 2 = 1) (h5 : 5 ≤ 1108) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1108 = m ^ 2 + m + p := by
  omega
private theorem exists_1109 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1109 = m ^ 2 + m + p := by
  refine ⟨0, 1109, by norm_num, by decide⟩
private theorem exists_1110 (hodd : 1110 % 2 = 1) (h5 : 5 ≤ 1110) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1110 = m ^ 2 + m + p := by
  omega
private theorem exists_1111 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1111 = m ^ 2 + m + p := by
  refine ⟨1, 1109, by norm_num, by decide⟩
private theorem exists_1112 (hodd : 1112 % 2 = 1) (h5 : 5 ≤ 1112) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1112 = m ^ 2 + m + p := by
  omega
private theorem exists_1113 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1113 = m ^ 2 + m + p := by
  refine ⟨4, 1093, by norm_num, by decide⟩
private theorem exists_1114 (hodd : 1114 % 2 = 1) (h5 : 5 ≤ 1114) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1114 = m ^ 2 + m + p := by
  omega
private theorem exists_1115 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1115 = m ^ 2 + m + p := by
  refine ⟨2, 1109, by norm_num, by decide⟩
private theorem exists_1116 (hodd : 1116 % 2 = 1) (h5 : 5 ≤ 1116) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1116 = m ^ 2 + m + p := by
  omega
private theorem exists_1117 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1117 = m ^ 2 + m + p := by
  refine ⟨0, 1117, by norm_num, by decide⟩
private theorem exists_1118 (hodd : 1118 % 2 = 1) (h5 : 5 ≤ 1118) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1118 = m ^ 2 + m + p := by
  omega
private theorem exists_1119 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1119 = m ^ 2 + m + p := by
  refine ⟨1, 1117, by norm_num, by decide⟩
private theorem exists_1120 (hodd : 1120 % 2 = 1) (h5 : 5 ≤ 1120) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1120 = m ^ 2 + m + p := by
  omega
private theorem exists_1121 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1121 = m ^ 2 + m + p := by
  refine ⟨3, 1109, by norm_num, by decide⟩
private theorem exists_1122 (hodd : 1122 % 2 = 1) (h5 : 5 ≤ 1122) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1122 = m ^ 2 + m + p := by
  omega
private theorem exists_1123 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1123 = m ^ 2 + m + p := by
  refine ⟨0, 1123, by norm_num, by decide⟩
private theorem exists_1124 (hodd : 1124 % 2 = 1) (h5 : 5 ≤ 1124) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1124 = m ^ 2 + m + p := by
  omega
private theorem exists_1125 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1125 = m ^ 2 + m + p := by
  refine ⟨1, 1123, by norm_num, by decide⟩
private theorem exists_1126 (hodd : 1126 % 2 = 1) (h5 : 5 ≤ 1126) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1126 = m ^ 2 + m + p := by
  omega
private theorem exists_1127 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1127 = m ^ 2 + m + p := by
  refine ⟨5, 1097, by norm_num, by decide⟩
private theorem exists_1128 (hodd : 1128 % 2 = 1) (h5 : 5 ≤ 1128) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1128 = m ^ 2 + m + p := by
  omega
private theorem exists_1129 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1129 = m ^ 2 + m + p := by
  refine ⟨0, 1129, by norm_num, by decide⟩
private theorem exists_1130 (hodd : 1130 % 2 = 1) (h5 : 5 ≤ 1130) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1130 = m ^ 2 + m + p := by
  omega
private theorem exists_1131 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1131 = m ^ 2 + m + p := by
  refine ⟨1, 1129, by norm_num, by decide⟩
private theorem exists_1132 (hodd : 1132 % 2 = 1) (h5 : 5 ≤ 1132) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1132 = m ^ 2 + m + p := by
  omega
private theorem exists_1133 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1133 = m ^ 2 + m + p := by
  refine ⟨5, 1103, by norm_num, by decide⟩
private theorem exists_1134 (hodd : 1134 % 2 = 1) (h5 : 5 ≤ 1134) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1134 = m ^ 2 + m + p := by
  omega
private theorem exists_1135 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1135 = m ^ 2 + m + p := by
  refine ⟨2, 1129, by norm_num, by decide⟩
private theorem exists_1136 (hodd : 1136 % 2 = 1) (h5 : 5 ≤ 1136) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1136 = m ^ 2 + m + p := by
  omega
private theorem exists_1137 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1137 = m ^ 2 + m + p := by
  refine ⟨4, 1117, by norm_num, by decide⟩
private theorem exists_1138 (hodd : 1138 % 2 = 1) (h5 : 5 ≤ 1138) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1138 = m ^ 2 + m + p := by
  omega
private theorem exists_1139 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1139 = m ^ 2 + m + p := by
  refine ⟨5, 1109, by norm_num, by decide⟩
private theorem exists_1140 (hodd : 1140 % 2 = 1) (h5 : 5 ≤ 1140) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1140 = m ^ 2 + m + p := by
  omega
private theorem exists_1141 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1141 = m ^ 2 + m + p := by
  refine ⟨3, 1129, by norm_num, by decide⟩
private theorem exists_1142 (hodd : 1142 % 2 = 1) (h5 : 5 ≤ 1142) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1142 = m ^ 2 + m + p := by
  omega
private theorem exists_1143 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1143 = m ^ 2 + m + p := by
  refine ⟨4, 1123, by norm_num, by decide⟩
private theorem exists_1144 (hodd : 1144 % 2 = 1) (h5 : 5 ≤ 1144) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1144 = m ^ 2 + m + p := by
  omega
private theorem exists_1145 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1145 = m ^ 2 + m + p := by
  refine ⟨6, 1103, by norm_num, by decide⟩
private theorem exists_1146 (hodd : 1146 % 2 = 1) (h5 : 5 ≤ 1146) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1146 = m ^ 2 + m + p := by
  omega
private theorem exists_1147 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1147 = m ^ 2 + m + p := by
  refine ⟨5, 1117, by norm_num, by decide⟩
private theorem exists_1148 (hodd : 1148 % 2 = 1) (h5 : 5 ≤ 1148) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1148 = m ^ 2 + m + p := by
  omega
private theorem exists_1149 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1149 = m ^ 2 + m + p := by
  refine ⟨4, 1129, by norm_num, by decide⟩
private theorem exists_1150 (hodd : 1150 % 2 = 1) (h5 : 5 ≤ 1150) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1150 = m ^ 2 + m + p := by
  omega
private theorem exists_1151 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1151 = m ^ 2 + m + p := by
  refine ⟨0, 1151, by norm_num, by decide⟩
private theorem exists_1152 (hodd : 1152 % 2 = 1) (h5 : 5 ≤ 1152) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1152 = m ^ 2 + m + p := by
  omega
private theorem exists_1153 :
    ∃ m p : ℕ, Nat.Prime p ∧ 1153 = m ^ 2 + m + p := by
  refine ⟨0, 1153, by norm_num, by decide⟩
private theorem exists_1154 (hodd : 1154 % 2 = 1) (h5 : 5 ≤ 1154) :
    ∃ m p : ℕ, Nat.Prime p ∧ 1154 = m ^ 2 + m + p := by
  omega

private theorem exists_block_1005_1024 (n : ℕ) (hlo : 1005 ≤ n) (hhi : n ≤ 1024) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1005
  · exact exists_1006 hodd h5
  · exact exists_1007
  · exact exists_1008 hodd h5
  · exact exists_1009
  · exact exists_1010 hodd h5
  · exact exists_1011
  · exact exists_1012 hodd h5
  · exact exists_1013
  · exact exists_1014 hodd h5
  · exact exists_1015
  · exact exists_1016 hodd h5
  · exact exists_1017
  · exact exists_1018 hodd h5
  · exact exists_1019
  · exact exists_1020 hodd h5
  · exact exists_1021
  · exact exists_1022 hodd h5
  · exact exists_1023
  · exact exists_1024 hodd h5
private theorem exists_block_1025_1044 (n : ℕ) (hlo : 1025 ≤ n) (hhi : n ≤ 1044) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1025
  · exact exists_1026 hodd h5
  · exact exists_1027
  · exact exists_1028 hodd h5
  · exact exists_1029
  · exact exists_1030 hodd h5
  · exact exists_1031
  · exact exists_1032 hodd h5
  · exact exists_1033
  · exact exists_1034 hodd h5
  · exact exists_1035
  · exact exists_1036 hodd h5
  · exact exists_1037
  · exact exists_1038 hodd h5
  · exact exists_1039
  · exact exists_1040 hodd h5
  · exact exists_1041
  · exact exists_1042 hodd h5
  · exact exists_1043
  · exact exists_1044 hodd h5
private theorem exists_block_1045_1064 (n : ℕ) (hlo : 1045 ≤ n) (hhi : n ≤ 1064) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1045
  · exact exists_1046 hodd h5
  · exact exists_1047
  · exact exists_1048 hodd h5
  · exact exists_1049
  · exact exists_1050 hodd h5
  · exact exists_1051
  · exact exists_1052 hodd h5
  · exact exists_1053
  · exact exists_1054 hodd h5
  · exact exists_1055
  · exact exists_1056 hodd h5
  · exact exists_1057
  · exact exists_1058 hodd h5
  · exact exists_1059
  · exact exists_1060 hodd h5
  · exact exists_1061
  · exact exists_1062 hodd h5
  · exact exists_1063
  · exact exists_1064 hodd h5
private theorem exists_block_1065_1084 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1084) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1065
  · exact exists_1066 hodd h5
  · exact exists_1067
  · exact exists_1068 hodd h5
  · exact exists_1069
  · exact exists_1070 hodd h5
  · exact exists_1071
  · exact exists_1072 hodd h5
  · exact exists_1073
  · exact exists_1074 hodd h5
  · exact exists_1075
  · exact exists_1076 hodd h5
  · exact exists_1077
  · exact exists_1078 hodd h5
  · exact exists_1079
  · exact exists_1080 hodd h5
  · exact exists_1081
  · exact exists_1082 hodd h5
  · exact exists_1083
  · exact exists_1084 hodd h5
private theorem exists_block_1085_1104 (n : ℕ) (hlo : 1085 ≤ n) (hhi : n ≤ 1104) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1085
  · exact exists_1086 hodd h5
  · exact exists_1087
  · exact exists_1088 hodd h5
  · exact exists_1089
  · exact exists_1090 hodd h5
  · exact exists_1091
  · exact exists_1092 hodd h5
  · exact exists_1093
  · exact exists_1094 hodd h5
  · exact exists_1095
  · exact exists_1096 hodd h5
  · exact exists_1097
  · exact exists_1098 hodd h5
  · exact exists_1099
  · exact exists_1100 hodd h5
  · exact exists_1101
  · exact exists_1102 hodd h5
  · exact exists_1103
  · exact exists_1104 hodd h5
private theorem exists_block_1105_1124 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n ≤ 1124) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1105
  · exact exists_1106 hodd h5
  · exact exists_1107
  · exact exists_1108 hodd h5
  · exact exists_1109
  · exact exists_1110 hodd h5
  · exact exists_1111
  · exact exists_1112 hodd h5
  · exact exists_1113
  · exact exists_1114 hodd h5
  · exact exists_1115
  · exact exists_1116 hodd h5
  · exact exists_1117
  · exact exists_1118 hodd h5
  · exact exists_1119
  · exact exists_1120 hodd h5
  · exact exists_1121
  · exact exists_1122 hodd h5
  · exact exists_1123
  · exact exists_1124 hodd h5
private theorem exists_block_1125_1144 (n : ℕ) (hlo : 1125 ≤ n) (hhi : n ≤ 1144) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1125
  · exact exists_1126 hodd h5
  · exact exists_1127
  · exact exists_1128 hodd h5
  · exact exists_1129
  · exact exists_1130 hodd h5
  · exact exists_1131
  · exact exists_1132 hodd h5
  · exact exists_1133
  · exact exists_1134 hodd h5
  · exact exists_1135
  · exact exists_1136 hodd h5
  · exact exists_1137
  · exact exists_1138 hodd h5
  · exact exists_1139
  · exact exists_1140 hodd h5
  · exact exists_1141
  · exact exists_1142 hodd h5
  · exact exists_1143
  · exact exists_1144 hodd h5
private theorem exists_block_1145_1154 (n : ℕ) (hlo : 1145 ≤ n) (hhi : n ≤ 1154) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  interval_cases n
  · exact exists_1145
  · exact exists_1146 hodd h5
  · exact exists_1147
  · exact exists_1148 hodd h5
  · exact exists_1149
  · exact exists_1150 hodd h5
  · exact exists_1151
  · exact exists_1152 hodd h5
  · exact exists_1153
  · exact exists_1154 hodd h5

private theorem exists_of_range (n : ℕ) (hn : 1004 < n) (hN : n ≤ 1154) (hodd : n % 2 = 1) (h5 : 5 ≤ n) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  have hlo : 1005 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1154 := hN
  rcases Nat.lt_or_ge n 1025 with hcut1025 | hcut1025
  · exact exists_block_1005_1024 n hlo (Nat.lt_succ_iff.mp hcut1025) hodd h5
  rcases Nat.lt_or_ge n 1045 with hcut1045 | hcut1045
  · exact exists_block_1025_1044 n hcut1025 (Nat.lt_succ_iff.mp hcut1045) hodd h5
  rcases Nat.lt_or_ge n 1065 with hcut1065 | hcut1065
  · exact exists_block_1045_1064 n hcut1045 (Nat.lt_succ_iff.mp hcut1065) hodd h5
  rcases Nat.lt_or_ge n 1085 with hcut1085 | hcut1085
  · exact exists_block_1065_1084 n hcut1065 (Nat.lt_succ_iff.mp hcut1085) hodd h5
  rcases Nat.lt_or_ge n 1105 with hcut1105 | hcut1105
  · exact exists_block_1085_1104 n hcut1085 (Nat.lt_succ_iff.mp hcut1105) hodd h5
  rcases Nat.lt_or_ge n 1125 with hcut1125 | hcut1125
  · exact exists_block_1105_1124 n hcut1105 (Nat.lt_succ_iff.mp hcut1125) hodd h5
  rcases Nat.lt_or_ge n 1145 with hcut1145 | hcut1145
  · exact exists_block_1125_1144 n hcut1125 (Nat.lt_succ_iff.mp hcut1145) hodd h5
  exact exists_block_1145_1154 n hcut1145 hhi hodd h5

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 5 ≤ n → 1004 < n → n ≤ 1154 →
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 5 ≤ n → 1154 < n →
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p

theorem H1_holds : H1 := by
  intro n hodd h5 hn hN
  exact exists_of_range n hn hN hodd h5

theorem main : H1 → H2 → OMA.R_oeis_a020735_R1.H2 := by
  intro h1 h2 n hodd h5 hn
  rcases Nat.lt_or_ge 1154 n with h | h
  · exact h2 n hodd h5 h
  · exact h1 n hodd h5 hn h

end OMA.R_oeis_a020735_R1_H2_R1
