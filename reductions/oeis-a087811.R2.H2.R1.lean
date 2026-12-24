import OMAReductions.R_oeis_a087811_R2
import Mathlib

/-
  Every n with 1001 ≤ n ≤ 1150: there is a prime p with n^2 < p < n(n + 1).
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a087811_R2_H2_R1

private theorem exists_1001 : ∃ p : ℕ, p.Prime ∧ 1001 ^ 2 < p ∧ p < 1001 * (1001 + 1) :=
  ⟨1002017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p : ℕ, p.Prime ∧ 1002 ^ 2 < p ∧ p < 1002 * (1002 + 1) :=
  ⟨1004027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p : ℕ, p.Prime ∧ 1003 ^ 2 < p ∧ p < 1003 * (1003 + 1) :=
  ⟨1006021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p : ℕ, p.Prime ∧ 1004 ^ 2 < p ∧ p < 1004 * (1004 + 1) :=
  ⟨1008017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p : ℕ, p.Prime ∧ 1005 ^ 2 < p ∧ p < 1005 * (1005 + 1) :=
  ⟨1010033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p : ℕ, p.Prime ∧ 1006 ^ 2 < p ∧ p < 1006 * (1006 + 1) :=
  ⟨1012043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, p.Prime ∧ 1007 ^ 2 < p ∧ p < 1007 * (1007 + 1) :=
  ⟨1014061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, p.Prime ∧ 1008 ^ 2 < p ∧ p < 1008 * (1008 + 1) :=
  ⟨1016069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, p.Prime ∧ 1009 ^ 2 < p ∧ p < 1009 * (1009 + 1) :=
  ⟨1018091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, p.Prime ∧ 1010 ^ 2 < p ∧ p < 1010 * (1010 + 1) :=
  ⟨1020101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, p.Prime ∧ 1011 ^ 2 < p ∧ p < 1011 * (1011 + 1) :=
  ⟨1022123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, p.Prime ∧ 1012 ^ 2 < p ∧ p < 1012 * (1012 + 1) :=
  ⟨1024151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, p.Prime ∧ 1013 ^ 2 < p ∧ p < 1013 * (1013 + 1) :=
  ⟨1026197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, p.Prime ∧ 1014 ^ 2 < p ∧ p < 1014 * (1014 + 1) :=
  ⟨1028201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, p.Prime ∧ 1015 ^ 2 < p ∧ p < 1015 * (1015 + 1) :=
  ⟨1030241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, p.Prime ∧ 1016 ^ 2 < p ∧ p < 1016 * (1016 + 1) :=
  ⟨1032259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, p.Prime ∧ 1017 ^ 2 < p ∧ p < 1017 * (1017 + 1) :=
  ⟨1034309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, p.Prime ∧ 1018 ^ 2 < p ∧ p < 1018 * (1018 + 1) :=
  ⟨1036327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, p.Prime ∧ 1019 ^ 2 < p ∧ p < 1019 * (1019 + 1) :=
  ⟨1038383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, p.Prime ∧ 1020 ^ 2 < p ∧ p < 1020 * (1020 + 1) :=
  ⟨1040407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, p.Prime ∧ 1021 ^ 2 < p ∧ p < 1021 * (1021 + 1) :=
  ⟨1042451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, p.Prime ∧ 1022 ^ 2 < p ∧ p < 1022 * (1022 + 1) :=
  ⟨1044509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, p.Prime ∧ 1023 ^ 2 < p ∧ p < 1023 * (1023 + 1) :=
  ⟨1046557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, p.Prime ∧ 1024 ^ 2 < p ∧ p < 1024 * (1024 + 1) :=
  ⟨1048583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, p.Prime ∧ 1025 ^ 2 < p ∧ p < 1025 * (1025 + 1) :=
  ⟨1050631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, p.Prime ∧ 1026 ^ 2 < p ∧ p < 1026 * (1026 + 1) :=
  ⟨1052693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, p.Prime ∧ 1027 ^ 2 < p ∧ p < 1027 * (1027 + 1) :=
  ⟨1054733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, p.Prime ∧ 1028 ^ 2 < p ∧ p < 1028 * (1028 + 1) :=
  ⟨1056793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, p.Prime ∧ 1029 ^ 2 < p ∧ p < 1029 * (1029 + 1) :=
  ⟨1058861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, p.Prime ∧ 1030 ^ 2 < p ∧ p < 1030 * (1030 + 1) :=
  ⟨1060937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, p.Prime ∧ 1031 ^ 2 < p ∧ p < 1031 * (1031 + 1) :=
  ⟨1062977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, p.Prime ∧ 1032 ^ 2 < p ∧ p < 1032 * (1032 + 1) :=
  ⟨1065037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, p.Prime ∧ 1033 ^ 2 < p ∧ p < 1033 * (1033 + 1) :=
  ⟨1067137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, p.Prime ∧ 1034 ^ 2 < p ∧ p < 1034 * (1034 + 1) :=
  ⟨1069171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, p.Prime ∧ 1035 ^ 2 < p ∧ p < 1035 * (1035 + 1) :=
  ⟨1071227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, p.Prime ∧ 1036 ^ 2 < p ∧ p < 1036 * (1036 + 1) :=
  ⟨1073297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, p.Prime ∧ 1037 ^ 2 < p ∧ p < 1037 * (1037 + 1) :=
  ⟨1075391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, p.Prime ∧ 1038 ^ 2 < p ∧ p < 1038 * (1038 + 1) :=
  ⟨1077449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, p.Prime ∧ 1039 ^ 2 < p ∧ p < 1039 * (1039 + 1) :=
  ⟨1079527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, p.Prime ∧ 1040 ^ 2 < p ∧ p < 1040 * (1040 + 1) :=
  ⟨1081631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, p.Prime ∧ 1041 ^ 2 < p ∧ p < 1041 * (1041 + 1) :=
  ⟨1083689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, p.Prime ∧ 1042 ^ 2 < p ∧ p < 1042 * (1042 + 1) :=
  ⟨1085767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, p.Prime ∧ 1043 ^ 2 < p ∧ p < 1043 * (1043 + 1) :=
  ⟨1087861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, p.Prime ∧ 1044 ^ 2 < p ∧ p < 1044 * (1044 + 1) :=
  ⟨1089941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, p.Prime ∧ 1045 ^ 2 < p ∧ p < 1045 * (1045 + 1) :=
  ⟨1092041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, p.Prime ∧ 1046 ^ 2 < p ∧ p < 1046 * (1046 + 1) :=
  ⟨1094123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, p.Prime ∧ 1047 ^ 2 < p ∧ p < 1047 * (1047 + 1) :=
  ⟨1096219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, p.Prime ∧ 1048 ^ 2 < p ∧ p < 1048 * (1048 + 1) :=
  ⟨1098311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, p.Prime ∧ 1049 ^ 2 < p ∧ p < 1049 * (1049 + 1) :=
  ⟨1100419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, p.Prime ∧ 1050 ^ 2 < p ∧ p < 1050 * (1050 + 1) :=
  ⟨1102523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p : ℕ, p.Prime ∧ 1051 ^ 2 < p ∧ p < 1051 * (1051 + 1) :=
  ⟨1104613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, p.Prime ∧ 1052 ^ 2 < p ∧ p < 1052 * (1052 + 1) :=
  ⟨1106741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, p.Prime ∧ 1053 ^ 2 < p ∧ p < 1053 * (1053 + 1) :=
  ⟨1108817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, p.Prime ∧ 1054 ^ 2 < p ∧ p < 1054 * (1054 + 1) :=
  ⟨1110917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, p.Prime ∧ 1055 ^ 2 < p ∧ p < 1055 * (1055 + 1) :=
  ⟨1113029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, p.Prime ∧ 1056 ^ 2 < p ∧ p < 1056 * (1056 + 1) :=
  ⟨1115189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, p.Prime ∧ 1057 ^ 2 < p ∧ p < 1057 * (1057 + 1) :=
  ⟨1117253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, p.Prime ∧ 1058 ^ 2 < p ∧ p < 1058 * (1058 + 1) :=
  ⟨1119389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, p.Prime ∧ 1059 ^ 2 < p ∧ p < 1059 * (1059 + 1) :=
  ⟨1121509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, p.Prime ∧ 1060 ^ 2 < p ∧ p < 1060 * (1060 + 1) :=
  ⟨1123601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, p.Prime ∧ 1061 ^ 2 < p ∧ p < 1061 * (1061 + 1) :=
  ⟨1125739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, p.Prime ∧ 1062 ^ 2 < p ∧ p < 1062 * (1062 + 1) :=
  ⟨1127849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, p.Prime ∧ 1063 ^ 2 < p ∧ p < 1063 * (1063 + 1) :=
  ⟨1129991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, p.Prime ∧ 1064 ^ 2 < p ∧ p < 1064 * (1064 + 1) :=
  ⟨1132123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, p.Prime ∧ 1065 ^ 2 < p ∧ p < 1065 * (1065 + 1) :=
  ⟨1134239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, p.Prime ∧ 1066 ^ 2 < p ∧ p < 1066 * (1066 + 1) :=
  ⟨1136357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, p.Prime ∧ 1067 ^ 2 < p ∧ p < 1067 * (1067 + 1) :=
  ⟨1138519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, p.Prime ∧ 1068 ^ 2 < p ∧ p < 1068 * (1068 + 1) :=
  ⟨1140637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, p.Prime ∧ 1069 ^ 2 < p ∧ p < 1069 * (1069 + 1) :=
  ⟨1142773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, p.Prime ∧ 1070 ^ 2 < p ∧ p < 1070 * (1070 + 1) :=
  ⟨1144901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p : ℕ, p.Prime ∧ 1071 ^ 2 < p ∧ p < 1071 * (1071 + 1) :=
  ⟨1147043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, p.Prime ∧ 1072 ^ 2 < p ∧ p < 1072 * (1072 + 1) :=
  ⟨1149191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, p.Prime ∧ 1073 ^ 2 < p ∧ p < 1073 * (1073 + 1) :=
  ⟨1151333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, p.Prime ∧ 1074 ^ 2 < p ∧ p < 1074 * (1074 + 1) :=
  ⟨1153483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, p.Prime ∧ 1075 ^ 2 < p ∧ p < 1075 * (1075 + 1) :=
  ⟨1155629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, p.Prime ∧ 1076 ^ 2 < p ∧ p < 1076 * (1076 + 1) :=
  ⟨1157791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, p.Prime ∧ 1077 ^ 2 < p ∧ p < 1077 * (1077 + 1) :=
  ⟨1159967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, p.Prime ∧ 1078 ^ 2 < p ∧ p < 1078 * (1078 + 1) :=
  ⟨1162093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, p.Prime ∧ 1079 ^ 2 < p ∧ p < 1079 * (1079 + 1) :=
  ⟨1164253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, p.Prime ∧ 1080 ^ 2 < p ∧ p < 1080 * (1080 + 1) :=
  ⟨1166401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, p.Prime ∧ 1081 ^ 2 < p ∧ p < 1081 * (1081 + 1) :=
  ⟨1168619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, p.Prime ∧ 1082 ^ 2 < p ∧ p < 1082 * (1082 + 1) :=
  ⟨1170727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, p.Prime ∧ 1083 ^ 2 < p ∧ p < 1083 * (1083 + 1) :=
  ⟨1172893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, p.Prime ∧ 1084 ^ 2 < p ∧ p < 1084 * (1084 + 1) :=
  ⟨1175071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, p.Prime ∧ 1085 ^ 2 < p ∧ p < 1085 * (1085 + 1) :=
  ⟨1177237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, p.Prime ∧ 1086 ^ 2 < p ∧ p < 1086 * (1086 + 1) :=
  ⟨1179403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, p.Prime ∧ 1087 ^ 2 < p ∧ p < 1087 * (1087 + 1) :=
  ⟨1181573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, p.Prime ∧ 1088 ^ 2 < p ∧ p < 1088 * (1088 + 1) :=
  ⟨1183753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, p.Prime ∧ 1089 ^ 2 < p ∧ p < 1089 * (1089 + 1) :=
  ⟨1185929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, p.Prime ∧ 1090 ^ 2 < p ∧ p < 1090 * (1090 + 1) :=
  ⟨1188149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, p.Prime ∧ 1091 ^ 2 < p ∧ p < 1091 * (1091 + 1) :=
  ⟨1190291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, p.Prime ∧ 1092 ^ 2 < p ∧ p < 1092 * (1092 + 1) :=
  ⟨1192469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, p.Prime ∧ 1093 ^ 2 < p ∧ p < 1093 * (1093 + 1) :=
  ⟨1194659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, p.Prime ∧ 1094 ^ 2 < p ∧ p < 1094 * (1094 + 1) :=
  ⟨1196837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, p.Prime ∧ 1095 ^ 2 < p ∧ p < 1095 * (1095 + 1) :=
  ⟨1199039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, p.Prime ∧ 1096 ^ 2 < p ∧ p < 1096 * (1096 + 1) :=
  ⟨1201217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, p.Prime ∧ 1097 ^ 2 < p ∧ p < 1097 * (1097 + 1) :=
  ⟨1203421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, p.Prime ∧ 1098 ^ 2 < p ∧ p < 1098 * (1098 + 1) :=
  ⟨1205609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, p.Prime ∧ 1099 ^ 2 < p ∧ p < 1099 * (1099 + 1) :=
  ⟨1207841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, p.Prime ∧ 1100 ^ 2 < p ∧ p < 1100 * (1100 + 1) :=
  ⟨1210003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, p.Prime ∧ 1101 ^ 2 < p ∧ p < 1101 * (1101 + 1) :=
  ⟨1212221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, p.Prime ∧ 1102 ^ 2 < p ∧ p < 1102 * (1102 + 1) :=
  ⟨1214407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, p.Prime ∧ 1103 ^ 2 < p ∧ p < 1103 * (1103 + 1) :=
  ⟨1216619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, p.Prime ∧ 1104 ^ 2 < p ∧ p < 1104 * (1104 + 1) :=
  ⟨1218821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, p.Prime ∧ 1105 ^ 2 < p ∧ p < 1105 * (1105 + 1) :=
  ⟨1221029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, p.Prime ∧ 1106 ^ 2 < p ∧ p < 1106 * (1106 + 1) :=
  ⟨1223237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, p.Prime ∧ 1107 ^ 2 < p ∧ p < 1107 * (1107 + 1) :=
  ⟨1225459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, p.Prime ∧ 1108 ^ 2 < p ∧ p < 1108 * (1108 + 1) :=
  ⟨1227683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, p.Prime ∧ 1109 ^ 2 < p ∧ p < 1109 * (1109 + 1) :=
  ⟨1229897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, p.Prime ∧ 1110 ^ 2 < p ∧ p < 1110 * (1110 + 1) :=
  ⟨1232171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, p.Prime ∧ 1111 ^ 2 < p ∧ p < 1111 * (1111 + 1) :=
  ⟨1234333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, p.Prime ∧ 1112 ^ 2 < p ∧ p < 1112 * (1112 + 1) :=
  ⟨1236553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, p.Prime ∧ 1113 ^ 2 < p ∧ p < 1113 * (1113 + 1) :=
  ⟨1238771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, p.Prime ∧ 1114 ^ 2 < p ∧ p < 1114 * (1114 + 1) :=
  ⟨1240999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, p.Prime ∧ 1115 ^ 2 < p ∧ p < 1115 * (1115 + 1) :=
  ⟨1243271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, p.Prime ∧ 1116 ^ 2 < p ∧ p < 1116 * (1116 + 1) :=
  ⟨1245479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, p.Prime ∧ 1117 ^ 2 < p ∧ p < 1117 * (1117 + 1) :=
  ⟨1247693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, p.Prime ∧ 1118 ^ 2 < p ∧ p < 1118 * (1118 + 1) :=
  ⟨1249939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, p.Prime ∧ 1119 ^ 2 < p ∧ p < 1119 * (1119 + 1) :=
  ⟨1252177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, p.Prime ∧ 1120 ^ 2 < p ∧ p < 1120 * (1120 + 1) :=
  ⟨1254427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, p.Prime ∧ 1121 ^ 2 < p ∧ p < 1121 * (1121 + 1) :=
  ⟨1256659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, p.Prime ∧ 1122 ^ 2 < p ∧ p < 1122 * (1122 + 1) :=
  ⟨1258889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, p.Prime ∧ 1123 ^ 2 < p ∧ p < 1123 * (1123 + 1) :=
  ⟨1261133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, p.Prime ∧ 1124 ^ 2 < p ∧ p < 1124 * (1124 + 1) :=
  ⟨1263377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, p.Prime ∧ 1125 ^ 2 < p ∧ p < 1125 * (1125 + 1) :=
  ⟨1265639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, p.Prime ∧ 1126 ^ 2 < p ∧ p < 1126 * (1126 + 1) :=
  ⟨1267883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, p.Prime ∧ 1127 ^ 2 < p ∧ p < 1127 * (1127 + 1) :=
  ⟨1270141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, p.Prime ∧ 1128 ^ 2 < p ∧ p < 1128 * (1128 + 1) :=
  ⟨1272409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, p.Prime ∧ 1129 ^ 2 < p ∧ p < 1129 * (1129 + 1) :=
  ⟨1274671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, p.Prime ∧ 1130 ^ 2 < p ∧ p < 1130 * (1130 + 1) :=
  ⟨1276903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, p.Prime ∧ 1131 ^ 2 < p ∧ p < 1131 * (1131 + 1) :=
  ⟨1279163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, p.Prime ∧ 1132 ^ 2 < p ∧ p < 1132 * (1132 + 1) :=
  ⟨1281431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, p.Prime ∧ 1133 ^ 2 < p ∧ p < 1133 * (1133 + 1) :=
  ⟨1283701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, p.Prime ∧ 1134 ^ 2 < p ∧ p < 1134 * (1134 + 1) :=
  ⟨1285969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, p.Prime ∧ 1135 ^ 2 < p ∧ p < 1135 * (1135 + 1) :=
  ⟨1288247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, p.Prime ∧ 1136 ^ 2 < p ∧ p < 1136 * (1136 + 1) :=
  ⟨1290503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, p.Prime ∧ 1137 ^ 2 < p ∧ p < 1137 * (1137 + 1) :=
  ⟨1292783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, p.Prime ∧ 1138 ^ 2 < p ∧ p < 1138 * (1138 + 1) :=
  ⟨1295051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, p.Prime ∧ 1139 ^ 2 < p ∧ p < 1139 * (1139 + 1) :=
  ⟨1297333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, p.Prime ∧ 1140 ^ 2 < p ∧ p < 1140 * (1140 + 1) :=
  ⟨1299601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, p.Prime ∧ 1141 ^ 2 < p ∧ p < 1141 * (1141 + 1) :=
  ⟨1301887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, p.Prime ∧ 1142 ^ 2 < p ∧ p < 1142 * (1142 + 1) :=
  ⟨1304167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, p.Prime ∧ 1143 ^ 2 < p ∧ p < 1143 * (1143 + 1) :=
  ⟨1306451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, p.Prime ∧ 1144 ^ 2 < p ∧ p < 1144 * (1144 + 1) :=
  ⟨1308737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, p.Prime ∧ 1145 ^ 2 < p ∧ p < 1145 * (1145 + 1) :=
  ⟨1311029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, p.Prime ∧ 1146 ^ 2 < p ∧ p < 1146 * (1146 + 1) :=
  ⟨1313317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, p.Prime ∧ 1147 ^ 2 < p ∧ p < 1147 * (1147 + 1) :=
  ⟨1315621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, p.Prime ∧ 1148 ^ 2 < p ∧ p < 1148 * (1148 + 1) :=
  ⟨1317917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, p.Prime ∧ 1149 ^ 2 < p ∧ p < 1149 * (1149 + 1) :=
  ⟨1320211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, p.Prime ∧ 1150 ^ 2 < p ∧ p < 1150 * (1150 + 1) :=
  ⟨1322501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1) := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087811_R2.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a087811_R2_H2_R1
