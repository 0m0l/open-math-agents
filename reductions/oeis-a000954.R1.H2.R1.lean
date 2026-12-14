import OMAReductions.R_oeis_a000954_R1
import Mathlib

/-
  Every even n with 1002 < n ≤ 1152 is a sum of two primes.
  The leftover is every even n > 1152.
-/

namespace OMA.R_oeis_a000954_R1_H2_R1

private theorem exists_1003 (he : Even 1003) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1003 :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1004 :=
  ⟨7, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : Even 1005) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1005 :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1006 :=
  ⟨23, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : Even 1007) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1007 :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1008 :=
  ⟨11, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : Even 1009) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1009 :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1010 :=
  ⟨13, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : Even 1011) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1011 :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1012 :=
  ⟨3, 1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : Even 1013) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1013 :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1014 :=
  ⟨5, 1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (he : Even 1015) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1015 :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1016 :=
  ⟨3, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : Even 1017) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1017 :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1018 :=
  ⟨5, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : Even 1019) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1019 :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1020 :=
  ⟨7, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : Even 1021) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1021 :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1022 :=
  ⟨3, 1019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : Even 1023) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1023 :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1024 :=
  ⟨3, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : Even 1025) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1025 :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1026 :=
  ⟨5, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : Even 1027) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1027 :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1028 :=
  ⟨7, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : Even 1029) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1029 :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1030 :=
  ⟨11, 1019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : Even 1031) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1031 :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1032 :=
  ⟨11, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : Even 1033) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1033 :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1034 :=
  ⟨3, 1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : Even 1035) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1035 :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1036 :=
  ⟨3, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : Even 1037) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1037 :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1038 :=
  ⟨5, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : Even 1039) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1039 :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1040 :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : Even 1041) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1041 :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1042 :=
  ⟨3, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : Even 1043) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1043 :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1044 :=
  ⟨5, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (he : Even 1045) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1045 :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1046 :=
  ⟨7, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : Even 1047) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1047 :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1048 :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : Even 1049) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1049 :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1050 :=
  ⟨11, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (he : Even 1051) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1051 :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1052 :=
  ⟨3, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : Even 1053) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1053 :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1054 :=
  ⟨3, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : Even 1055) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1055 :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1056 :=
  ⟨5, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (he : Even 1057) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1057 :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1058 :=
  ⟨7, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : Even 1059) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1059 :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1060 :=
  ⟨11, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : Even 1061) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1061 :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1062 :=
  ⟨11, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : Even 1063) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1063 :=
  absurd he (by decide)
private theorem exists_1064 (he : Even 1064) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1064 :=
  ⟨3, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (he : Even 1065) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1065 :=
  absurd he (by decide)
private theorem exists_1066 (he : Even 1066) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1066 :=
  ⟨3, 1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (he : Even 1067) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1067 :=
  absurd he (by decide)
private theorem exists_1068 (he : Even 1068) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1068 :=
  ⟨5, 1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (he : Even 1069) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1069 :=
  absurd he (by decide)
private theorem exists_1070 (he : Even 1070) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1070 :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (he : Even 1071) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1071 :=
  absurd he (by decide)
private theorem exists_1072 (he : Even 1072) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1072 :=
  ⟨3, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (he : Even 1073) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1073 :=
  absurd he (by decide)
private theorem exists_1074 (he : Even 1074) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1074 :=
  ⟨5, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : Even 1075) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1075 :=
  absurd he (by decide)
private theorem exists_1076 (he : Even 1076) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1076 :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (he : Even 1077) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1077 :=
  absurd he (by decide)
private theorem exists_1078 (he : Even 1078) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1078 :=
  ⟨17, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : Even 1079) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1079 :=
  absurd he (by decide)
private theorem exists_1080 (he : Even 1080) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1080 :=
  ⟨11, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (he : Even 1081) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1081 :=
  absurd he (by decide)
private theorem exists_1082 (he : Even 1082) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1082 :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : Even 1083) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1083 :=
  absurd he (by decide)
private theorem exists_1084 (he : Even 1084) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1084 :=
  ⟨23, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : Even 1085) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1085 :=
  absurd he (by decide)
private theorem exists_1086 (he : Even 1086) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1086 :=
  ⟨17, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : Even 1087) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1087 :=
  absurd he (by decide)
private theorem exists_1088 (he : Even 1088) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1088 :=
  ⟨19, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : Even 1089) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1089 :=
  absurd he (by decide)
private theorem exists_1090 (he : Even 1090) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1090 :=
  ⟨3, 1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (he : Even 1091) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1091 :=
  absurd he (by decide)
private theorem exists_1092 (he : Even 1092) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1092 :=
  ⟨5, 1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : Even 1093) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1093 :=
  absurd he (by decide)
private theorem exists_1094 (he : Even 1094) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1094 :=
  ⟨3, 1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : Even 1095) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1095 :=
  absurd he (by decide)
private theorem exists_1096 (he : Even 1096) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1096 :=
  ⟨3, 1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : Even 1097) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1097 :=
  absurd he (by decide)
private theorem exists_1098 (he : Even 1098) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1098 :=
  ⟨5, 1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : Even 1099) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1099 :=
  absurd he (by decide)
private theorem exists_1100 (he : Even 1100) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1100 :=
  ⟨3, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (he : Even 1101) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1101 :=
  absurd he (by decide)
private theorem exists_1102 (he : Even 1102) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1102 :=
  ⟨5, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (he : Even 1103) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1103 :=
  absurd he (by decide)
private theorem exists_1104 (he : Even 1104) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1104 :=
  ⟨7, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (he : Even 1105) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1105 :=
  absurd he (by decide)
private theorem exists_1106 (he : Even 1106) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1106 :=
  ⟨3, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (he : Even 1107) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1107 :=
  absurd he (by decide)
private theorem exists_1108 (he : Even 1108) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1108 :=
  ⟨5, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (he : Even 1109) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1109 :=
  absurd he (by decide)
private theorem exists_1110 (he : Even 1110) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1110 :=
  ⟨7, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (he : Even 1111) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1111 :=
  absurd he (by decide)
private theorem exists_1112 (he : Even 1112) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1112 :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (he : Even 1113) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1113 :=
  absurd he (by decide)
private theorem exists_1114 (he : Even 1114) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1114 :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (he : Even 1115) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1115 :=
  absurd he (by decide)
private theorem exists_1116 (he : Even 1116) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1116 :=
  ⟨7, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (he : Even 1117) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1117 :=
  absurd he (by decide)
private theorem exists_1118 (he : Even 1118) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1118 :=
  ⟨31, 1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (he : Even 1119) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1119 :=
  absurd he (by decide)
private theorem exists_1120 (he : Even 1120) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1120 :=
  ⟨3, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (he : Even 1121) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1121 :=
  absurd he (by decide)
private theorem exists_1122 (he : Even 1122) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1122 :=
  ⟨5, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (he : Even 1123) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1123 :=
  absurd he (by decide)
private theorem exists_1124 (he : Even 1124) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1124 :=
  ⟨7, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (he : Even 1125) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1125 :=
  absurd he (by decide)
private theorem exists_1126 (he : Even 1126) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1126 :=
  ⟨3, 1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (he : Even 1127) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1127 :=
  absurd he (by decide)
private theorem exists_1128 (he : Even 1128) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1128 :=
  ⟨5, 1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (he : Even 1129) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1129 :=
  absurd he (by decide)
private theorem exists_1130 (he : Even 1130) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1130 :=
  ⟨7, 1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (he : Even 1131) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1131 :=
  absurd he (by decide)
private theorem exists_1132 (he : Even 1132) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1132 :=
  ⟨3, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (he : Even 1133) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1133 :=
  absurd he (by decide)
private theorem exists_1134 (he : Even 1134) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1134 :=
  ⟨5, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (he : Even 1135) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1135 :=
  absurd he (by decide)
private theorem exists_1136 (he : Even 1136) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1136 :=
  ⟨7, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (he : Even 1137) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1137 :=
  absurd he (by decide)
private theorem exists_1138 (he : Even 1138) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1138 :=
  ⟨29, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (he : Even 1139) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1139 :=
  absurd he (by decide)
private theorem exists_1140 (he : Even 1140) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1140 :=
  ⟨11, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (he : Even 1141) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1141 :=
  absurd he (by decide)
private theorem exists_1142 (he : Even 1142) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1142 :=
  ⟨13, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (he : Even 1143) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1143 :=
  absurd he (by decide)
private theorem exists_1144 (he : Even 1144) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1144 :=
  ⟨41, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (he : Even 1145) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1145 :=
  absurd he (by decide)
private theorem exists_1146 (he : Even 1146) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1146 :=
  ⟨17, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (he : Even 1147) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1147 :=
  absurd he (by decide)
private theorem exists_1148 (he : Even 1148) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1148 :=
  ⟨19, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (he : Even 1149) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1149 :=
  absurd he (by decide)
private theorem exists_1150 (he : Even 1150) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1150 :=
  ⟨41, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (he : Even 1151) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1151 :=
  absurd he (by decide)
private theorem exists_1152 (he : Even 1152) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1152 :=
  ⟨23, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1003_1022 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1022) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1003 he
  · exact exists_1004 he
  · exact exists_1005 he
  · exact exists_1006 he
  · exact exists_1007 he
  · exact exists_1008 he
  · exact exists_1009 he
  · exact exists_1010 he
  · exact exists_1011 he
  · exact exists_1012 he
  · exact exists_1013 he
  · exact exists_1014 he
  · exact exists_1015 he
  · exact exists_1016 he
  · exact exists_1017 he
  · exact exists_1018 he
  · exact exists_1019 he
  · exact exists_1020 he
  · exact exists_1021 he
  · exact exists_1022 he
private theorem exists_block_1023_1042 (n : ℕ) (hlo : 1023 ≤ n) (hhi : n ≤ 1042) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1023 he
  · exact exists_1024 he
  · exact exists_1025 he
  · exact exists_1026 he
  · exact exists_1027 he
  · exact exists_1028 he
  · exact exists_1029 he
  · exact exists_1030 he
  · exact exists_1031 he
  · exact exists_1032 he
  · exact exists_1033 he
  · exact exists_1034 he
  · exact exists_1035 he
  · exact exists_1036 he
  · exact exists_1037 he
  · exact exists_1038 he
  · exact exists_1039 he
  · exact exists_1040 he
  · exact exists_1041 he
  · exact exists_1042 he
private theorem exists_block_1043_1062 (n : ℕ) (hlo : 1043 ≤ n) (hhi : n ≤ 1062) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1043 he
  · exact exists_1044 he
  · exact exists_1045 he
  · exact exists_1046 he
  · exact exists_1047 he
  · exact exists_1048 he
  · exact exists_1049 he
  · exact exists_1050 he
  · exact exists_1051 he
  · exact exists_1052 he
  · exact exists_1053 he
  · exact exists_1054 he
  · exact exists_1055 he
  · exact exists_1056 he
  · exact exists_1057 he
  · exact exists_1058 he
  · exact exists_1059 he
  · exact exists_1060 he
  · exact exists_1061 he
  · exact exists_1062 he
private theorem exists_block_1063_1082 (n : ℕ) (hlo : 1063 ≤ n) (hhi : n ≤ 1082) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1063 he
  · exact exists_1064 he
  · exact exists_1065 he
  · exact exists_1066 he
  · exact exists_1067 he
  · exact exists_1068 he
  · exact exists_1069 he
  · exact exists_1070 he
  · exact exists_1071 he
  · exact exists_1072 he
  · exact exists_1073 he
  · exact exists_1074 he
  · exact exists_1075 he
  · exact exists_1076 he
  · exact exists_1077 he
  · exact exists_1078 he
  · exact exists_1079 he
  · exact exists_1080 he
  · exact exists_1081 he
  · exact exists_1082 he
private theorem exists_block_1083_1102 (n : ℕ) (hlo : 1083 ≤ n) (hhi : n ≤ 1102) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1083 he
  · exact exists_1084 he
  · exact exists_1085 he
  · exact exists_1086 he
  · exact exists_1087 he
  · exact exists_1088 he
  · exact exists_1089 he
  · exact exists_1090 he
  · exact exists_1091 he
  · exact exists_1092 he
  · exact exists_1093 he
  · exact exists_1094 he
  · exact exists_1095 he
  · exact exists_1096 he
  · exact exists_1097 he
  · exact exists_1098 he
  · exact exists_1099 he
  · exact exists_1100 he
  · exact exists_1101 he
  · exact exists_1102 he
private theorem exists_block_1103_1122 (n : ℕ) (hlo : 1103 ≤ n) (hhi : n ≤ 1122) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1103 he
  · exact exists_1104 he
  · exact exists_1105 he
  · exact exists_1106 he
  · exact exists_1107 he
  · exact exists_1108 he
  · exact exists_1109 he
  · exact exists_1110 he
  · exact exists_1111 he
  · exact exists_1112 he
  · exact exists_1113 he
  · exact exists_1114 he
  · exact exists_1115 he
  · exact exists_1116 he
  · exact exists_1117 he
  · exact exists_1118 he
  · exact exists_1119 he
  · exact exists_1120 he
  · exact exists_1121 he
  · exact exists_1122 he
private theorem exists_block_1123_1142 (n : ℕ) (hlo : 1123 ≤ n) (hhi : n ≤ 1142) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1123 he
  · exact exists_1124 he
  · exact exists_1125 he
  · exact exists_1126 he
  · exact exists_1127 he
  · exact exists_1128 he
  · exact exists_1129 he
  · exact exists_1130 he
  · exact exists_1131 he
  · exact exists_1132 he
  · exact exists_1133 he
  · exact exists_1134 he
  · exact exists_1135 he
  · exact exists_1136 he
  · exact exists_1137 he
  · exact exists_1138 he
  · exact exists_1139 he
  · exact exists_1140 he
  · exact exists_1141 he
  · exact exists_1142 he
private theorem exists_block_1143_1152 (n : ℕ) (hlo : 1143 ≤ n) (hhi : n ≤ 1152) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1143 he
  · exact exists_1144 he
  · exact exists_1145 he
  · exact exists_1146 he
  · exact exists_1147 he
  · exact exists_1148 he
  · exact exists_1149 he
  · exact exists_1150 he
  · exact exists_1151 he
  · exact exists_1152 he

private theorem exists_of_range (n : ℕ) (hn : 1002 < n) (hN : n ≤ 1152) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 1023 with h1023 | h1023
  · exact exists_block_1003_1022 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1023) he
  rcases Nat.lt_or_ge n 1043 with h1043 | h1043
  · exact exists_block_1023_1042 n h1023 (Nat.lt_succ_iff.mp h1043) he
  rcases Nat.lt_or_ge n 1063 with h1063 | h1063
  · exact exists_block_1043_1062 n h1043 (Nat.lt_succ_iff.mp h1063) he
  rcases Nat.lt_or_ge n 1083 with h1083 | h1083
  · exact exists_block_1063_1082 n h1063 (Nat.lt_succ_iff.mp h1083) he
  rcases Nat.lt_or_ge n 1103 with h1103 | h1103
  · exact exists_block_1083_1102 n h1083 (Nat.lt_succ_iff.mp h1103) he
  rcases Nat.lt_or_ge n 1123 with h1123 | h1123
  · exact exists_block_1103_1122 n h1103 (Nat.lt_succ_iff.mp h1123) he
  rcases Nat.lt_or_ge n 1143 with h1143 | h1143
  · exact exists_block_1123_1142 n h1123 (Nat.lt_succ_iff.mp h1143) he
  exact exists_block_1143_1152 n h1143 hN he

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → 1002 < n → n ≤ 1152 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → 1152 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n _ he hn hN
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a000954_R1.H2 := by
  intro h1 h2 n h2n he hn
  rcases Nat.lt_or_ge 1152 n with h | h
  · exact h2 n h2n he h
  · exact h1 n h2n he hn h

end OMA.R_oeis_a000954_R1_H2_R1
