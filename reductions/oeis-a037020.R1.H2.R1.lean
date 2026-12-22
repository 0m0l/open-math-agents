import OMAReductions.R_oeis_a037020_R1
import Mathlib

/-
  Every even m with 1000 < m ≤ 1150 is a sum of two distinct primes.
  The leftover is every even m > 1150.
-/

namespace OMA.R_oeis_a037020_R1_H2_R1

private theorem exists_1001 (he : Even 1001) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1001 = q + r :=
  absurd he (by decide)
private theorem exists_1002 (he : Even 1002) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1002 = q + r :=
  ⟨5, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (he : Even 1003) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1003 = q + r :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1004 = q + r :=
  ⟨7, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : Even 1005) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1005 = q + r :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1006 = q + r :=
  ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : Even 1007) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1007 = q + r :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1008 = q + r :=
  ⟨11, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : Even 1009) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1009 = q + r :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1010 = q + r :=
  ⟨13, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : Even 1011) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1011 = q + r :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1012 = q + r :=
  ⟨3, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : Even 1013) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1013 = q + r :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1014 = q + r :=
  ⟨5, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (he : Even 1015) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1015 = q + r :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1016 = q + r :=
  ⟨3, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : Even 1017) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1017 = q + r :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1018 = q + r :=
  ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : Even 1019) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1019 = q + r :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1020 = q + r :=
  ⟨7, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : Even 1021) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1021 = q + r :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1022 = q + r :=
  ⟨3, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : Even 1023) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1023 = q + r :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1024 = q + r :=
  ⟨3, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : Even 1025) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1025 = q + r :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1026 = q + r :=
  ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : Even 1027) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1027 = q + r :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1028 = q + r :=
  ⟨7, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : Even 1029) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1029 = q + r :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1030 = q + r :=
  ⟨11, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : Even 1031) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1031 = q + r :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1032 = q + r :=
  ⟨11, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : Even 1033) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1033 = q + r :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1034 = q + r :=
  ⟨3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : Even 1035) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1035 = q + r :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1036 = q + r :=
  ⟨3, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : Even 1037) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1037 = q + r :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1038 = q + r :=
  ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : Even 1039) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1039 = q + r :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1040 = q + r :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : Even 1041) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1041 = q + r :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1042 = q + r :=
  ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : Even 1043) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1043 = q + r :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1044 = q + r :=
  ⟨5, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (he : Even 1045) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1045 = q + r :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1046 = q + r :=
  ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : Even 1047) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1047 = q + r :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1048 = q + r :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : Even 1049) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1049 = q + r :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1050 = q + r :=
  ⟨11, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (he : Even 1051) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1051 = q + r :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1052 = q + r :=
  ⟨3, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : Even 1053) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1053 = q + r :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1054 = q + r :=
  ⟨3, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : Even 1055) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1055 = q + r :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1056 = q + r :=
  ⟨5, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (he : Even 1057) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1057 = q + r :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1058 = q + r :=
  ⟨7, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : Even 1059) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1059 = q + r :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1060 = q + r :=
  ⟨11, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : Even 1061) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1061 = q + r :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1062 = q + r :=
  ⟨11, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : Even 1063) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1063 = q + r :=
  absurd he (by decide)
private theorem exists_1064 (he : Even 1064) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1064 = q + r :=
  ⟨3, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (he : Even 1065) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1065 = q + r :=
  absurd he (by decide)
private theorem exists_1066 (he : Even 1066) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1066 = q + r :=
  ⟨3, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (he : Even 1067) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1067 = q + r :=
  absurd he (by decide)
private theorem exists_1068 (he : Even 1068) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1068 = q + r :=
  ⟨5, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (he : Even 1069) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1069 = q + r :=
  absurd he (by decide)
private theorem exists_1070 (he : Even 1070) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1070 = q + r :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (he : Even 1071) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1071 = q + r :=
  absurd he (by decide)
private theorem exists_1072 (he : Even 1072) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1072 = q + r :=
  ⟨3, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (he : Even 1073) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1073 = q + r :=
  absurd he (by decide)
private theorem exists_1074 (he : Even 1074) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1074 = q + r :=
  ⟨5, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : Even 1075) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1075 = q + r :=
  absurd he (by decide)
private theorem exists_1076 (he : Even 1076) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1076 = q + r :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (he : Even 1077) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1077 = q + r :=
  absurd he (by decide)
private theorem exists_1078 (he : Even 1078) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1078 = q + r :=
  ⟨17, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : Even 1079) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1079 = q + r :=
  absurd he (by decide)
private theorem exists_1080 (he : Even 1080) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1080 = q + r :=
  ⟨11, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (he : Even 1081) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1081 = q + r :=
  absurd he (by decide)
private theorem exists_1082 (he : Even 1082) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1082 = q + r :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : Even 1083) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1083 = q + r :=
  absurd he (by decide)
private theorem exists_1084 (he : Even 1084) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1084 = q + r :=
  ⟨23, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : Even 1085) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1085 = q + r :=
  absurd he (by decide)
private theorem exists_1086 (he : Even 1086) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1086 = q + r :=
  ⟨17, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : Even 1087) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1087 = q + r :=
  absurd he (by decide)
private theorem exists_1088 (he : Even 1088) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1088 = q + r :=
  ⟨19, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : Even 1089) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1089 = q + r :=
  absurd he (by decide)
private theorem exists_1090 (he : Even 1090) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1090 = q + r :=
  ⟨3, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (he : Even 1091) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1091 = q + r :=
  absurd he (by decide)
private theorem exists_1092 (he : Even 1092) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1092 = q + r :=
  ⟨5, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : Even 1093) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1093 = q + r :=
  absurd he (by decide)
private theorem exists_1094 (he : Even 1094) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1094 = q + r :=
  ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : Even 1095) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1095 = q + r :=
  absurd he (by decide)
private theorem exists_1096 (he : Even 1096) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1096 = q + r :=
  ⟨3, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : Even 1097) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1097 = q + r :=
  absurd he (by decide)
private theorem exists_1098 (he : Even 1098) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1098 = q + r :=
  ⟨5, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : Even 1099) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1099 = q + r :=
  absurd he (by decide)
private theorem exists_1100 (he : Even 1100) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1100 = q + r :=
  ⟨3, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (he : Even 1101) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1101 = q + r :=
  absurd he (by decide)
private theorem exists_1102 (he : Even 1102) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1102 = q + r :=
  ⟨5, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (he : Even 1103) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1103 = q + r :=
  absurd he (by decide)
private theorem exists_1104 (he : Even 1104) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1104 = q + r :=
  ⟨7, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (he : Even 1105) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1105 = q + r :=
  absurd he (by decide)
private theorem exists_1106 (he : Even 1106) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1106 = q + r :=
  ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (he : Even 1107) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1107 = q + r :=
  absurd he (by decide)
private theorem exists_1108 (he : Even 1108) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1108 = q + r :=
  ⟨5, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (he : Even 1109) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1109 = q + r :=
  absurd he (by decide)
private theorem exists_1110 (he : Even 1110) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1110 = q + r :=
  ⟨7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (he : Even 1111) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1111 = q + r :=
  absurd he (by decide)
private theorem exists_1112 (he : Even 1112) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1112 = q + r :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (he : Even 1113) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1113 = q + r :=
  absurd he (by decide)
private theorem exists_1114 (he : Even 1114) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1114 = q + r :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (he : Even 1115) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1115 = q + r :=
  absurd he (by decide)
private theorem exists_1116 (he : Even 1116) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1116 = q + r :=
  ⟨7, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (he : Even 1117) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1117 = q + r :=
  absurd he (by decide)
private theorem exists_1118 (he : Even 1118) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1118 = q + r :=
  ⟨31, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (he : Even 1119) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1119 = q + r :=
  absurd he (by decide)
private theorem exists_1120 (he : Even 1120) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1120 = q + r :=
  ⟨3, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (he : Even 1121) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1121 = q + r :=
  absurd he (by decide)
private theorem exists_1122 (he : Even 1122) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1122 = q + r :=
  ⟨5, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (he : Even 1123) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1123 = q + r :=
  absurd he (by decide)
private theorem exists_1124 (he : Even 1124) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1124 = q + r :=
  ⟨7, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (he : Even 1125) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1125 = q + r :=
  absurd he (by decide)
private theorem exists_1126 (he : Even 1126) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1126 = q + r :=
  ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (he : Even 1127) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1127 = q + r :=
  absurd he (by decide)
private theorem exists_1128 (he : Even 1128) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1128 = q + r :=
  ⟨5, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (he : Even 1129) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1129 = q + r :=
  absurd he (by decide)
private theorem exists_1130 (he : Even 1130) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1130 = q + r :=
  ⟨7, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (he : Even 1131) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1131 = q + r :=
  absurd he (by decide)
private theorem exists_1132 (he : Even 1132) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1132 = q + r :=
  ⟨3, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (he : Even 1133) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1133 = q + r :=
  absurd he (by decide)
private theorem exists_1134 (he : Even 1134) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1134 = q + r :=
  ⟨5, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (he : Even 1135) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1135 = q + r :=
  absurd he (by decide)
private theorem exists_1136 (he : Even 1136) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1136 = q + r :=
  ⟨7, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (he : Even 1137) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1137 = q + r :=
  absurd he (by decide)
private theorem exists_1138 (he : Even 1138) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1138 = q + r :=
  ⟨29, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (he : Even 1139) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1139 = q + r :=
  absurd he (by decide)
private theorem exists_1140 (he : Even 1140) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1140 = q + r :=
  ⟨11, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (he : Even 1141) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1141 = q + r :=
  absurd he (by decide)
private theorem exists_1142 (he : Even 1142) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1142 = q + r :=
  ⟨13, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (he : Even 1143) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1143 = q + r :=
  absurd he (by decide)
private theorem exists_1144 (he : Even 1144) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1144 = q + r :=
  ⟨41, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (he : Even 1145) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1145 = q + r :=
  absurd he (by decide)
private theorem exists_1146 (he : Even 1146) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1146 = q + r :=
  ⟨17, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (he : Even 1147) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1147 = q + r :=
  absurd he (by decide)
private theorem exists_1148 (he : Even 1148) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1148 = q + r :=
  ⟨19, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (he : Even 1149) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1149 = q + r :=
  absurd he (by decide)
private theorem exists_1150 (he : Even 1150) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1150 = q + r :=
  ⟨41, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1001 he
  · exact exists_1002 he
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
private theorem exists_block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1021 he
  · exact exists_1022 he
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
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1041 he
  · exact exists_1042 he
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
private theorem exists_block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1061 he
  · exact exists_1062 he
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
private theorem exists_block_1081_1100 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1100) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1081 he
  · exact exists_1082 he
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
private theorem exists_block_1101_1120 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1120) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1101 he
  · exact exists_1102 he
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
private theorem exists_block_1121_1140 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1140) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1121 he
  · exact exists_1122 he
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
private theorem exists_block_1141_1150 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1150) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  interval_cases n
  · exact exists_1141 he
  · exact exists_1142 he
  · exact exists_1143 he
  · exact exists_1144 he
  · exact exists_1145 he
  · exact exists_1146 he
  · exact exists_1147 he
  · exact exists_1148 he
  · exact exists_1149 he
  · exact exists_1150 he

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1150) (he : Even n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r := by
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact exists_block_1001_1020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) he
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact exists_block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041) he
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061) he
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact exists_block_1061_1080 n h1061 (Nat.lt_succ_iff.mp h1081) he
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1081_1100 n h1081 (Nat.lt_succ_iff.mp h1101) he
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact exists_block_1101_1120 n h1101 (Nat.lt_succ_iff.mp h1121) he
  rcases Nat.lt_or_ge n 1141 with h1141 | h1141
  · exact exists_block_1121_1140 n h1121 (Nat.lt_succ_iff.mp h1141) he
  exact exists_block_1141_1150 n h1141 hN he

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → Even n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → Even n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a037020_R1.H2 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_oeis_a037020_R1_H2_R1
