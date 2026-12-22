import OMAReductions.R_oeis_a014091_R1
import Mathlib

/-
  Every even n with 1002 < n ≤ 1152 is a sum of two primes.
  The leftover is every even n > 1152.
-/

namespace OMA.R_oeis_a014091_R1_H2_R1

private theorem exists_1003 (he : 1003 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1003 = p + q :=
  absurd he (by norm_num)
private theorem exists_1004 (he : 1004 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1004 = p + q :=
  ⟨463, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : 1005 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1005 = p + q :=
  absurd he (by norm_num)
private theorem exists_1006 (he : 1006 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1006 = p + q :=
  ⟨503, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : 1007 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1007 = p + q :=
  absurd he (by norm_num)
private theorem exists_1008 (he : 1008 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1008 = p + q :=
  ⟨499, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : 1009 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1009 = p + q :=
  absurd he (by norm_num)
private theorem exists_1010 (he : 1010 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1010 = p + q :=
  ⟨487, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : 1011 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1011 = p + q :=
  absurd he (by norm_num)
private theorem exists_1012 (he : 1012 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1012 = p + q :=
  ⟨503, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : 1013 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1013 = p + q :=
  absurd he (by norm_num)
private theorem exists_1014 (he : 1014 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1014 = p + q :=
  ⟨491, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (he : 1015 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1015 = p + q :=
  absurd he (by norm_num)
private theorem exists_1016 (he : 1016 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1016 = p + q :=
  ⟨439, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : 1017 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1017 = p + q :=
  absurd he (by norm_num)
private theorem exists_1018 (he : 1018 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1018 = p + q :=
  ⟨509, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : 1019 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1019 = p + q :=
  absurd he (by norm_num)
private theorem exists_1020 (he : 1020 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1020 = p + q :=
  ⟨499, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : 1021 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1021 = p + q :=
  absurd he (by norm_num)
private theorem exists_1022 (he : 1022 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1022 = p + q :=
  ⟨499, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : 1023 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1023 = p + q :=
  absurd he (by norm_num)
private theorem exists_1024 (he : 1024 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1024 = p + q :=
  ⟨503, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : 1025 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1025 = p + q :=
  absurd he (by norm_num)
private theorem exists_1026 (he : 1026 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1026 = p + q :=
  ⟨503, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : 1027 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1027 = p + q :=
  absurd he (by norm_num)
private theorem exists_1028 (he : 1028 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1028 = p + q :=
  ⟨487, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : 1029 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1029 = p + q :=
  absurd he (by norm_num)
private theorem exists_1030 (he : 1030 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1030 = p + q :=
  ⟨509, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : 1031 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1031 = p + q :=
  absurd he (by norm_num)
private theorem exists_1032 (he : 1032 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1032 = p + q :=
  ⟨509, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : 1033 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1033 = p + q :=
  absurd he (by norm_num)
private theorem exists_1034 (he : 1034 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1034 = p + q :=
  ⟨487, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : 1035 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1035 = p + q :=
  absurd he (by norm_num)
private theorem exists_1036 (he : 1036 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1036 = p + q :=
  ⟨479, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : 1037 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1037 = p + q :=
  absurd he (by norm_num)
private theorem exists_1038 (he : 1038 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1038 = p + q :=
  ⟨491, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : 1039 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1039 = p + q :=
  absurd he (by norm_num)
private theorem exists_1040 (he : 1040 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1040 = p + q :=
  ⟨499, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : 1041 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1041 = p + q :=
  absurd he (by norm_num)
private theorem exists_1042 (he : 1042 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1042 = p + q :=
  ⟨521, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : 1043 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1043 = p + q :=
  absurd he (by norm_num)
private theorem exists_1044 (he : 1044 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1044 = p + q :=
  ⟨521, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (he : 1045 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1045 = p + q :=
  absurd he (by norm_num)
private theorem exists_1046 (he : 1046 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1046 = p + q :=
  ⟨523, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : 1047 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1047 = p + q :=
  absurd he (by norm_num)
private theorem exists_1048 (he : 1048 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1048 = p + q :=
  ⟨491, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : 1049 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1049 = p + q :=
  absurd he (by norm_num)
private theorem exists_1050 (he : 1050 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1050 = p + q :=
  ⟨509, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (he : 1051 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1051 = p + q :=
  absurd he (by norm_num)
private theorem exists_1052 (he : 1052 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1052 = p + q :=
  ⟨439, 613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : 1053 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1053 = p + q :=
  absurd he (by norm_num)
private theorem exists_1054 (he : 1054 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1054 = p + q :=
  ⟨491, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : 1055 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1055 = p + q :=
  absurd he (by norm_num)
private theorem exists_1056 (he : 1056 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1056 = p + q :=
  ⟨509, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (he : 1057 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1057 = p + q :=
  absurd he (by norm_num)
private theorem exists_1058 (he : 1058 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1058 = p + q :=
  ⟨487, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : 1059 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1059 = p + q :=
  absurd he (by norm_num)
private theorem exists_1060 (he : 1060 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1060 = p + q :=
  ⟨503, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : 1061 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1061 = p + q :=
  absurd he (by norm_num)
private theorem exists_1062 (he : 1062 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1062 = p + q :=
  ⟨521, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : 1063 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1063 = p + q :=
  absurd he (by norm_num)
private theorem exists_1064 (he : 1064 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1064 = p + q :=
  ⟨523, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (he : 1065 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1065 = p + q :=
  absurd he (by norm_num)
private theorem exists_1066 (he : 1066 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1066 = p + q :=
  ⟨509, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (he : 1067 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1067 = p + q :=
  absurd he (by norm_num)
private theorem exists_1068 (he : 1068 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1068 = p + q :=
  ⟨521, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (he : 1069 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1069 = p + q :=
  absurd he (by norm_num)
private theorem exists_1070 (he : 1070 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1070 = p + q :=
  ⟨523, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (he : 1071 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1071 = p + q :=
  absurd he (by norm_num)
private theorem exists_1072 (he : 1072 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1072 = p + q :=
  ⟨509, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (he : 1073 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1073 = p + q :=
  absurd he (by norm_num)
private theorem exists_1074 (he : 1074 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1074 = p + q :=
  ⟨503, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : 1075 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1075 = p + q :=
  absurd he (by norm_num)
private theorem exists_1076 (he : 1076 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1076 = p + q :=
  ⟨499, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (he : 1077 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1077 = p + q :=
  absurd he (by norm_num)
private theorem exists_1078 (he : 1078 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1078 = p + q :=
  ⟨521, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : 1079 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1079 = p + q :=
  absurd he (by norm_num)
private theorem exists_1080 (he : 1080 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1080 = p + q :=
  ⟨523, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (he : 1081 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1081 = p + q :=
  absurd he (by norm_num)
private theorem exists_1082 (he : 1082 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1082 = p + q :=
  ⟨541, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : 1083 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1083 = p + q :=
  absurd he (by norm_num)
private theorem exists_1084 (he : 1084 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1084 = p + q :=
  ⟨521, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : 1085 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1085 = p + q :=
  absurd he (by norm_num)
private theorem exists_1086 (he : 1086 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1086 = p + q :=
  ⟨523, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : 1087 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1087 = p + q :=
  absurd he (by norm_num)
private theorem exists_1088 (he : 1088 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1088 = p + q :=
  ⟨541, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : 1089 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1089 = p + q :=
  absurd he (by norm_num)
private theorem exists_1090 (he : 1090 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1090 = p + q :=
  ⟨521, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (he : 1091 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1091 = p + q :=
  absurd he (by norm_num)
private theorem exists_1092 (he : 1092 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1092 = p + q :=
  ⟨523, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : 1093 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1093 = p + q :=
  absurd he (by norm_num)
private theorem exists_1094 (he : 1094 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1094 = p + q :=
  ⟨547, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : 1095 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1095 = p + q :=
  absurd he (by norm_num)
private theorem exists_1096 (he : 1096 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1096 = p + q :=
  ⟨509, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : 1097 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1097 = p + q :=
  absurd he (by norm_num)
private theorem exists_1098 (he : 1098 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1098 = p + q :=
  ⟨541, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : 1099 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1099 = p + q :=
  absurd he (by norm_num)
private theorem exists_1100 (he : 1100 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1100 = p + q :=
  ⟨523, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (he : 1101 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1101 = p + q :=
  absurd he (by norm_num)
private theorem exists_1102 (he : 1102 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1102 = p + q :=
  ⟨509, 593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (he : 1103 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1103 = p + q :=
  absurd he (by norm_num)
private theorem exists_1104 (he : 1104 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1104 = p + q :=
  ⟨547, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (he : 1105 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1105 = p + q :=
  absurd he (by norm_num)
private theorem exists_1106 (he : 1106 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1106 = p + q :=
  ⟨499, 607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (he : 1107 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1107 = p + q :=
  absurd he (by norm_num)
private theorem exists_1108 (he : 1108 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1108 = p + q :=
  ⟨521, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (he : 1109 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1109 = p + q :=
  absurd he (by norm_num)
private theorem exists_1110 (he : 1110 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1110 = p + q :=
  ⟨547, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (he : 1111 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1111 = p + q :=
  absurd he (by norm_num)
private theorem exists_1112 (he : 1112 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1112 = p + q :=
  ⟨541, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (he : 1113 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1113 = p + q :=
  absurd he (by norm_num)
private theorem exists_1114 (he : 1114 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1114 = p + q :=
  ⟨557, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (he : 1115 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1115 = p + q :=
  absurd he (by norm_num)
private theorem exists_1116 (he : 1116 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1116 = p + q :=
  ⟨547, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (he : 1117 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1117 = p + q :=
  absurd he (by norm_num)
private theorem exists_1118 (he : 1118 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1118 = p + q :=
  ⟨547, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (he : 1119 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1119 = p + q :=
  absurd he (by norm_num)
private theorem exists_1120 (he : 1120 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1120 = p + q :=
  ⟨557, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (he : 1121 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1121 = p + q :=
  absurd he (by norm_num)
private theorem exists_1122 (he : 1122 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1122 = p + q :=
  ⟨523, 599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (he : 1123 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1123 = p + q :=
  absurd he (by norm_num)
private theorem exists_1124 (he : 1124 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1124 = p + q :=
  ⟨547, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (he : 1125 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1125 = p + q :=
  absurd he (by norm_num)
private theorem exists_1126 (he : 1126 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1126 = p + q :=
  ⟨563, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (he : 1127 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1127 = p + q :=
  absurd he (by norm_num)
private theorem exists_1128 (he : 1128 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1128 = p + q :=
  ⟨557, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (he : 1129 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1129 = p + q :=
  absurd he (by norm_num)
private theorem exists_1130 (he : 1130 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1130 = p + q :=
  ⟨523, 607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (he : 1131 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1131 = p + q :=
  absurd he (by norm_num)
private theorem exists_1132 (he : 1132 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1132 = p + q :=
  ⟨563, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (he : 1133 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1133 = p + q :=
  absurd he (by norm_num)
private theorem exists_1134 (he : 1134 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1134 = p + q :=
  ⟨563, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (he : 1135 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1135 = p + q :=
  absurd he (by norm_num)
private theorem exists_1136 (he : 1136 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1136 = p + q :=
  ⟨523, 613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (he : 1137 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1137 = p + q :=
  absurd he (by norm_num)
private theorem exists_1138 (he : 1138 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1138 = p + q :=
  ⟨569, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (he : 1139 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1139 = p + q :=
  absurd he (by norm_num)
private theorem exists_1140 (he : 1140 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1140 = p + q :=
  ⟨569, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (he : 1141 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1141 = p + q :=
  absurd he (by norm_num)
private theorem exists_1142 (he : 1142 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1142 = p + q :=
  ⟨571, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (he : 1143 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1143 = p + q :=
  absurd he (by norm_num)
private theorem exists_1144 (he : 1144 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1144 = p + q :=
  ⟨557, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (he : 1145 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1145 = p + q :=
  absurd he (by norm_num)
private theorem exists_1146 (he : 1146 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1146 = p + q :=
  ⟨569, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (he : 1147 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1147 = p + q :=
  absurd he (by norm_num)
private theorem exists_1148 (he : 1148 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1148 = p + q :=
  ⟨571, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (he : 1149 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1149 = p + q :=
  absurd he (by norm_num)
private theorem exists_1150 (he : 1150 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1150 = p + q :=
  ⟨563, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (he : 1151 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1151 = p + q :=
  absurd he (by norm_num)
private theorem exists_1152 (he : 1152 % 2 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1152 = p + q :=
  ⟨521, 631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1003_1022 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1022) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1023_1042 (n : ℕ) (hlo : 1023 ≤ n) (hhi : n ≤ 1042) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1043_1062 (n : ℕ) (hlo : 1043 ≤ n) (hhi : n ≤ 1062) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1063_1082 (n : ℕ) (hlo : 1063 ≤ n) (hhi : n ≤ 1082) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1083_1102 (n : ℕ) (hlo : 1083 ≤ n) (hhi : n ≤ 1102) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1103_1122 (n : ℕ) (hlo : 1103 ≤ n) (hhi : n ≤ 1122) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1123_1142 (n : ℕ) (hlo : 1123 ≤ n) (hhi : n ≤ 1142) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
private theorem exists_block_1143_1152 (n : ℕ) (hlo : 1143 ≤ n) (hhi : n ≤ 1152) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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

private theorem exists_of_range (n : ℕ) (hn : 1002 < n) (hN : n ≤ 1152) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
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
  ∀ n : ℕ, 2 < n → n % 2 = 0 → 1002 < n → n ≤ 1152 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 → 1152 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

theorem H1_holds : H1 := by
  intro n _ he hn hN
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a014091_R1.H2 := by
  intro h1 h2 n h2n he hn
  rcases Nat.lt_or_ge 1152 n with h | h
  · exact h2 n h2n he h
  · exact h1 n h2n he hn h

end OMA.R_oeis_a014091_R1_H2_R1
