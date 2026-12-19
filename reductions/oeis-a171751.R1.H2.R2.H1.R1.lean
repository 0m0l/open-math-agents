import OMAReductions.R_oeis_a171751_R1_H2_R2
import Mathlib

/-
  Every odd m with 1000 < m ≤ 1150 has 1 ≤ k ≤ m with m*k + 1 prime.
  The leftover is every odd m > 1150.
-/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1

private theorem exists_1001 (hm : 1001 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1001 ∧ (1001 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hm : 1002 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1002 ∧ (1002 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1003 (hm : 1003 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1003 ∧ (1003 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hm : 1004 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1004 ∧ (1004 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1005 (hm : 1005 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1005 ∧ (1005 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hm : 1006 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1006 ∧ (1006 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1007 (hm : 1007 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1007 ∧ (1007 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hm : 1008 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1008 ∧ (1008 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1009 (hm : 1009 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1009 ∧ (1009 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hm : 1010 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1010 ∧ (1010 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1011 (hm : 1011 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1011 ∧ (1011 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hm : 1012 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1012 ∧ (1012 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1013 (hm : 1013 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1013 ∧ (1013 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hm : 1014 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1014 ∧ (1014 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1015 (hm : 1015 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1015 ∧ (1015 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hm : 1016 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1016 ∧ (1016 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1017 (hm : 1017 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1017 ∧ (1017 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hm : 1018 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1018 ∧ (1018 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1019 (hm : 1019 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1019 ∧ (1019 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hm : 1020 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1020 ∧ (1020 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1021 (hm : 1021 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1021 ∧ (1021 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hm : 1022 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1022 ∧ (1022 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1023 (hm : 1023 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1023 ∧ (1023 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hm : 1024 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1024 ∧ (1024 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1025 (hm : 1025 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1025 ∧ (1025 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hm : 1026 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1026 ∧ (1026 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1027 (hm : 1027 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1027 ∧ (1027 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hm : 1028 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1028 ∧ (1028 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1029 (hm : 1029 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1029 ∧ (1029 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hm : 1030 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1030 ∧ (1030 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1031 (hm : 1031 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1031 ∧ (1031 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hm : 1032 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1032 ∧ (1032 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1033 (hm : 1033 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1033 ∧ (1033 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hm : 1034 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1034 ∧ (1034 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1035 (hm : 1035 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1035 ∧ (1035 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hm : 1036 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1036 ∧ (1036 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1037 (hm : 1037 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1037 ∧ (1037 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hm : 1038 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1038 ∧ (1038 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1039 (hm : 1039 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1039 ∧ (1039 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hm : 1040 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1040 ∧ (1040 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1041 (hm : 1041 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1041 ∧ (1041 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hm : 1042 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1042 ∧ (1042 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1043 (hm : 1043 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1043 ∧ (1043 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hm : 1044 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1044 ∧ (1044 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1045 (hm : 1045 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1045 ∧ (1045 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hm : 1046 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1046 ∧ (1046 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1047 (hm : 1047 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1047 ∧ (1047 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hm : 1048 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1048 ∧ (1048 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1049 (hm : 1049 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1049 ∧ (1049 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hm : 1050 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1050 ∧ (1050 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1051 (hm : 1051 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1051 ∧ (1051 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hm : 1052 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1052 ∧ (1052 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1053 (hm : 1053 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1053 ∧ (1053 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (hm : 1054 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1054 ∧ (1054 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1055 (hm : 1055 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1055 ∧ (1055 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hm : 1056 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1056 ∧ (1056 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1057 (hm : 1057 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1057 ∧ (1057 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hm : 1058 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1058 ∧ (1058 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1059 (hm : 1059 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1059 ∧ (1059 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (hm : 1060 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1060 ∧ (1060 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1061 (hm : 1061 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1061 ∧ (1061 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hm : 1062 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1062 ∧ (1062 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1063 (hm : 1063 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1063 ∧ (1063 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hm : 1064 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1064 ∧ (1064 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1065 (hm : 1065 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1065 ∧ (1065 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (hm : 1066 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1066 ∧ (1066 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1067 (hm : 1067 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1067 ∧ (1067 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hm : 1068 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1068 ∧ (1068 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1069 (hm : 1069 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1069 ∧ (1069 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hm : 1070 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1070 ∧ (1070 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1071 (hm : 1071 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1071 ∧ (1071 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hm : 1072 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1072 ∧ (1072 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1073 (hm : 1073 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1073 ∧ (1073 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hm : 1074 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1074 ∧ (1074 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1075 (hm : 1075 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1075 ∧ (1075 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (hm : 1076 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1076 ∧ (1076 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1077 (hm : 1077 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1077 ∧ (1077 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hm : 1078 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1078 ∧ (1078 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1079 (hm : 1079 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1079 ∧ (1079 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (hm : 1080 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1080 ∧ (1080 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1081 (hm : 1081 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1081 ∧ (1081 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hm : 1082 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1082 ∧ (1082 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1083 (hm : 1083 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1083 ∧ (1083 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hm : 1084 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1084 ∧ (1084 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1085 (hm : 1085 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1085 ∧ (1085 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hm : 1086 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1086 ∧ (1086 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1087 (hm : 1087 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1087 ∧ (1087 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hm : 1088 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1088 ∧ (1088 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1089 (hm : 1089 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1089 ∧ (1089 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hm : 1090 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1090 ∧ (1090 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1091 (hm : 1091 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1091 ∧ (1091 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hm : 1092 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1092 ∧ (1092 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1093 (hm : 1093 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1093 ∧ (1093 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hm : 1094 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1094 ∧ (1094 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1095 (hm : 1095 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1095 ∧ (1095 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (hm : 1096 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1096 ∧ (1096 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1097 (hm : 1097 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1097 ∧ (1097 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hm : 1098 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1098 ∧ (1098 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1099 (hm : 1099 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1099 ∧ (1099 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hm : 1100 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1100 ∧ (1100 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1101 (hm : 1101 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1101 ∧ (1101 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hm : 1102 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1102 ∧ (1102 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1103 (hm : 1103 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1103 ∧ (1103 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hm : 1104 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1104 ∧ (1104 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1105 (hm : 1105 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1105 ∧ (1105 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hm : 1106 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1106 ∧ (1106 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1107 (hm : 1107 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1107 ∧ (1107 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hm : 1108 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1108 ∧ (1108 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1109 (hm : 1109 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1109 ∧ (1109 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hm : 1110 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1110 ∧ (1110 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1111 (hm : 1111 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1111 ∧ (1111 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hm : 1112 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1112 ∧ (1112 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1113 (hm : 1113 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1113 ∧ (1113 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hm : 1114 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1114 ∧ (1114 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1115 (hm : 1115 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1115 ∧ (1115 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hm : 1116 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1116 ∧ (1116 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1117 (hm : 1117 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1117 ∧ (1117 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hm : 1118 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1118 ∧ (1118 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1119 (hm : 1119 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1119 ∧ (1119 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hm : 1120 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1120 ∧ (1120 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1121 (hm : 1121 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1121 ∧ (1121 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hm : 1122 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1122 ∧ (1122 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1123 (hm : 1123 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1123 ∧ (1123 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hm : 1124 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1124 ∧ (1124 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1125 (hm : 1125 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1125 ∧ (1125 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hm : 1126 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1126 ∧ (1126 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1127 (hm : 1127 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1127 ∧ (1127 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hm : 1128 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1128 ∧ (1128 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1129 (hm : 1129 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1129 ∧ (1129 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hm : 1130 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1130 ∧ (1130 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1131 (hm : 1131 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1131 ∧ (1131 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hm : 1132 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1132 ∧ (1132 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1133 (hm : 1133 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1133 ∧ (1133 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hm : 1134 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1134 ∧ (1134 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1135 (hm : 1135 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1135 ∧ (1135 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hm : 1136 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1136 ∧ (1136 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1137 (hm : 1137 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1137 ∧ (1137 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hm : 1138 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1138 ∧ (1138 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1139 (hm : 1139 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1139 ∧ (1139 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (hm : 1140 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1140 ∧ (1140 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1141 (hm : 1141 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1141 ∧ (1141 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hm : 1142 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1142 ∧ (1142 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1143 (hm : 1143 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1143 ∧ (1143 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hm : 1144 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1144 ∧ (1144 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1145 (hm : 1145 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1145 ∧ (1145 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (hm : 1146 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1146 ∧ (1146 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1147 (hm : 1147 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1147 ∧ (1147 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hm : 1148 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1148 ∧ (1148 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1149 (hm : 1149 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1149 ∧ (1149 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hm : 1150 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1150 ∧ (1150 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_block_1001_1020 (m : ℕ) (hlo : 1001 ≤ m) (hhi : m ≤ 1020) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1001 hm
  · exact exists_1002 hm
  · exact exists_1003 hm
  · exact exists_1004 hm
  · exact exists_1005 hm
  · exact exists_1006 hm
  · exact exists_1007 hm
  · exact exists_1008 hm
  · exact exists_1009 hm
  · exact exists_1010 hm
  · exact exists_1011 hm
  · exact exists_1012 hm
  · exact exists_1013 hm
  · exact exists_1014 hm
  · exact exists_1015 hm
  · exact exists_1016 hm
  · exact exists_1017 hm
  · exact exists_1018 hm
  · exact exists_1019 hm
  · exact exists_1020 hm
private theorem exists_block_1021_1040 (m : ℕ) (hlo : 1021 ≤ m) (hhi : m ≤ 1040) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1021 hm
  · exact exists_1022 hm
  · exact exists_1023 hm
  · exact exists_1024 hm
  · exact exists_1025 hm
  · exact exists_1026 hm
  · exact exists_1027 hm
  · exact exists_1028 hm
  · exact exists_1029 hm
  · exact exists_1030 hm
  · exact exists_1031 hm
  · exact exists_1032 hm
  · exact exists_1033 hm
  · exact exists_1034 hm
  · exact exists_1035 hm
  · exact exists_1036 hm
  · exact exists_1037 hm
  · exact exists_1038 hm
  · exact exists_1039 hm
  · exact exists_1040 hm
private theorem exists_block_1041_1060 (m : ℕ) (hlo : 1041 ≤ m) (hhi : m ≤ 1060) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1041 hm
  · exact exists_1042 hm
  · exact exists_1043 hm
  · exact exists_1044 hm
  · exact exists_1045 hm
  · exact exists_1046 hm
  · exact exists_1047 hm
  · exact exists_1048 hm
  · exact exists_1049 hm
  · exact exists_1050 hm
  · exact exists_1051 hm
  · exact exists_1052 hm
  · exact exists_1053 hm
  · exact exists_1054 hm
  · exact exists_1055 hm
  · exact exists_1056 hm
  · exact exists_1057 hm
  · exact exists_1058 hm
  · exact exists_1059 hm
  · exact exists_1060 hm
private theorem exists_block_1061_1080 (m : ℕ) (hlo : 1061 ≤ m) (hhi : m ≤ 1080) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1061 hm
  · exact exists_1062 hm
  · exact exists_1063 hm
  · exact exists_1064 hm
  · exact exists_1065 hm
  · exact exists_1066 hm
  · exact exists_1067 hm
  · exact exists_1068 hm
  · exact exists_1069 hm
  · exact exists_1070 hm
  · exact exists_1071 hm
  · exact exists_1072 hm
  · exact exists_1073 hm
  · exact exists_1074 hm
  · exact exists_1075 hm
  · exact exists_1076 hm
  · exact exists_1077 hm
  · exact exists_1078 hm
  · exact exists_1079 hm
  · exact exists_1080 hm
private theorem exists_block_1081_1100 (m : ℕ) (hlo : 1081 ≤ m) (hhi : m ≤ 1100) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1081 hm
  · exact exists_1082 hm
  · exact exists_1083 hm
  · exact exists_1084 hm
  · exact exists_1085 hm
  · exact exists_1086 hm
  · exact exists_1087 hm
  · exact exists_1088 hm
  · exact exists_1089 hm
  · exact exists_1090 hm
  · exact exists_1091 hm
  · exact exists_1092 hm
  · exact exists_1093 hm
  · exact exists_1094 hm
  · exact exists_1095 hm
  · exact exists_1096 hm
  · exact exists_1097 hm
  · exact exists_1098 hm
  · exact exists_1099 hm
  · exact exists_1100 hm
private theorem exists_block_1101_1120 (m : ℕ) (hlo : 1101 ≤ m) (hhi : m ≤ 1120) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1101 hm
  · exact exists_1102 hm
  · exact exists_1103 hm
  · exact exists_1104 hm
  · exact exists_1105 hm
  · exact exists_1106 hm
  · exact exists_1107 hm
  · exact exists_1108 hm
  · exact exists_1109 hm
  · exact exists_1110 hm
  · exact exists_1111 hm
  · exact exists_1112 hm
  · exact exists_1113 hm
  · exact exists_1114 hm
  · exact exists_1115 hm
  · exact exists_1116 hm
  · exact exists_1117 hm
  · exact exists_1118 hm
  · exact exists_1119 hm
  · exact exists_1120 hm
private theorem exists_block_1121_1140 (m : ℕ) (hlo : 1121 ≤ m) (hhi : m ≤ 1140) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1121 hm
  · exact exists_1122 hm
  · exact exists_1123 hm
  · exact exists_1124 hm
  · exact exists_1125 hm
  · exact exists_1126 hm
  · exact exists_1127 hm
  · exact exists_1128 hm
  · exact exists_1129 hm
  · exact exists_1130 hm
  · exact exists_1131 hm
  · exact exists_1132 hm
  · exact exists_1133 hm
  · exact exists_1134 hm
  · exact exists_1135 hm
  · exact exists_1136 hm
  · exact exists_1137 hm
  · exact exists_1138 hm
  · exact exists_1139 hm
  · exact exists_1140 hm
private theorem exists_block_1141_1150 (m : ℕ) (hlo : 1141 ≤ m) (hhi : m ≤ 1150) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1141 hm
  · exact exists_1142 hm
  · exact exists_1143 hm
  · exact exists_1144 hm
  · exact exists_1145 hm
  · exact exists_1146 hm
  · exact exists_1147 hm
  · exact exists_1148 hm
  · exact exists_1149 hm
  · exact exists_1150 hm

private theorem exists_of_range (m : ℕ) (hn : 1000 < m) (hN : m ≤ 1150) (hm : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1021 with h1021 | h1021
  · exact exists_block_1001_1020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) hm
  rcases Nat.lt_or_ge m 1041 with h1041 | h1041
  · exact exists_block_1021_1040 m h1021 (Nat.lt_succ_iff.mp h1041) hm
  rcases Nat.lt_or_ge m 1061 with h1061 | h1061
  · exact exists_block_1041_1060 m h1041 (Nat.lt_succ_iff.mp h1061) hm
  rcases Nat.lt_or_ge m 1081 with h1081 | h1081
  · exact exists_block_1061_1080 m h1061 (Nat.lt_succ_iff.mp h1081) hm
  rcases Nat.lt_or_ge m 1101 with h1101 | h1101
  · exact exists_block_1081_1100 m h1081 (Nat.lt_succ_iff.mp h1101) hm
  rcases Nat.lt_or_ge m 1121 with h1121 | h1121
  · exact exists_block_1101_1120 m h1101 (Nat.lt_succ_iff.mp h1121) hm
  rcases Nat.lt_or_ge m 1141 with h1141 | h1141
  · exact exists_block_1121_1140 m h1121 (Nat.lt_succ_iff.mp h1141) hm
  exact exists_block_1141_1150 m h1141 hN hm

def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m ≤ 1150 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1150 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN hm
  exact exists_of_range m hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2.H1 := by
  intro h1 h2 m hl hm
  rcases Nat.lt_or_ge 1150 m with h | h
  · exact h2 m h hm
  · exact h1 m hl h hm

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1
