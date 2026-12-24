import OMAReductions.R_oeis_a257230_R2
import Mathlib

/-
  Explicit witnesses for 1001 ≤ k ≤ 1150 of H2 of oeis-a257230.R2.
  The leftover is the same statement for k > 1150.
-/

namespace OMA.R_oeis_a257230_R2_H2_R1

private theorem exists_1001 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1001*(1001+1) ∧ 1001*(1001+1) < q ∧ q-p < 1001 :=
  ⟨1003001, 1003003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1002*(1002+1) ∧ 1002*(1002+1) < q ∧ q-p < 1002 :=
  ⟨1004987, 1005007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1003*(1003+1) ∧ 1003*(1003+1) < q ∧ q-p < 1003 :=
  ⟨1006991, 1007021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1004*(1004+1) ∧ 1004*(1004+1) < q ∧ q-p < 1004 :=
  ⟨1009007, 1009037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1005*(1005+1) ∧ 1005*(1005+1) < q ∧ q-p < 1005 :=
  ⟨1011029, 1011037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1006*(1006+1) ∧ 1006*(1006+1) < q ∧ q-p < 1006 :=
  ⟨1013041, 1013053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1007*(1007+1) ∧ 1007*(1007+1) < q ∧ q-p < 1007 :=
  ⟨1015051, 1015057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1008*(1008+1) ∧ 1008*(1008+1) < q ∧ q-p < 1008 :=
  ⟨1017061, 1017077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1009*(1009+1) ∧ 1009*(1009+1) < q ∧ q-p < 1009 :=
  ⟨1019077, 1019093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1010*(1010+1) ∧ 1010*(1010+1) < q ∧ q-p < 1010 :=
  ⟨1021093, 1021123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1011*(1011+1) ∧ 1011*(1011+1) < q ∧ q-p < 1011 :=
  ⟨1023107, 1023133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1012*(1012+1) ∧ 1012*(1012+1) < q ∧ q-p < 1012 :=
  ⟨1025153, 1025161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1013*(1013+1) ∧ 1013*(1013+1) < q ∧ q-p < 1013 :=
  ⟨1027181, 1027189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1014*(1014+1) ∧ 1014*(1014+1) < q ∧ q-p < 1014 :=
  ⟨1029209, 1029247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1015*(1015+1) ∧ 1015*(1015+1) < q ∧ q-p < 1015 :=
  ⟨1031231, 1031267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1016*(1016+1) ∧ 1016*(1016+1) < q ∧ q-p < 1016 :=
  ⟨1033271, 1033273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1017*(1017+1) ∧ 1017*(1017+1) < q ∧ q-p < 1017 :=
  ⟨1035301, 1035313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1018*(1018+1) ∧ 1018*(1018+1) < q ∧ q-p < 1018 :=
  ⟨1037339, 1037347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1019*(1019+1) ∧ 1019*(1019+1) < q ∧ q-p < 1019 :=
  ⟨1039351, 1039387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1020*(1020+1) ∧ 1020*(1020+1) < q ∧ q-p < 1020 :=
  ⟨1041373, 1041421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1021*(1021+1) ∧ 1021*(1021+1) < q ∧ q-p < 1021 :=
  ⟨1043453, 1043467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1022*(1022+1) ∧ 1022*(1022+1) < q ∧ q-p < 1022 :=
  ⟨1045493, 1045507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1023*(1023+1) ∧ 1023*(1023+1) < q ∧ q-p < 1023 :=
  ⟨1047551, 1047559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1024*(1024+1) ∧ 1024*(1024+1) < q ∧ q-p < 1024 :=
  ⟨1049599, 1049603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1025*(1025+1) ∧ 1025*(1025+1) < q ∧ q-p < 1025 :=
  ⟨1051649, 1051663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1026*(1026+1) ∧ 1026*(1026+1) < q ∧ q-p < 1026 :=
  ⟨1053697, 1053707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1027*(1027+1) ∧ 1027*(1027+1) < q ∧ q-p < 1027 :=
  ⟨1055741, 1055771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1028*(1028+1) ∧ 1028*(1028+1) < q ∧ q-p < 1028 :=
  ⟨1057807, 1057831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1029*(1029+1) ∧ 1029*(1029+1) < q ∧ q-p < 1029 :=
  ⟨1059857, 1059871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1030*(1030+1) ∧ 1030*(1030+1) < q ∧ q-p < 1030 :=
  ⟨1061917, 1061959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1031*(1031+1) ∧ 1031*(1031+1) < q ∧ q-p < 1031 :=
  ⟨1063987, 1063999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1032*(1032+1) ∧ 1032*(1032+1) < q ∧ q-p < 1032 :=
  ⟨1066049, 1066063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1033*(1033+1) ∧ 1033*(1033+1) < q ∧ q-p < 1033 :=
  ⟨1068113, 1068131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1034*(1034+1) ∧ 1034*(1034+1) < q ∧ q-p < 1034 :=
  ⟨1070189, 1070197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1035*(1035+1) ∧ 1035*(1035+1) < q ∧ q-p < 1035 :=
  ⟨1072231, 1072301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1036*(1036+1) ∧ 1036*(1036+1) < q ∧ q-p < 1036 :=
  ⟨1074329, 1074343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1037*(1037+1) ∧ 1037*(1037+1) < q ∧ q-p < 1037 :=
  ⟨1076401, 1076417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1038*(1038+1) ∧ 1038*(1038+1) < q ∧ q-p < 1038 :=
  ⟨1078471, 1078489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1039*(1039+1) ∧ 1039*(1039+1) < q ∧ q-p < 1039 :=
  ⟨1080559, 1080589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1040*(1040+1) ∧ 1040*(1040+1) < q ∧ q-p < 1040 :=
  ⟨1082629, 1082647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1041*(1041+1) ∧ 1041*(1041+1) < q ∧ q-p < 1041 :=
  ⟨1084711, 1084723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1042*(1042+1) ∧ 1042*(1042+1) < q ∧ q-p < 1042 :=
  ⟨1086791, 1086809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1043*(1043+1) ∧ 1043*(1043+1) < q ∧ q-p < 1043 :=
  ⟨1088851, 1088903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1044*(1044+1) ∧ 1044*(1044+1) < q ∧ q-p < 1044 :=
  ⟨1090979, 1090997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1045*(1045+1) ∧ 1045*(1045+1) < q ∧ q-p < 1045 :=
  ⟨1093069, 1093087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1046*(1046+1) ∧ 1046*(1046+1) < q ∧ q-p < 1046 :=
  ⟨1095161, 1095169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1047*(1047+1) ∧ 1047*(1047+1) < q ∧ q-p < 1047 :=
  ⟨1097237, 1097267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1048*(1048+1) ∧ 1048*(1048+1) < q ∧ q-p < 1048 :=
  ⟨1099337, 1099363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1049*(1049+1) ∧ 1049*(1049+1) < q ∧ q-p < 1049 :=
  ⟨1101439, 1101467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1050*(1050+1) ∧ 1050*(1050+1) < q ∧ q-p < 1050 :=
  ⟨1103549, 1103561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1051*(1051+1) ∧ 1051*(1051+1) < q ∧ q-p < 1051 :=
  ⟨1105651, 1105661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1052*(1052+1) ∧ 1052*(1052+1) < q ∧ q-p < 1052 :=
  ⟨1107751, 1107763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1053*(1053+1) ∧ 1053*(1053+1) < q ∧ q-p < 1053 :=
  ⟨1109861, 1109869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1054*(1054+1) ∧ 1054*(1054+1) < q ∧ q-p < 1054 :=
  ⟨1111967, 1111991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1055*(1055+1) ∧ 1055*(1055+1) < q ∧ q-p < 1055 :=
  ⟨1114063, 1114111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1056*(1056+1) ∧ 1056*(1056+1) < q ∧ q-p < 1056 :=
  ⟨1116187, 1116209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1057*(1057+1) ∧ 1057*(1057+1) < q ∧ q-p < 1057 :=
  ⟨1118303, 1118309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1058*(1058+1) ∧ 1058*(1058+1) < q ∧ q-p < 1058 :=
  ⟨1120391, 1120423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1059*(1059+1) ∧ 1059*(1059+1) < q ∧ q-p < 1059 :=
  ⟨1122533, 1122551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1060*(1060+1) ∧ 1060*(1060+1) < q ∧ q-p < 1060 :=
  ⟨1124659, 1124681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1061*(1061+1) ∧ 1061*(1061+1) < q ∧ q-p < 1061 :=
  ⟨1126781, 1126787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1062*(1062+1) ∧ 1062*(1062+1) < q ∧ q-p < 1062 :=
  ⟨1128901, 1128917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1063*(1063+1) ∧ 1063*(1063+1) < q ∧ q-p < 1063 :=
  ⟨1131023, 1131047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1064*(1064+1) ∧ 1064*(1064+1) < q ∧ q-p < 1064 :=
  ⟨1133159, 1133173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1065*(1065+1) ∧ 1065*(1065+1) < q ∧ q-p < 1065 :=
  ⟨1135283, 1135291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1066*(1066+1) ∧ 1066*(1066+1) < q ∧ q-p < 1066 :=
  ⟨1137407, 1137427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1067*(1067+1) ∧ 1067*(1067+1) < q ∧ q-p < 1067 :=
  ⟨1139549, 1139557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1068*(1068+1) ∧ 1068*(1068+1) < q ∧ q-p < 1068 :=
  ⟨1141667, 1141717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1069*(1069+1) ∧ 1069*(1069+1) < q ∧ q-p < 1069 :=
  ⟨1143829, 1143851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1070*(1070+1) ∧ 1070*(1070+1) < q ∧ q-p < 1070 :=
  ⟨1145899, 1145971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1071*(1071+1) ∧ 1071*(1071+1) < q ∧ q-p < 1071 :=
  ⟨1148111, 1148167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1072*(1072+1) ∧ 1072*(1072+1) < q ∧ q-p < 1072 :=
  ⟨1150249, 1150301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1073*(1073+1) ∧ 1073*(1073+1) < q ∧ q-p < 1073 :=
  ⟨1152397, 1152419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1074*(1074+1) ∧ 1074*(1074+1) < q ∧ q-p < 1074 :=
  ⟨1154539, 1154551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1075*(1075+1) ∧ 1075*(1075+1) < q ∧ q-p < 1075 :=
  ⟨1156699, 1156709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1076*(1076+1) ∧ 1076*(1076+1) < q ∧ q-p < 1076 :=
  ⟨1158847, 1158863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1077*(1077+1) ∧ 1077*(1077+1) < q ∧ q-p < 1077 :=
  ⟨1161001, 1161007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1078*(1078+1) ∧ 1078*(1078+1) < q ∧ q-p < 1078 :=
  ⟨1163159, 1163167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1079*(1079+1) ∧ 1079*(1079+1) < q ∧ q-p < 1079 :=
  ⟨1165303, 1165349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1080*(1080+1) ∧ 1080*(1080+1) < q ∧ q-p < 1080 :=
  ⟨1167473, 1167539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1081*(1081+1) ∧ 1081*(1081+1) < q ∧ q-p < 1081 :=
  ⟨1169633, 1169647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1082*(1082+1) ∧ 1082*(1082+1) < q ∧ q-p < 1082 :=
  ⟨1171801, 1171811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1083*(1083+1) ∧ 1083*(1083+1) < q ∧ q-p < 1083 :=
  ⟨1173961, 1173979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1084*(1084+1) ∧ 1084*(1084+1) < q ∧ q-p < 1084 :=
  ⟨1176137, 1176163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1085*(1085+1) ∧ 1085*(1085+1) < q ∧ q-p < 1085 :=
  ⟨1178297, 1178347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1086*(1086+1) ∧ 1086*(1086+1) < q ∧ q-p < 1086 :=
  ⟨1180477, 1180493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1087*(1087+1) ∧ 1087*(1087+1) < q ∧ q-p < 1087 :=
  ⟨1182611, 1182659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1088*(1088+1) ∧ 1088*(1088+1) < q ∧ q-p < 1088 :=
  ⟨1184797, 1184837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1089*(1089+1) ∧ 1089*(1089+1) < q ∧ q-p < 1089 :=
  ⟨1187009, 1187023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1090*(1090+1) ∧ 1090*(1090+1) < q ∧ q-p < 1090 :=
  ⟨1189189, 1189193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1091*(1091+1) ∧ 1091*(1091+1) < q ∧ q-p < 1091 :=
  ⟨1191353, 1191373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1092*(1092+1) ∧ 1092*(1092+1) < q ∧ q-p < 1092 :=
  ⟨1193537, 1193557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1093*(1093+1) ∧ 1093*(1093+1) < q ∧ q-p < 1093 :=
  ⟨1195741, 1195751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1094*(1094+1) ∧ 1094*(1094+1) < q ∧ q-p < 1094 :=
  ⟨1197929, 1197941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1095*(1095+1) ∧ 1095*(1095+1) < q ∧ q-p < 1095 :=
  ⟨1200109, 1200139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1096*(1096+1) ∧ 1096*(1096+1) < q ∧ q-p < 1096 :=
  ⟨1202303, 1202317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1097*(1097+1) ∧ 1097*(1097+1) < q ∧ q-p < 1097 :=
  ⟨1204493, 1204507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1098*(1098+1) ∧ 1098*(1098+1) < q ∧ q-p < 1098 :=
  ⟨1206701, 1206703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1099*(1099+1) ∧ 1099*(1099+1) < q ∧ q-p < 1099 :=
  ⟨1208873, 1208927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1100*(1100+1) ∧ 1100*(1100+1) < q ∧ q-p < 1100 :=
  ⟨1211087, 1211141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1101*(1101+1) ∧ 1101*(1101+1) < q ∧ q-p < 1101 :=
  ⟨1213301, 1213327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1102*(1102+1) ∧ 1102*(1102+1) < q ∧ q-p < 1102 :=
  ⟨1215499, 1215509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1103*(1103+1) ∧ 1103*(1103+1) < q ∧ q-p < 1103 :=
  ⟨1217687, 1217719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1104*(1104+1) ∧ 1104*(1104+1) < q ∧ q-p < 1104 :=
  ⟨1219919, 1219931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1105*(1105+1) ∧ 1105*(1105+1) < q ∧ q-p < 1105 :=
  ⟨1222129, 1222157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1106*(1106+1) ∧ 1106*(1106+1) < q ∧ q-p < 1106 :=
  ⟨1224337, 1224347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1107*(1107+1) ∧ 1107*(1107+1) < q ∧ q-p < 1107 :=
  ⟨1226549, 1226557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1108*(1108+1) ∧ 1108*(1108+1) < q ∧ q-p < 1108 :=
  ⟨1228763, 1228783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1109*(1109+1) ∧ 1109*(1109+1) < q ∧ q-p < 1109 :=
  ⟨1230967, 1230997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1110*(1110+1) ∧ 1110*(1110+1) < q ∧ q-p < 1110 :=
  ⟨1233209, 1233241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1111*(1111+1) ∧ 1111*(1111+1) < q ∧ q-p < 1111 :=
  ⟨1235431, 1235447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1112*(1112+1) ∧ 1112*(1112+1) < q ∧ q-p < 1112 :=
  ⟨1237627, 1237661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1113*(1113+1) ∧ 1113*(1113+1) < q ∧ q-p < 1113 :=
  ⟨1239877, 1239893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1114*(1114+1) ∧ 1114*(1114+1) < q ∧ q-p < 1114 :=
  ⟨1242107, 1242119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1115*(1115+1) ∧ 1115*(1115+1) < q ∧ q-p < 1115 :=
  ⟨1244333, 1244357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1116*(1116+1) ∧ 1116*(1116+1) < q ∧ q-p < 1116 :=
  ⟨1246561, 1246573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1117*(1117+1) ∧ 1117*(1117+1) < q ∧ q-p < 1117 :=
  ⟨1248799, 1248809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1118*(1118+1) ∧ 1118*(1118+1) < q ∧ q-p < 1118 :=
  ⟨1251037, 1251043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1119*(1119+1) ∧ 1119*(1119+1) < q ∧ q-p < 1119 :=
  ⟨1253279, 1253323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1120*(1120+1) ∧ 1120*(1120+1) < q ∧ q-p < 1120 :=
  ⟨1255519, 1255549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1121*(1121+1) ∧ 1121*(1121+1) < q ∧ q-p < 1121 :=
  ⟨1257749, 1257787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1122*(1122+1) ∧ 1122*(1122+1) < q ∧ q-p < 1122 :=
  ⟨1259983, 1260011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1123*(1123+1) ∧ 1123*(1123+1) < q ∧ q-p < 1123 :=
  ⟨1262237, 1262269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1124*(1124+1) ∧ 1124*(1124+1) < q ∧ q-p < 1124 :=
  ⟨1264499, 1264537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1125*(1125+1) ∧ 1125*(1125+1) < q ∧ q-p < 1125 :=
  ⟨1266743, 1266751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1126*(1126+1) ∧ 1126*(1126+1) < q ∧ q-p < 1126 :=
  ⟨1269001, 1269007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1127*(1127+1) ∧ 1127*(1127+1) < q ∧ q-p < 1127 :=
  ⟨1271251, 1271293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1128*(1128+1) ∧ 1128*(1128+1) < q ∧ q-p < 1128 :=
  ⟨1273507, 1273541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1129*(1129+1) ∧ 1129*(1129+1) < q ∧ q-p < 1129 :=
  ⟨1275751, 1275779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1130*(1130+1) ∧ 1130*(1130+1) < q ∧ q-p < 1130 :=
  ⟨1278029, 1278031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1131*(1131+1) ∧ 1131*(1131+1) < q ∧ q-p < 1131 :=
  ⟨1280291, 1280297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1132*(1132+1) ∧ 1132*(1132+1) < q ∧ q-p < 1132 :=
  ⟨1282543, 1282571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1133*(1133+1) ∧ 1133*(1133+1) < q ∧ q-p < 1133 :=
  ⟨1284793, 1284823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1134*(1134+1) ∧ 1134*(1134+1) < q ∧ q-p < 1134 :=
  ⟨1287071, 1287101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1135*(1135+1) ∧ 1135*(1135+1) < q ∧ q-p < 1135 :=
  ⟨1289341, 1289363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1136*(1136+1) ∧ 1136*(1136+1) < q ∧ q-p < 1136 :=
  ⟨1291603, 1291637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1137*(1137+1) ∧ 1137*(1137+1) < q ∧ q-p < 1137 :=
  ⟨1293899, 1293917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1138*(1138+1) ∧ 1138*(1138+1) < q ∧ q-p < 1138 :=
  ⟨1296181, 1296187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1139*(1139+1) ∧ 1139*(1139+1) < q ∧ q-p < 1139 :=
  ⟨1298387, 1298467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1140*(1140+1) ∧ 1140*(1140+1) < q ∧ q-p < 1140 :=
  ⟨1300727, 1300751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1141*(1141+1) ∧ 1141*(1141+1) < q ∧ q-p < 1141 :=
  ⟨1303013, 1303031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1142*(1142+1) ∧ 1142*(1142+1) < q ∧ q-p < 1142 :=
  ⟨1305301, 1305307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1143*(1143+1) ∧ 1143*(1143+1) < q ∧ q-p < 1143 :=
  ⟨1307591, 1307627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1144*(1144+1) ∧ 1144*(1144+1) < q ∧ q-p < 1144 :=
  ⟨1309877, 1309883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1145*(1145+1) ∧ 1145*(1145+1) < q ∧ q-p < 1145 :=
  ⟨1312169, 1312177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1146*(1146+1) ∧ 1146*(1146+1) < q ∧ q-p < 1146 :=
  ⟨1314451, 1314463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1147*(1147+1) ∧ 1147*(1147+1) < q ∧ q-p < 1147 :=
  ⟨1316743, 1316761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1148*(1148+1) ∧ 1148*(1148+1) < q ∧ q-p < 1148 :=
  ⟨1319033, 1319053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1149*(1149+1) ∧ 1149*(1149+1) < q ∧ q-p < 1149 :=
  ⟨1321349, 1321351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1150*(1150+1) ∧ 1150*(1150+1) < q ∧ q-p < 1150 :=
  ⟨1323649, 1323659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1020) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1021_1040 (k : ℕ) (hlo : 1021 ≤ k) (hhi : k ≤ 1040) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1041_1060 (k : ℕ) (hlo : 1041 ≤ k) (hhi : k ≤ 1060) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1061_1080 (k : ℕ) (hlo : 1061 ≤ k) (hhi : k ≤ 1080) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1081_1100 (k : ℕ) (hlo : 1081 ≤ k) (hhi : k ≤ 1100) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1101_1120 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1120) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1121_1140 (k : ℕ) (hlo : 1121 ≤ k) (hhi : k ≤ 1140) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem exists_block_1141_1150 (k : ℕ) (hlo : 1141 ≤ k) (hhi : k ≤ 1150) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hlo : 1001 ≤ k) (hN : k ≤ 1150) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1021 with h1021 | h1021
  · exact exists_block_1001_1020 k hlo (Nat.lt_succ_iff.mp h1021)
  rcases Nat.lt_or_ge k 1041 with h1041 | h1041
  · exact exists_block_1021_1040 k h1021 (Nat.lt_succ_iff.mp h1041)
  rcases Nat.lt_or_ge k 1061 with h1061 | h1061
  · exact exists_block_1041_1060 k h1041 (Nat.lt_succ_iff.mp h1061)
  rcases Nat.lt_or_ge k 1081 with h1081 | h1081
  · exact exists_block_1061_1080 k h1061 (Nat.lt_succ_iff.mp h1081)
  rcases Nat.lt_or_ge k 1101 with h1101 | h1101
  · exact exists_block_1081_1100 k h1081 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge k 1121 with h1121 | h1121
  · exact exists_block_1101_1120 k h1101 (Nat.lt_succ_iff.mp h1121)
  rcases Nat.lt_or_ge k 1141 with h1141 | h1141
  · exact exists_block_1121_1140 k h1121 (Nat.lt_succ_iff.mp h1141)
  exact exists_block_1141_1150 k h1141 hN

def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → k ≤ 1150 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop :=
  ∀ k : ℕ, 1150 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 1150 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a257230_R2_H2_R1
