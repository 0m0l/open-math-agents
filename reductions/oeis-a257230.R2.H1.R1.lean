import OMAReductions.R_oeis_a257230_R2
import Mathlib

/-
  Explicit witnesses for 1001 ≤ k ≤ 1150 of H1 of oeis-a257230.R2.
  The leftover is the same statement for k > 1150.
-/

namespace OMA.R_oeis_a257230_R2_H1_R1

private theorem exists_1001 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1001^2 ∧ 1001^2 < q ∧ q-p < 1001 :=
  ⟨1001989, 1002017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1002^2 ∧ 1002^2 < q ∧ q-p < 1002 :=
  ⟨1003963, 1004027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1003^2 ∧ 1003^2 < q ∧ q-p < 1003 :=
  ⟨1006007, 1006021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1004^2 ∧ 1004^2 < q ∧ q-p < 1004 :=
  ⟨1008013, 1008017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1005^2 ∧ 1005^2 < q ∧ q-p < 1005 :=
  ⟨1010003, 1010033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1006^2 ∧ 1006^2 < q ∧ q-p < 1006 :=
  ⟨1012031, 1012043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1007^2 ∧ 1007^2 < q ∧ q-p < 1007 :=
  ⟨1014037, 1014061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1008^2 ∧ 1008^2 < q ∧ q-p < 1008 :=
  ⟨1016053, 1016069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1009^2 ∧ 1009^2 < q ∧ q-p < 1009 :=
  ⟨1018057, 1018091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1010^2 ∧ 1010^2 < q ∧ q-p < 1010 :=
  ⟨1020079, 1020101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1011^2 ∧ 1011^2 < q ∧ q-p < 1011 :=
  ⟨1022113, 1022123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1012^2 ∧ 1012^2 < q ∧ q-p < 1012 :=
  ⟨1024103, 1024151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1013^2 ∧ 1013^2 < q ∧ q-p < 1013 :=
  ⟨1026167, 1026197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1014^2 ∧ 1014^2 < q ∧ q-p < 1014 :=
  ⟨1028191, 1028201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1015^2 ∧ 1015^2 < q ∧ q-p < 1015 :=
  ⟨1030219, 1030241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1016^2 ∧ 1016^2 < q ∧ q-p < 1016 :=
  ⟨1032233, 1032259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1017^2 ∧ 1017^2 < q ∧ q-p < 1017 :=
  ⟨1034281, 1034309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1018^2 ∧ 1018^2 < q ∧ q-p < 1018 :=
  ⟨1036319, 1036327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1019^2 ∧ 1019^2 < q ∧ q-p < 1019 :=
  ⟨1038337, 1038383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1020^2 ∧ 1020^2 < q ∧ q-p < 1020 :=
  ⟨1040387, 1040407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1021^2 ∧ 1021^2 < q ∧ q-p < 1021 :=
  ⟨1042439, 1042451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1022^2 ∧ 1022^2 < q ∧ q-p < 1022 :=
  ⟨1044479, 1044509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1023^2 ∧ 1023^2 < q ∧ q-p < 1023 :=
  ⟨1046527, 1046557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1024^2 ∧ 1024^2 < q ∧ q-p < 1024 :=
  ⟨1048573, 1048583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1025^2 ∧ 1025^2 < q ∧ q-p < 1025 :=
  ⟨1050611, 1050631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1026^2 ∧ 1026^2 < q ∧ q-p < 1026 :=
  ⟨1052663, 1052693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1027^2 ∧ 1027^2 < q ∧ q-p < 1027 :=
  ⟨1054723, 1054733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1028^2 ∧ 1028^2 < q ∧ q-p < 1028 :=
  ⟨1056779, 1056793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1029^2 ∧ 1029^2 < q ∧ q-p < 1029 :=
  ⟨1058839, 1058861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1030^2 ∧ 1030^2 < q ∧ q-p < 1030 :=
  ⟨1060883, 1060937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1031^2 ∧ 1031^2 < q ∧ q-p < 1031 :=
  ⟨1062949, 1062977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1032^2 ∧ 1032^2 < q ∧ q-p < 1032 :=
  ⟨1065019, 1065037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1033^2 ∧ 1033^2 < q ∧ q-p < 1033 :=
  ⟨1067083, 1067137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1034^2 ∧ 1034^2 < q ∧ q-p < 1034 :=
  ⟨1069141, 1069171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1035^2 ∧ 1035^2 < q ∧ q-p < 1035 :=
  ⟨1071223, 1071227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1036^2 ∧ 1036^2 < q ∧ q-p < 1036 :=
  ⟨1073279, 1073297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1037^2 ∧ 1037^2 < q ∧ q-p < 1037 :=
  ⟨1075357, 1075391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1038^2 ∧ 1038^2 < q ∧ q-p < 1038 :=
  ⟨1077421, 1077449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1039^2 ∧ 1039^2 < q ∧ q-p < 1039 :=
  ⟨1079509, 1079527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1040^2 ∧ 1040^2 < q ∧ q-p < 1040 :=
  ⟨1081583, 1081631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1041^2 ∧ 1041^2 < q ∧ q-p < 1041 :=
  ⟨1083659, 1083689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1042^2 ∧ 1042^2 < q ∧ q-p < 1042 :=
  ⟨1085753, 1085767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1043^2 ∧ 1043^2 < q ∧ q-p < 1043 :=
  ⟨1087843, 1087861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1044^2 ∧ 1044^2 < q ∧ q-p < 1044 :=
  ⟨1089919, 1089941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1045^2 ∧ 1045^2 < q ∧ q-p < 1045 :=
  ⟨1092023, 1092041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1046^2 ∧ 1046^2 < q ∧ q-p < 1046 :=
  ⟨1094101, 1094123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1047^2 ∧ 1047^2 < q ∧ q-p < 1047 :=
  ⟨1096201, 1096219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1048^2 ∧ 1048^2 < q ∧ q-p < 1048 :=
  ⟨1098301, 1098311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1049^2 ∧ 1049^2 < q ∧ q-p < 1049 :=
  ⟨1100387, 1100419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1050^2 ∧ 1050^2 < q ∧ q-p < 1050 :=
  ⟨1102483, 1102523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1051^2 ∧ 1051^2 < q ∧ q-p < 1051 :=
  ⟨1104599, 1104613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1052^2 ∧ 1052^2 < q ∧ q-p < 1052 :=
  ⟨1106689, 1106741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1053^2 ∧ 1053^2 < q ∧ q-p < 1053 :=
  ⟨1108801, 1108817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1054^2 ∧ 1054^2 < q ∧ q-p < 1054 :=
  ⟨1110913, 1110917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1055^2 ∧ 1055^2 < q ∧ q-p < 1055 :=
  ⟨1113019, 1113029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1056^2 ∧ 1056^2 < q ∧ q-p < 1056 :=
  ⟨1115131, 1115189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1057^2 ∧ 1057^2 < q ∧ q-p < 1057 :=
  ⟨1117247, 1117253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1058^2 ∧ 1058^2 < q ∧ q-p < 1058 :=
  ⟨1119359, 1119389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1059^2 ∧ 1059^2 < q ∧ q-p < 1059 :=
  ⟨1121453, 1121509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1060^2 ∧ 1060^2 < q ∧ q-p < 1060 :=
  ⟨1123597, 1123601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1061^2 ∧ 1061^2 < q ∧ q-p < 1061 :=
  ⟨1125713, 1125739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1062^2 ∧ 1062^2 < q ∧ q-p < 1062 :=
  ⟨1127837, 1127849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1063^2 ∧ 1063^2 < q ∧ q-p < 1063 :=
  ⟨1129963, 1129991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1064^2 ∧ 1064^2 < q ∧ q-p < 1064 :=
  ⟨1132091, 1132123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1065^2 ∧ 1065^2 < q ∧ q-p < 1065 :=
  ⟨1134193, 1134239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1066^2 ∧ 1066^2 < q ∧ q-p < 1066 :=
  ⟨1136339, 1136357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1067^2 ∧ 1067^2 < q ∧ q-p < 1067 :=
  ⟨1138483, 1138519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1068^2 ∧ 1068^2 < q ∧ q-p < 1068 :=
  ⟨1140619, 1140637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1069^2 ∧ 1069^2 < q ∧ q-p < 1069 :=
  ⟨1142759, 1142773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1070^2 ∧ 1070^2 < q ∧ q-p < 1070 :=
  ⟨1144889, 1144901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1071^2 ∧ 1071^2 < q ∧ q-p < 1071 :=
  ⟨1147039, 1147043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1072^2 ∧ 1072^2 < q ∧ q-p < 1072 :=
  ⟨1149167, 1149191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1073^2 ∧ 1073^2 < q ∧ q-p < 1073 :=
  ⟨1151327, 1151333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1074^2 ∧ 1074^2 < q ∧ q-p < 1074 :=
  ⟨1153463, 1153483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1075^2 ∧ 1075^2 < q ∧ q-p < 1075 :=
  ⟨1155619, 1155629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1076^2 ∧ 1076^2 < q ∧ q-p < 1076 :=
  ⟨1157773, 1157791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1077^2 ∧ 1077^2 < q ∧ q-p < 1077 :=
  ⟨1159919, 1159967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1078^2 ∧ 1078^2 < q ∧ q-p < 1078 :=
  ⟨1162081, 1162093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1079^2 ∧ 1079^2 < q ∧ q-p < 1079 :=
  ⟨1164221, 1164253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1080^2 ∧ 1080^2 < q ∧ q-p < 1080 :=
  ⟨1166393, 1166401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1081^2 ∧ 1081^2 < q ∧ q-p < 1081 :=
  ⟨1168553, 1168619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1082^2 ∧ 1082^2 < q ∧ q-p < 1082 :=
  ⟨1170721, 1170727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1083^2 ∧ 1083^2 < q ∧ q-p < 1083 :=
  ⟨1172867, 1172893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1084^2 ∧ 1084^2 < q ∧ q-p < 1084 :=
  ⟨1175039, 1175071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1085^2 ∧ 1085^2 < q ∧ q-p < 1085 :=
  ⟨1177223, 1177237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1086^2 ∧ 1086^2 < q ∧ q-p < 1086 :=
  ⟨1179389, 1179403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1087^2 ∧ 1087^2 < q ∧ q-p < 1087 :=
  ⟨1181563, 1181573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1088^2 ∧ 1088^2 < q ∧ q-p < 1088 :=
  ⟨1183739, 1183753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1089^2 ∧ 1089^2 < q ∧ q-p < 1089 :=
  ⟨1185907, 1185929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1090^2 ∧ 1090^2 < q ∧ q-p < 1090 :=
  ⟨1188073, 1188149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1091^2 ∧ 1091^2 < q ∧ q-p < 1091 :=
  ⟨1190279, 1190291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1092^2 ∧ 1092^2 < q ∧ q-p < 1092 :=
  ⟨1192453, 1192469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1093^2 ∧ 1093^2 < q ∧ q-p < 1093 :=
  ⟨1194631, 1194659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1094^2 ∧ 1094^2 < q ∧ q-p < 1094 :=
  ⟨1196813, 1196837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1095^2 ∧ 1095^2 < q ∧ q-p < 1095 :=
  ⟨1198999, 1199039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1096^2 ∧ 1096^2 < q ∧ q-p < 1096 :=
  ⟨1201201, 1201217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1097^2 ∧ 1097^2 < q ∧ q-p < 1097 :=
  ⟨1203361, 1203421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1098^2 ∧ 1098^2 < q ∧ q-p < 1098 :=
  ⟨1205563, 1205609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1099^2 ∧ 1099^2 < q ∧ q-p < 1099 :=
  ⟨1207769, 1207841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1100^2 ∧ 1100^2 < q ∧ q-p < 1100 :=
  ⟨1209979, 1210003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1101^2 ∧ 1101^2 < q ∧ q-p < 1101 :=
  ⟨1212199, 1212221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1102^2 ∧ 1102^2 < q ∧ q-p < 1102 :=
  ⟨1214401, 1214407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1103^2 ∧ 1103^2 < q ∧ q-p < 1103 :=
  ⟨1216603, 1216619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1104^2 ∧ 1104^2 < q ∧ q-p < 1104 :=
  ⟨1218787, 1218821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1105^2 ∧ 1105^2 < q ∧ q-p < 1105 :=
  ⟨1221019, 1221029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1106^2 ∧ 1106^2 < q ∧ q-p < 1106 :=
  ⟨1223231, 1223237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1107^2 ∧ 1107^2 < q ∧ q-p < 1107 :=
  ⟨1225409, 1225459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1108^2 ∧ 1108^2 < q ∧ q-p < 1108 :=
  ⟨1227659, 1227683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1109^2 ∧ 1109^2 < q ∧ q-p < 1109 :=
  ⟨1229873, 1229897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1110^2 ∧ 1110^2 < q ∧ q-p < 1110 :=
  ⟨1232089, 1232171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1111^2 ∧ 1111^2 < q ∧ q-p < 1111 :=
  ⟨1234309, 1234333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1112^2 ∧ 1112^2 < q ∧ q-p < 1112 :=
  ⟨1236541, 1236553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1113^2 ∧ 1113^2 < q ∧ q-p < 1113 :=
  ⟨1238767, 1238771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1114^2 ∧ 1114^2 < q ∧ q-p < 1114 :=
  ⟨1240991, 1240999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1115^2 ∧ 1115^2 < q ∧ q-p < 1115 :=
  ⟨1243211, 1243271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1116^2 ∧ 1116^2 < q ∧ q-p < 1116 :=
  ⟨1245451, 1245479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1117^2 ∧ 1117^2 < q ∧ q-p < 1117 :=
  ⟨1247663, 1247693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1118^2 ∧ 1118^2 < q ∧ q-p < 1118 :=
  ⟨1249921, 1249939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1119^2 ∧ 1119^2 < q ∧ q-p < 1119 :=
  ⟨1252159, 1252177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1120^2 ∧ 1120^2 < q ∧ q-p < 1120 :=
  ⟨1254377, 1254427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1121^2 ∧ 1121^2 < q ∧ q-p < 1121 :=
  ⟨1256621, 1256659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1122^2 ∧ 1122^2 < q ∧ q-p < 1122 :=
  ⟨1258877, 1258889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1123^2 ∧ 1123^2 < q ∧ q-p < 1123 :=
  ⟨1261121, 1261133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1124^2 ∧ 1124^2 < q ∧ q-p < 1124 :=
  ⟨1263373, 1263377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1125^2 ∧ 1125^2 < q ∧ q-p < 1125 :=
  ⟨1265623, 1265639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1126^2 ∧ 1126^2 < q ∧ q-p < 1126 :=
  ⟨1267873, 1267883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1127^2 ∧ 1127^2 < q ∧ q-p < 1127 :=
  ⟨1270123, 1270141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1128^2 ∧ 1128^2 < q ∧ q-p < 1128 :=
  ⟨1272379, 1272409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1129^2 ∧ 1129^2 < q ∧ q-p < 1129 :=
  ⟨1274633, 1274671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1130^2 ∧ 1130^2 < q ∧ q-p < 1130 :=
  ⟨1276897, 1276903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1131^2 ∧ 1131^2 < q ∧ q-p < 1131 :=
  ⟨1279141, 1279163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1132^2 ∧ 1132^2 < q ∧ q-p < 1132 :=
  ⟨1281407, 1281431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1133^2 ∧ 1133^2 < q ∧ q-p < 1133 :=
  ⟨1283683, 1283701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1134^2 ∧ 1134^2 < q ∧ q-p < 1134 :=
  ⟨1285943, 1285969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1135^2 ∧ 1135^2 < q ∧ q-p < 1135 :=
  ⟨1288213, 1288247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1136^2 ∧ 1136^2 < q ∧ q-p < 1136 :=
  ⟨1290491, 1290503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1137^2 ∧ 1137^2 < q ∧ q-p < 1137 :=
  ⟨1292737, 1292783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1138^2 ∧ 1138^2 < q ∧ q-p < 1138 :=
  ⟨1295033, 1295051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1139^2 ∧ 1139^2 < q ∧ q-p < 1139 :=
  ⟨1297313, 1297333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1140^2 ∧ 1140^2 < q ∧ q-p < 1140 :=
  ⟨1299583, 1299601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1141^2 ∧ 1141^2 < q ∧ q-p < 1141 :=
  ⟨1301879, 1301887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1142^2 ∧ 1142^2 < q ∧ q-p < 1142 :=
  ⟨1304137, 1304167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1143^2 ∧ 1143^2 < q ∧ q-p < 1143 :=
  ⟨1306447, 1306451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1144^2 ∧ 1144^2 < q ∧ q-p < 1144 :=
  ⟨1308731, 1308737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1145^2 ∧ 1145^2 < q ∧ q-p < 1145 :=
  ⟨1311001, 1311029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1146^2 ∧ 1146^2 < q ∧ q-p < 1146 :=
  ⟨1313311, 1313317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1147^2 ∧ 1147^2 < q ∧ q-p < 1147 :=
  ⟨1315607, 1315621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1148^2 ∧ 1148^2 < q ∧ q-p < 1148 :=
  ⟨1317887, 1317917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1149^2 ∧ 1149^2 < q ∧ q-p < 1149 :=
  ⟨1320199, 1320211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1150^2 ∧ 1150^2 < q ∧ q-p < 1150 :=
  ⟨1322483, 1322501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1020) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
  ∀ k : ℕ, 1000 < k → k ≤ 1150 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop :=
  ∀ k : ℕ, 1150 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2.H1 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 1150 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a257230_R2_H1_R1
