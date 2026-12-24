import OMAReductions.R_oeis_a304822_R1_H2_R1
import Mathlib

/-
  Every p with 1001 ≤ p ≤ 1150: if p is prime there is a prime 5 ≤ q < p^2 with p ∣ q + 1.
  The leftover is every p > 1150.
-/

namespace OMA.R_oeis_a304822_R1_H2_R1_H1_R1

private theorem exists_1001 (hp : Nat.Prime 1001) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1001^2 ∧ 1001 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1002^2 ∧ 1002 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1003^2 ∧ 1003 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1004^2 ∧ 1004 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1005^2 ∧ 1005 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1006^2 ∧ 1006 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1007^2 ∧ 1007 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1008^2 ∧ 1008 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1009^2 ∧ 1009 ∣ q+1 :=
  ⟨2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hp : Nat.Prime 1010) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1010^2 ∧ 1010 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1011^2 ∧ 1011 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1012^2 ∧ 1012 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1013^2 ∧ 1013 ∣ q+1 :=
  ⟨4051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : Nat.Prime 1014) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1014^2 ∧ 1014 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1015^2 ∧ 1015 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1016^2 ∧ 1016 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1017^2 ∧ 1017 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1018^2 ∧ 1018 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1019^2 ∧ 1019 ∣ q+1 :=
  ⟨6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hp : Nat.Prime 1020) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1020^2 ∧ 1020 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1021^2 ∧ 1021 ∣ q+1 :=
  ⟨8167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hp : Nat.Prime 1022) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1022^2 ∧ 1022 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1023^2 ∧ 1023 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1024^2 ∧ 1024 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1025^2 ∧ 1025 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1026^2 ∧ 1026 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1027^2 ∧ 1027 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1028^2 ∧ 1028 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1029^2 ∧ 1029 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1030^2 ∧ 1030 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1031^2 ∧ 1031 ∣ q+1 :=
  ⟨28867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : Nat.Prime 1032) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1032^2 ∧ 1032 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1033^2 ∧ 1033 ∣ q+1 :=
  ⟨6197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hp : Nat.Prime 1034) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1034^2 ∧ 1034 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1035^2 ∧ 1035 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1036^2 ∧ 1036 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1037^2 ∧ 1037 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1038^2 ∧ 1038 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1039^2 ∧ 1039 ∣ q+1 :=
  ⟨8311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hp : Nat.Prime 1040) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1040^2 ∧ 1040 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1041^2 ∧ 1041 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1042^2 ∧ 1042 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1043^2 ∧ 1043 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1044^2 ∧ 1044 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1045^2 ∧ 1045 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1046^2 ∧ 1046 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1047^2 ∧ 1047 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1048^2 ∧ 1048 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1049^2 ∧ 1049 ∣ q+1 :=
  ⟨31469, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : Nat.Prime 1050) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1050^2 ∧ 1050 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1051^2 ∧ 1051 ∣ q+1 :=
  ⟨12611, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hp : Nat.Prime 1052) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1052^2 ∧ 1052 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1053^2 ∧ 1053 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1054^2 ∧ 1054 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1055^2 ∧ 1055 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1056^2 ∧ 1056 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1057^2 ∧ 1057 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1058^2 ∧ 1058 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1059^2 ∧ 1059 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1060^2 ∧ 1060 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1061^2 ∧ 1061 ∣ q+1 :=
  ⟨4243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : Nat.Prime 1062) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1062^2 ∧ 1062 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1063^2 ∧ 1063 ∣ q+1 :=
  ⟨46771, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hp : Nat.Prime 1064) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1064^2 ∧ 1064 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1065^2 ∧ 1065 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1066^2 ∧ 1066 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1067^2 ∧ 1067 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1068^2 ∧ 1068 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1069^2 ∧ 1069 ∣ q+1 :=
  ⟨2137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hp : Nat.Prime 1070) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1070^2 ∧ 1070 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1071^2 ∧ 1071 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1072^2 ∧ 1072 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1073^2 ∧ 1073 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1074^2 ∧ 1074 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1075^2 ∧ 1075 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1076^2 ∧ 1076 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1077^2 ∧ 1077 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1078^2 ∧ 1078 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1079^2 ∧ 1079 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1080^2 ∧ 1080 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1081^2 ∧ 1081 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1082^2 ∧ 1082 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1083^2 ∧ 1083 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1084^2 ∧ 1084 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1085^2 ∧ 1085 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1086^2 ∧ 1086 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1087^2 ∧ 1087 ∣ q+1 :=
  ⟨6521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hp : Nat.Prime 1088) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1088^2 ∧ 1088 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1089^2 ∧ 1089 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1090^2 ∧ 1090 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1091^2 ∧ 1091 ∣ q+1 :=
  ⟨4363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : Nat.Prime 1092) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1092^2 ∧ 1092 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1093^2 ∧ 1093 ∣ q+1 :=
  ⟨21859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hp : Nat.Prime 1094) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1094^2 ∧ 1094 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1095^2 ∧ 1095 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1096^2 ∧ 1096 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1097^2 ∧ 1097 ∣ q+1 :=
  ⟨6581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hp : Nat.Prime 1098) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1098^2 ∧ 1098 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1099^2 ∧ 1099 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1100^2 ∧ 1100 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1101^2 ∧ 1101 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1102^2 ∧ 1102 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1103^2 ∧ 1103 ∣ q+1 :=
  ⟨19853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : Nat.Prime 1104) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1104^2 ∧ 1104 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1105^2 ∧ 1105 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1106^2 ∧ 1106 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1107^2 ∧ 1107 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1108^2 ∧ 1108 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1109^2 ∧ 1109 ∣ q+1 :=
  ⟨6653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hp : Nat.Prime 1110) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1110^2 ∧ 1110 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1111^2 ∧ 1111 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1112^2 ∧ 1112 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1113^2 ∧ 1113 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1114^2 ∧ 1114 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1115^2 ∧ 1115 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1116^2 ∧ 1116 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1117^2 ∧ 1117 ∣ q+1 :=
  ⟨6701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hp : Nat.Prime 1118) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1118^2 ∧ 1118 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1119^2 ∧ 1119 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1120^2 ∧ 1120 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1121^2 ∧ 1121 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1122^2 ∧ 1122 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1123^2 ∧ 1123 ∣ q+1 :=
  ⟨6737, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hp : Nat.Prime 1124) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1124^2 ∧ 1124 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1125^2 ∧ 1125 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1126^2 ∧ 1126 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1127^2 ∧ 1127 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1128^2 ∧ 1128 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1129^2 ∧ 1129 ∣ q+1 :=
  ⟨42901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hp : Nat.Prime 1130) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1130^2 ∧ 1130 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1131^2 ∧ 1131 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1132^2 ∧ 1132 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1133^2 ∧ 1133 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1134^2 ∧ 1134 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1135^2 ∧ 1135 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1136^2 ∧ 1136 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1137^2 ∧ 1137 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1138^2 ∧ 1138 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1139^2 ∧ 1139 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1140^2 ∧ 1140 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1141^2 ∧ 1141 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1142^2 ∧ 1142 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1143^2 ∧ 1143 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1144^2 ∧ 1144 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1145^2 ∧ 1145 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1146^2 ∧ 1146 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1147^2 ∧ 1147 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1148^2 ∧ 1148 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1149^2 ∧ 1149 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < 1150^2 ∧ 1150 ∣ q+1 :=
  absurd hp (by norm_num)
private theorem exists_block_1001_1020 (p : ℕ) (hlo : 1001 ≤ p) (hhi : p ≤ 1020) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1001 hp
  · exact exists_1002 hp
  · exact exists_1003 hp
  · exact exists_1004 hp
  · exact exists_1005 hp
  · exact exists_1006 hp
  · exact exists_1007 hp
  · exact exists_1008 hp
  · exact exists_1009 hp
  · exact exists_1010 hp
  · exact exists_1011 hp
  · exact exists_1012 hp
  · exact exists_1013 hp
  · exact exists_1014 hp
  · exact exists_1015 hp
  · exact exists_1016 hp
  · exact exists_1017 hp
  · exact exists_1018 hp
  · exact exists_1019 hp
  · exact exists_1020 hp
private theorem exists_block_1021_1040 (p : ℕ) (hlo : 1021 ≤ p) (hhi : p ≤ 1040) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1021 hp
  · exact exists_1022 hp
  · exact exists_1023 hp
  · exact exists_1024 hp
  · exact exists_1025 hp
  · exact exists_1026 hp
  · exact exists_1027 hp
  · exact exists_1028 hp
  · exact exists_1029 hp
  · exact exists_1030 hp
  · exact exists_1031 hp
  · exact exists_1032 hp
  · exact exists_1033 hp
  · exact exists_1034 hp
  · exact exists_1035 hp
  · exact exists_1036 hp
  · exact exists_1037 hp
  · exact exists_1038 hp
  · exact exists_1039 hp
  · exact exists_1040 hp
private theorem exists_block_1041_1060 (p : ℕ) (hlo : 1041 ≤ p) (hhi : p ≤ 1060) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1041 hp
  · exact exists_1042 hp
  · exact exists_1043 hp
  · exact exists_1044 hp
  · exact exists_1045 hp
  · exact exists_1046 hp
  · exact exists_1047 hp
  · exact exists_1048 hp
  · exact exists_1049 hp
  · exact exists_1050 hp
  · exact exists_1051 hp
  · exact exists_1052 hp
  · exact exists_1053 hp
  · exact exists_1054 hp
  · exact exists_1055 hp
  · exact exists_1056 hp
  · exact exists_1057 hp
  · exact exists_1058 hp
  · exact exists_1059 hp
  · exact exists_1060 hp
private theorem exists_block_1061_1080 (p : ℕ) (hlo : 1061 ≤ p) (hhi : p ≤ 1080) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1061 hp
  · exact exists_1062 hp
  · exact exists_1063 hp
  · exact exists_1064 hp
  · exact exists_1065 hp
  · exact exists_1066 hp
  · exact exists_1067 hp
  · exact exists_1068 hp
  · exact exists_1069 hp
  · exact exists_1070 hp
  · exact exists_1071 hp
  · exact exists_1072 hp
  · exact exists_1073 hp
  · exact exists_1074 hp
  · exact exists_1075 hp
  · exact exists_1076 hp
  · exact exists_1077 hp
  · exact exists_1078 hp
  · exact exists_1079 hp
  · exact exists_1080 hp
private theorem exists_block_1081_1100 (p : ℕ) (hlo : 1081 ≤ p) (hhi : p ≤ 1100) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1081 hp
  · exact exists_1082 hp
  · exact exists_1083 hp
  · exact exists_1084 hp
  · exact exists_1085 hp
  · exact exists_1086 hp
  · exact exists_1087 hp
  · exact exists_1088 hp
  · exact exists_1089 hp
  · exact exists_1090 hp
  · exact exists_1091 hp
  · exact exists_1092 hp
  · exact exists_1093 hp
  · exact exists_1094 hp
  · exact exists_1095 hp
  · exact exists_1096 hp
  · exact exists_1097 hp
  · exact exists_1098 hp
  · exact exists_1099 hp
  · exact exists_1100 hp
private theorem exists_block_1101_1120 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1120) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1101 hp
  · exact exists_1102 hp
  · exact exists_1103 hp
  · exact exists_1104 hp
  · exact exists_1105 hp
  · exact exists_1106 hp
  · exact exists_1107 hp
  · exact exists_1108 hp
  · exact exists_1109 hp
  · exact exists_1110 hp
  · exact exists_1111 hp
  · exact exists_1112 hp
  · exact exists_1113 hp
  · exact exists_1114 hp
  · exact exists_1115 hp
  · exact exists_1116 hp
  · exact exists_1117 hp
  · exact exists_1118 hp
  · exact exists_1119 hp
  · exact exists_1120 hp
private theorem exists_block_1121_1140 (p : ℕ) (hlo : 1121 ≤ p) (hhi : p ≤ 1140) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1121 hp
  · exact exists_1122 hp
  · exact exists_1123 hp
  · exact exists_1124 hp
  · exact exists_1125 hp
  · exact exists_1126 hp
  · exact exists_1127 hp
  · exact exists_1128 hp
  · exact exists_1129 hp
  · exact exists_1130 hp
  · exact exists_1131 hp
  · exact exists_1132 hp
  · exact exists_1133 hp
  · exact exists_1134 hp
  · exact exists_1135 hp
  · exact exists_1136 hp
  · exact exists_1137 hp
  · exact exists_1138 hp
  · exact exists_1139 hp
  · exact exists_1140 hp
private theorem exists_block_1141_1150 (p : ℕ) (hlo : 1141 ≤ p) (hhi : p ≤ 1150) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p
  · exact exists_1141 hp
  · exact exists_1142 hp
  · exact exists_1143 hp
  · exact exists_1144 hp
  · exact exists_1145 hp
  · exact exists_1146 hp
  · exact exists_1147 hp
  · exact exists_1148 hp
  · exact exists_1149 hp
  · exact exists_1150 hp

private theorem exists_of_range (p : ℕ) (hn : 1000 < p) (hN : p ≤ 1150) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  rcases Nat.lt_or_ge p 1021 with h1021 | h1021
  · exact exists_block_1001_1020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) hp
  rcases Nat.lt_or_ge p 1041 with h1041 | h1041
  · exact exists_block_1021_1040 p h1021 (Nat.lt_succ_iff.mp h1041) hp
  rcases Nat.lt_or_ge p 1061 with h1061 | h1061
  · exact exists_block_1041_1060 p h1041 (Nat.lt_succ_iff.mp h1061) hp
  rcases Nat.lt_or_ge p 1081 with h1081 | h1081
  · exact exists_block_1061_1080 p h1061 (Nat.lt_succ_iff.mp h1081) hp
  rcases Nat.lt_or_ge p 1101 with h1101 | h1101
  · exact exists_block_1081_1100 p h1081 (Nat.lt_succ_iff.mp h1101) hp
  rcases Nat.lt_or_ge p 1121 with h1121 | h1121
  · exact exists_block_1101_1120 p h1101 (Nat.lt_succ_iff.mp h1121) hp
  rcases Nat.lt_or_ge p 1141 with h1141 | h1141
  · exact exists_block_1121_1140 p h1121 (Nat.lt_succ_iff.mp h1141) hp
  exact exists_block_1141_1150 p h1141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → p ≤ 1150 → p.Prime → ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1

def H2 : Prop :=
  ∀ p : ℕ, 1150 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a304822_R1_H2_R1.H1 := by
  intro h1 h2 p hp hl
  rcases Nat.lt_or_ge 1150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a304822_R1_H2_R1_H1_R1
