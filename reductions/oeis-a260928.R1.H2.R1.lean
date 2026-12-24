import OMAReductions.R_oeis_a260928_R1
import Mathlib

/-
  Explicit witnesses for primes p with 1001 ≤ p ≤ 1600 of H2 of oeis-a260928.R1.
  The leftover is the same statement for primes p > 1600.
-/

namespace OMA.R_oeis_a260928_R1_H2_R1

private theorem exists_1001 (hp : Nat.Prime 1001) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1001 ∧ x * (s ^ 2 - x) % 1001 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1002 ∧ x * (s ^ 2 - x) % 1002 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1003 ∧ x * (s ^ 2 - x) % 1003 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1004 ∧ x * (s ^ 2 - x) % 1004 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1005 ∧ x * (s ^ 2 - x) % 1005 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1006 ∧ x * (s ^ 2 - x) % 1006 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1007 ∧ x * (s ^ 2 - x) % 1007 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1008 ∧ x * (s ^ 2 - x) % 1008 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1009 ∧ x * (s ^ 2 - x) % 1009 = 1 :=
  ⟨18, 159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hp : Nat.Prime 1010) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1010 ∧ x * (s ^ 2 - x) % 1010 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1011 ∧ x * (s ^ 2 - x) % 1011 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1012 ∧ x * (s ^ 2 - x) % 1012 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1013 ∧ x * (s ^ 2 - x) % 1013 = 1 :=
  ⟨24, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : Nat.Prime 1014) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1014 ∧ x * (s ^ 2 - x) % 1014 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1015 ∧ x * (s ^ 2 - x) % 1015 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1016 ∧ x * (s ^ 2 - x) % 1016 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1017 ∧ x * (s ^ 2 - x) % 1017 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1018 ∧ x * (s ^ 2 - x) % 1018 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1019 ∧ x * (s ^ 2 - x) % 1019 = 1 :=
  ⟨8, 30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hp : Nat.Prime 1020) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1020 ∧ x * (s ^ 2 - x) % 1020 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1021 ∧ x * (s ^ 2 - x) % 1021 = 1 :=
  ⟨19, 126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hp : Nat.Prime 1022) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1022 ∧ x * (s ^ 2 - x) % 1022 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1023 ∧ x * (s ^ 2 - x) % 1023 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1024 ∧ x * (s ^ 2 - x) % 1024 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1025 ∧ x * (s ^ 2 - x) % 1025 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1026 ∧ x * (s ^ 2 - x) % 1026 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1027 ∧ x * (s ^ 2 - x) % 1027 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1028 ∧ x * (s ^ 2 - x) % 1028 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1029 ∧ x * (s ^ 2 - x) % 1029 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1030 ∧ x * (s ^ 2 - x) % 1030 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1031 ∧ x * (s ^ 2 - x) % 1031 = 1 :=
  ⟨14, 80, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : Nat.Prime 1032) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1032 ∧ x * (s ^ 2 - x) % 1032 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1033 ∧ x * (s ^ 2 - x) % 1033 = 1 :=
  ⟨20, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hp : Nat.Prime 1034) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1034 ∧ x * (s ^ 2 - x) % 1034 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1035 ∧ x * (s ^ 2 - x) % 1035 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1036 ∧ x * (s ^ 2 - x) % 1036 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1037 ∧ x * (s ^ 2 - x) % 1037 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1038 ∧ x * (s ^ 2 - x) % 1038 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1039 ∧ x * (s ^ 2 - x) % 1039 = 1 :=
  ⟨9, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hp : Nat.Prime 1040) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1040 ∧ x * (s ^ 2 - x) % 1040 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1041 ∧ x * (s ^ 2 - x) % 1041 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1042 ∧ x * (s ^ 2 - x) % 1042 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1043 ∧ x * (s ^ 2 - x) % 1043 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1044 ∧ x * (s ^ 2 - x) % 1044 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1045 ∧ x * (s ^ 2 - x) % 1045 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1046 ∧ x * (s ^ 2 - x) % 1046 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1047 ∧ x * (s ^ 2 - x) % 1047 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1048 ∧ x * (s ^ 2 - x) % 1048 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1049 ∧ x * (s ^ 2 - x) % 1049 = 1 :=
  ⟨18, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : Nat.Prime 1050) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1050 ∧ x * (s ^ 2 - x) % 1050 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1051 ∧ x * (s ^ 2 - x) % 1051 = 1 :=
  ⟨11, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hp : Nat.Prime 1052) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1052 ∧ x * (s ^ 2 - x) % 1052 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1053 ∧ x * (s ^ 2 - x) % 1053 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1054 ∧ x * (s ^ 2 - x) % 1054 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1055 ∧ x * (s ^ 2 - x) % 1055 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1056 ∧ x * (s ^ 2 - x) % 1056 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1057 ∧ x * (s ^ 2 - x) % 1057 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1058 ∧ x * (s ^ 2 - x) % 1058 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1059 ∧ x * (s ^ 2 - x) % 1059 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1060 ∧ x * (s ^ 2 - x) % 1060 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1061 ∧ x * (s ^ 2 - x) % 1061 = 1 :=
  ⟨18, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : Nat.Prime 1062) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1062 ∧ x * (s ^ 2 - x) % 1062 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1063 ∧ x * (s ^ 2 - x) % 1063 = 1 :=
  ⟨14, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hp : Nat.Prime 1064) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1064 ∧ x * (s ^ 2 - x) % 1064 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1065 ∧ x * (s ^ 2 - x) % 1065 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1066 ∧ x * (s ^ 2 - x) % 1066 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1067 ∧ x * (s ^ 2 - x) % 1067 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1068 ∧ x * (s ^ 2 - x) % 1068 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1069 ∧ x * (s ^ 2 - x) % 1069 = 1 :=
  ⟨10, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hp : Nat.Prime 1070) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1070 ∧ x * (s ^ 2 - x) % 1070 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1071 ∧ x * (s ^ 2 - x) % 1071 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1072 ∧ x * (s ^ 2 - x) % 1072 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1073 ∧ x * (s ^ 2 - x) % 1073 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1074 ∧ x * (s ^ 2 - x) % 1074 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1075 ∧ x * (s ^ 2 - x) % 1075 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1076 ∧ x * (s ^ 2 - x) % 1076 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1077 ∧ x * (s ^ 2 - x) % 1077 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1078 ∧ x * (s ^ 2 - x) % 1078 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1079 ∧ x * (s ^ 2 - x) % 1079 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1080 ∧ x * (s ^ 2 - x) % 1080 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1081 ∧ x * (s ^ 2 - x) % 1081 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1082 ∧ x * (s ^ 2 - x) % 1082 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1083 ∧ x * (s ^ 2 - x) % 1083 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1084 ∧ x * (s ^ 2 - x) % 1084 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1085 ∧ x * (s ^ 2 - x) % 1085 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1086 ∧ x * (s ^ 2 - x) % 1086 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1087 ∧ x * (s ^ 2 - x) % 1087 = 1 :=
  ⟨9, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hp : Nat.Prime 1088) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1088 ∧ x * (s ^ 2 - x) % 1088 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1089 ∧ x * (s ^ 2 - x) % 1089 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1090 ∧ x * (s ^ 2 - x) % 1090 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1091 ∧ x * (s ^ 2 - x) % 1091 = 1 :=
  ⟨24, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : Nat.Prime 1092) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1092 ∧ x * (s ^ 2 - x) % 1092 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1093 ∧ x * (s ^ 2 - x) % 1093 = 1 :=
  ⟨11, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hp : Nat.Prime 1094) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1094 ∧ x * (s ^ 2 - x) % 1094 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1095 ∧ x * (s ^ 2 - x) % 1095 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1096 ∧ x * (s ^ 2 - x) % 1096 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1097 ∧ x * (s ^ 2 - x) % 1097 = 1 :=
  ⟨16, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hp : Nat.Prime 1098) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1098 ∧ x * (s ^ 2 - x) % 1098 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1099 ∧ x * (s ^ 2 - x) % 1099 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1100 ∧ x * (s ^ 2 - x) % 1100 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1101 ∧ x * (s ^ 2 - x) % 1101 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1102 ∧ x * (s ^ 2 - x) % 1102 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1103 ∧ x * (s ^ 2 - x) % 1103 = 1 :=
  ⟨15, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : Nat.Prime 1104) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1104 ∧ x * (s ^ 2 - x) % 1104 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1105 ∧ x * (s ^ 2 - x) % 1105 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1106 ∧ x * (s ^ 2 - x) % 1106 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1107 ∧ x * (s ^ 2 - x) % 1107 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1108 ∧ x * (s ^ 2 - x) % 1108 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1109 ∧ x * (s ^ 2 - x) % 1109 = 1 :=
  ⟨11, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hp : Nat.Prime 1110) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1110 ∧ x * (s ^ 2 - x) % 1110 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1111 ∧ x * (s ^ 2 - x) % 1111 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1112 ∧ x * (s ^ 2 - x) % 1112 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1113 ∧ x * (s ^ 2 - x) % 1113 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1114 ∧ x * (s ^ 2 - x) % 1114 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1115 ∧ x * (s ^ 2 - x) % 1115 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1116 ∧ x * (s ^ 2 - x) % 1116 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1117 ∧ x * (s ^ 2 - x) % 1117 = 1 :=
  ⟨16, 64, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hp : Nat.Prime 1118) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1118 ∧ x * (s ^ 2 - x) % 1118 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1119 ∧ x * (s ^ 2 - x) % 1119 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1120 ∧ x * (s ^ 2 - x) % 1120 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1121 ∧ x * (s ^ 2 - x) % 1121 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1122 ∧ x * (s ^ 2 - x) % 1122 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1123 ∧ x * (s ^ 2 - x) % 1123 = 1 :=
  ⟨19, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hp : Nat.Prime 1124) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1124 ∧ x * (s ^ 2 - x) % 1124 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1125 ∧ x * (s ^ 2 - x) % 1125 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1126 ∧ x * (s ^ 2 - x) % 1126 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1127 ∧ x * (s ^ 2 - x) % 1127 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1128 ∧ x * (s ^ 2 - x) % 1128 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1129 ∧ x * (s ^ 2 - x) % 1129 = 1 :=
  ⟨11, 44, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hp : Nat.Prime 1130) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1130 ∧ x * (s ^ 2 - x) % 1130 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1131 ∧ x * (s ^ 2 - x) % 1131 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1132 ∧ x * (s ^ 2 - x) % 1132 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1133 ∧ x * (s ^ 2 - x) % 1133 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1134 ∧ x * (s ^ 2 - x) % 1134 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1135 ∧ x * (s ^ 2 - x) % 1135 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1136 ∧ x * (s ^ 2 - x) % 1136 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1137 ∧ x * (s ^ 2 - x) % 1137 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1138 ∧ x * (s ^ 2 - x) % 1138 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1139 ∧ x * (s ^ 2 - x) % 1139 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1140 ∧ x * (s ^ 2 - x) % 1140 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1141 ∧ x * (s ^ 2 - x) % 1141 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1142 ∧ x * (s ^ 2 - x) % 1142 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1143 ∧ x * (s ^ 2 - x) % 1143 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1144 ∧ x * (s ^ 2 - x) % 1144 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1145 ∧ x * (s ^ 2 - x) % 1145 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1146 ∧ x * (s ^ 2 - x) % 1146 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1147 ∧ x * (s ^ 2 - x) % 1147 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1148 ∧ x * (s ^ 2 - x) % 1148 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1149 ∧ x * (s ^ 2 - x) % 1149 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1150 ∧ x * (s ^ 2 - x) % 1150 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1151 (hp : Nat.Prime 1151) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1151 ∧ x * (s ^ 2 - x) % 1151 = 1 :=
  ⟨27, 266, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1152 ∧ x * (s ^ 2 - x) % 1152 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1153 ∧ x * (s ^ 2 - x) % 1153 = 1 :=
  ⟨25, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hp : Nat.Prime 1154) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1154 ∧ x * (s ^ 2 - x) % 1154 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1155 ∧ x * (s ^ 2 - x) % 1155 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1156 ∧ x * (s ^ 2 - x) % 1156 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1157 ∧ x * (s ^ 2 - x) % 1157 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1158 ∧ x * (s ^ 2 - x) % 1158 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1159 ∧ x * (s ^ 2 - x) % 1159 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1160 ∧ x * (s ^ 2 - x) % 1160 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1161 ∧ x * (s ^ 2 - x) % 1161 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1162 ∧ x * (s ^ 2 - x) % 1162 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1163 ∧ x * (s ^ 2 - x) % 1163 = 1 :=
  ⟨26, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hp : Nat.Prime 1164) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1164 ∧ x * (s ^ 2 - x) % 1164 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1165 ∧ x * (s ^ 2 - x) % 1165 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1166 ∧ x * (s ^ 2 - x) % 1166 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1167 ∧ x * (s ^ 2 - x) % 1167 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1168 ∧ x * (s ^ 2 - x) % 1168 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1169 ∧ x * (s ^ 2 - x) % 1169 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1170 ∧ x * (s ^ 2 - x) % 1170 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1171 ∧ x * (s ^ 2 - x) % 1171 = 1 :=
  ⟨23, 235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hp : Nat.Prime 1172) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1172 ∧ x * (s ^ 2 - x) % 1172 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1173 ∧ x * (s ^ 2 - x) % 1173 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1174 ∧ x * (s ^ 2 - x) % 1174 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1175 ∧ x * (s ^ 2 - x) % 1175 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1176 ∧ x * (s ^ 2 - x) % 1176 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1177 ∧ x * (s ^ 2 - x) % 1177 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1178 ∧ x * (s ^ 2 - x) % 1178 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1179 ∧ x * (s ^ 2 - x) % 1179 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1180 ∧ x * (s ^ 2 - x) % 1180 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1181 ∧ x * (s ^ 2 - x) % 1181 = 1 :=
  ⟨25, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : Nat.Prime 1182) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1182 ∧ x * (s ^ 2 - x) % 1182 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1183 ∧ x * (s ^ 2 - x) % 1183 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1184 ∧ x * (s ^ 2 - x) % 1184 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1185 ∧ x * (s ^ 2 - x) % 1185 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1186 ∧ x * (s ^ 2 - x) % 1186 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1187 ∧ x * (s ^ 2 - x) % 1187 = 1 :=
  ⟨12, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hp : Nat.Prime 1188) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1188 ∧ x * (s ^ 2 - x) % 1188 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1189 ∧ x * (s ^ 2 - x) % 1189 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1190 ∧ x * (s ^ 2 - x) % 1190 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1191 ∧ x * (s ^ 2 - x) % 1191 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1192 ∧ x * (s ^ 2 - x) % 1192 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1193 ∧ x * (s ^ 2 - x) % 1193 = 1 :=
  ⟨27, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hp : Nat.Prime 1194) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1194 ∧ x * (s ^ 2 - x) % 1194 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1195 ∧ x * (s ^ 2 - x) % 1195 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1196 ∧ x * (s ^ 2 - x) % 1196 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1197 ∧ x * (s ^ 2 - x) % 1197 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1198 ∧ x * (s ^ 2 - x) % 1198 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1199 ∧ x * (s ^ 2 - x) % 1199 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1200 ∧ x * (s ^ 2 - x) % 1200 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime 1201) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1201 ∧ x * (s ^ 2 - x) % 1201 = 1 :=
  ⟨11, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hp : Nat.Prime 1202) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1202 ∧ x * (s ^ 2 - x) % 1202 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1203 ∧ x * (s ^ 2 - x) % 1203 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1204 ∧ x * (s ^ 2 - x) % 1204 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1205 ∧ x * (s ^ 2 - x) % 1205 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1206 ∧ x * (s ^ 2 - x) % 1206 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1207 ∧ x * (s ^ 2 - x) % 1207 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1208 ∧ x * (s ^ 2 - x) % 1208 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1209 ∧ x * (s ^ 2 - x) % 1209 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1210 ∧ x * (s ^ 2 - x) % 1210 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1211 ∧ x * (s ^ 2 - x) % 1211 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1212 ∧ x * (s ^ 2 - x) % 1212 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1213 ∧ x * (s ^ 2 - x) % 1213 = 1 :=
  ⟨11, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hp : Nat.Prime 1214) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1214 ∧ x * (s ^ 2 - x) % 1214 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1215 ∧ x * (s ^ 2 - x) % 1215 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1216 ∧ x * (s ^ 2 - x) % 1216 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1217 ∧ x * (s ^ 2 - x) % 1217 = 1 :=
  ⟨20, 85, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : Nat.Prime 1218) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1218 ∧ x * (s ^ 2 - x) % 1218 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1219 ∧ x * (s ^ 2 - x) % 1219 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1220 ∧ x * (s ^ 2 - x) % 1220 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1221 ∧ x * (s ^ 2 - x) % 1221 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1222 ∧ x * (s ^ 2 - x) % 1222 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1223 ∧ x * (s ^ 2 - x) % 1223 = 1 :=
  ⟨16, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hp : Nat.Prime 1224) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1224 ∧ x * (s ^ 2 - x) % 1224 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1225 ∧ x * (s ^ 2 - x) % 1225 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1226 ∧ x * (s ^ 2 - x) % 1226 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1227 ∧ x * (s ^ 2 - x) % 1227 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1228 ∧ x * (s ^ 2 - x) % 1228 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1229 ∧ x * (s ^ 2 - x) % 1229 = 1 :=
  ⟨27, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hp : Nat.Prime 1230) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1230 ∧ x * (s ^ 2 - x) % 1230 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1231 ∧ x * (s ^ 2 - x) % 1231 = 1 :=
  ⟨21, 78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hp : Nat.Prime 1232) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1232 ∧ x * (s ^ 2 - x) % 1232 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1233 ∧ x * (s ^ 2 - x) % 1233 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1234 ∧ x * (s ^ 2 - x) % 1234 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1235 ∧ x * (s ^ 2 - x) % 1235 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1236 ∧ x * (s ^ 2 - x) % 1236 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1237 ∧ x * (s ^ 2 - x) % 1237 = 1 :=
  ⟨10, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hp : Nat.Prime 1238) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1238 ∧ x * (s ^ 2 - x) % 1238 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1239 ∧ x * (s ^ 2 - x) % 1239 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1240 ∧ x * (s ^ 2 - x) % 1240 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1241 ∧ x * (s ^ 2 - x) % 1241 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1242 ∧ x * (s ^ 2 - x) % 1242 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1243 ∧ x * (s ^ 2 - x) % 1243 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1244 ∧ x * (s ^ 2 - x) % 1244 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1245 ∧ x * (s ^ 2 - x) % 1245 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1246 ∧ x * (s ^ 2 - x) % 1246 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1247 ∧ x * (s ^ 2 - x) % 1247 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1248 ∧ x * (s ^ 2 - x) % 1248 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1249 ∧ x * (s ^ 2 - x) % 1249 = 1 :=
  ⟨10, 49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hp : Nat.Prime 1250) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1250 ∧ x * (s ^ 2 - x) % 1250 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1251 (hp : Nat.Prime 1251) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1251 ∧ x * (s ^ 2 - x) % 1251 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime 1252) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1252 ∧ x * (s ^ 2 - x) % 1252 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime 1253) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1253 ∧ x * (s ^ 2 - x) % 1253 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime 1254) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1254 ∧ x * (s ^ 2 - x) % 1254 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime 1255) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1255 ∧ x * (s ^ 2 - x) % 1255 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime 1256) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1256 ∧ x * (s ^ 2 - x) % 1256 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime 1257) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1257 ∧ x * (s ^ 2 - x) % 1257 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime 1258) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1258 ∧ x * (s ^ 2 - x) % 1258 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime 1259) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1259 ∧ x * (s ^ 2 - x) % 1259 = 1 :=
  ⟨9, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hp : Nat.Prime 1260) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1260 ∧ x * (s ^ 2 - x) % 1260 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1261 (hp : Nat.Prime 1261) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1261 ∧ x * (s ^ 2 - x) % 1261 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime 1262) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1262 ∧ x * (s ^ 2 - x) % 1262 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime 1263) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1263 ∧ x * (s ^ 2 - x) % 1263 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime 1264) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1264 ∧ x * (s ^ 2 - x) % 1264 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime 1265) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1265 ∧ x * (s ^ 2 - x) % 1265 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime 1266) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1266 ∧ x * (s ^ 2 - x) % 1266 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime 1267) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1267 ∧ x * (s ^ 2 - x) % 1267 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime 1268) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1268 ∧ x * (s ^ 2 - x) % 1268 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime 1269) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1269 ∧ x * (s ^ 2 - x) % 1269 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime 1270) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1270 ∧ x * (s ^ 2 - x) % 1270 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime 1271) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1271 ∧ x * (s ^ 2 - x) % 1271 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime 1272) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1272 ∧ x * (s ^ 2 - x) % 1272 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime 1273) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1273 ∧ x * (s ^ 2 - x) % 1273 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime 1274) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1274 ∧ x * (s ^ 2 - x) % 1274 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime 1275) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1275 ∧ x * (s ^ 2 - x) % 1275 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime 1276) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1276 ∧ x * (s ^ 2 - x) % 1276 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime 1277) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1277 ∧ x * (s ^ 2 - x) % 1277 = 1 :=
  ⟨28, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hp : Nat.Prime 1278) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1278 ∧ x * (s ^ 2 - x) % 1278 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1279 (hp : Nat.Prime 1279) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1279 ∧ x * (s ^ 2 - x) % 1279 = 1 :=
  ⟨18, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (hp : Nat.Prime 1280) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1280 ∧ x * (s ^ 2 - x) % 1280 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1281 (hp : Nat.Prime 1281) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1281 ∧ x * (s ^ 2 - x) % 1281 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime 1282) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1282 ∧ x * (s ^ 2 - x) % 1282 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime 1283) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1283 ∧ x * (s ^ 2 - x) % 1283 = 1 :=
  ⟨17, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hp : Nat.Prime 1284) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1284 ∧ x * (s ^ 2 - x) % 1284 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1285 (hp : Nat.Prime 1285) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1285 ∧ x * (s ^ 2 - x) % 1285 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime 1286) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1286 ∧ x * (s ^ 2 - x) % 1286 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime 1287) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1287 ∧ x * (s ^ 2 - x) % 1287 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime 1288) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1288 ∧ x * (s ^ 2 - x) % 1288 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime 1289) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1289 ∧ x * (s ^ 2 - x) % 1289 = 1 :=
  ⟨16, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hp : Nat.Prime 1290) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1290 ∧ x * (s ^ 2 - x) % 1290 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1291 (hp : Nat.Prime 1291) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1291 ∧ x * (s ^ 2 - x) % 1291 = 1 :=
  ⟨12, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hp : Nat.Prime 1292) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1292 ∧ x * (s ^ 2 - x) % 1292 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1293 (hp : Nat.Prime 1293) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1293 ∧ x * (s ^ 2 - x) % 1293 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime 1294) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1294 ∧ x * (s ^ 2 - x) % 1294 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime 1295) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1295 ∧ x * (s ^ 2 - x) % 1295 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime 1296) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1296 ∧ x * (s ^ 2 - x) % 1296 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime 1297) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1297 ∧ x * (s ^ 2 - x) % 1297 = 1 :=
  ⟨9, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (hp : Nat.Prime 1298) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1298 ∧ x * (s ^ 2 - x) % 1298 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1299 (hp : Nat.Prime 1299) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1299 ∧ x * (s ^ 2 - x) % 1299 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime 1300) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1300 ∧ x * (s ^ 2 - x) % 1300 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1301 (hp : Nat.Prime 1301) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1301 ∧ x * (s ^ 2 - x) % 1301 = 1 :=
  ⟨17, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hp : Nat.Prime 1302) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1302 ∧ x * (s ^ 2 - x) % 1302 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1303 (hp : Nat.Prime 1303) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1303 ∧ x * (s ^ 2 - x) % 1303 = 1 :=
  ⟨26, 182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (hp : Nat.Prime 1304) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1304 ∧ x * (s ^ 2 - x) % 1304 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1305 (hp : Nat.Prime 1305) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1305 ∧ x * (s ^ 2 - x) % 1305 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1306 (hp : Nat.Prime 1306) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1306 ∧ x * (s ^ 2 - x) % 1306 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1307 (hp : Nat.Prime 1307) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1307 ∧ x * (s ^ 2 - x) % 1307 = 1 :=
  ⟨11, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (hp : Nat.Prime 1308) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1308 ∧ x * (s ^ 2 - x) % 1308 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1309 (hp : Nat.Prime 1309) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1309 ∧ x * (s ^ 2 - x) % 1309 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1310 (hp : Nat.Prime 1310) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1310 ∧ x * (s ^ 2 - x) % 1310 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1311 (hp : Nat.Prime 1311) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1311 ∧ x * (s ^ 2 - x) % 1311 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1312 (hp : Nat.Prime 1312) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1312 ∧ x * (s ^ 2 - x) % 1312 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1313 (hp : Nat.Prime 1313) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1313 ∧ x * (s ^ 2 - x) % 1313 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1314 (hp : Nat.Prime 1314) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1314 ∧ x * (s ^ 2 - x) % 1314 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1315 (hp : Nat.Prime 1315) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1315 ∧ x * (s ^ 2 - x) % 1315 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1316 (hp : Nat.Prime 1316) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1316 ∧ x * (s ^ 2 - x) % 1316 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1317 (hp : Nat.Prime 1317) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1317 ∧ x * (s ^ 2 - x) % 1317 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1318 (hp : Nat.Prime 1318) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1318 ∧ x * (s ^ 2 - x) % 1318 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1319 (hp : Nat.Prime 1319) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1319 ∧ x * (s ^ 2 - x) % 1319 = 1 :=
  ⟨15, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hp : Nat.Prime 1320) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1320 ∧ x * (s ^ 2 - x) % 1320 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1321 (hp : Nat.Prime 1321) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1321 ∧ x * (s ^ 2 - x) % 1321 = 1 :=
  ⟨28, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (hp : Nat.Prime 1322) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1322 ∧ x * (s ^ 2 - x) % 1322 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1323 (hp : Nat.Prime 1323) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1323 ∧ x * (s ^ 2 - x) % 1323 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1324 (hp : Nat.Prime 1324) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1324 ∧ x * (s ^ 2 - x) % 1324 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1325 (hp : Nat.Prime 1325) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1325 ∧ x * (s ^ 2 - x) % 1325 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1326 (hp : Nat.Prime 1326) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1326 ∧ x * (s ^ 2 - x) % 1326 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1327 (hp : Nat.Prime 1327) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1327 ∧ x * (s ^ 2 - x) % 1327 = 1 :=
  ⟨21, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hp : Nat.Prime 1328) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1328 ∧ x * (s ^ 2 - x) % 1328 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1329 (hp : Nat.Prime 1329) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1329 ∧ x * (s ^ 2 - x) % 1329 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1330 (hp : Nat.Prime 1330) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1330 ∧ x * (s ^ 2 - x) % 1330 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1331 (hp : Nat.Prime 1331) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1331 ∧ x * (s ^ 2 - x) % 1331 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1332 (hp : Nat.Prime 1332) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1332 ∧ x * (s ^ 2 - x) % 1332 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1333 (hp : Nat.Prime 1333) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1333 ∧ x * (s ^ 2 - x) % 1333 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1334 (hp : Nat.Prime 1334) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1334 ∧ x * (s ^ 2 - x) % 1334 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1335 (hp : Nat.Prime 1335) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1335 ∧ x * (s ^ 2 - x) % 1335 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1336 (hp : Nat.Prime 1336) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1336 ∧ x * (s ^ 2 - x) % 1336 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1337 (hp : Nat.Prime 1337) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1337 ∧ x * (s ^ 2 - x) % 1337 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1338 (hp : Nat.Prime 1338) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1338 ∧ x * (s ^ 2 - x) % 1338 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1339 (hp : Nat.Prime 1339) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1339 ∧ x * (s ^ 2 - x) % 1339 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1340 (hp : Nat.Prime 1340) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1340 ∧ x * (s ^ 2 - x) % 1340 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1341 (hp : Nat.Prime 1341) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1341 ∧ x * (s ^ 2 - x) % 1341 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1342 (hp : Nat.Prime 1342) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1342 ∧ x * (s ^ 2 - x) % 1342 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1343 (hp : Nat.Prime 1343) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1343 ∧ x * (s ^ 2 - x) % 1343 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1344 (hp : Nat.Prime 1344) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1344 ∧ x * (s ^ 2 - x) % 1344 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1345 (hp : Nat.Prime 1345) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1345 ∧ x * (s ^ 2 - x) % 1345 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1346 (hp : Nat.Prime 1346) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1346 ∧ x * (s ^ 2 - x) % 1346 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1347 (hp : Nat.Prime 1347) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1347 ∧ x * (s ^ 2 - x) % 1347 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1348 (hp : Nat.Prime 1348) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1348 ∧ x * (s ^ 2 - x) % 1348 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1349 (hp : Nat.Prime 1349) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1349 ∧ x * (s ^ 2 - x) % 1349 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1350 (hp : Nat.Prime 1350) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1350 ∧ x * (s ^ 2 - x) % 1350 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1351 (hp : Nat.Prime 1351) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1351 ∧ x * (s ^ 2 - x) % 1351 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1352 (hp : Nat.Prime 1352) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1352 ∧ x * (s ^ 2 - x) % 1352 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1353 (hp : Nat.Prime 1353) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1353 ∧ x * (s ^ 2 - x) % 1353 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1354 (hp : Nat.Prime 1354) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1354 ∧ x * (s ^ 2 - x) % 1354 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1355 (hp : Nat.Prime 1355) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1355 ∧ x * (s ^ 2 - x) % 1355 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1356 (hp : Nat.Prime 1356) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1356 ∧ x * (s ^ 2 - x) % 1356 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1357 (hp : Nat.Prime 1357) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1357 ∧ x * (s ^ 2 - x) % 1357 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1358 (hp : Nat.Prime 1358) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1358 ∧ x * (s ^ 2 - x) % 1358 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1359 (hp : Nat.Prime 1359) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1359 ∧ x * (s ^ 2 - x) % 1359 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1360 (hp : Nat.Prime 1360) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1360 ∧ x * (s ^ 2 - x) % 1360 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1361 (hp : Nat.Prime 1361) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1361 ∧ x * (s ^ 2 - x) % 1361 = 1 :=
  ⟨26, 256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hp : Nat.Prime 1362) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1362 ∧ x * (s ^ 2 - x) % 1362 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1363 (hp : Nat.Prime 1363) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1363 ∧ x * (s ^ 2 - x) % 1363 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1364 (hp : Nat.Prime 1364) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1364 ∧ x * (s ^ 2 - x) % 1364 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1365 (hp : Nat.Prime 1365) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1365 ∧ x * (s ^ 2 - x) % 1365 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1366 (hp : Nat.Prime 1366) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1366 ∧ x * (s ^ 2 - x) % 1366 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1367 (hp : Nat.Prime 1367) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1367 ∧ x * (s ^ 2 - x) % 1367 = 1 :=
  ⟨9, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (hp : Nat.Prime 1368) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1368 ∧ x * (s ^ 2 - x) % 1368 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1369 (hp : Nat.Prime 1369) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1369 ∧ x * (s ^ 2 - x) % 1369 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1370 (hp : Nat.Prime 1370) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1370 ∧ x * (s ^ 2 - x) % 1370 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1371 (hp : Nat.Prime 1371) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1371 ∧ x * (s ^ 2 - x) % 1371 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1372 (hp : Nat.Prime 1372) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1372 ∧ x * (s ^ 2 - x) % 1372 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1373 (hp : Nat.Prime 1373) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1373 ∧ x * (s ^ 2 - x) % 1373 = 1 :=
  ⟨22, 133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (hp : Nat.Prime 1374) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1374 ∧ x * (s ^ 2 - x) % 1374 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1375 (hp : Nat.Prime 1375) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1375 ∧ x * (s ^ 2 - x) % 1375 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1376 (hp : Nat.Prime 1376) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1376 ∧ x * (s ^ 2 - x) % 1376 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1377 (hp : Nat.Prime 1377) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1377 ∧ x * (s ^ 2 - x) % 1377 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1378 (hp : Nat.Prime 1378) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1378 ∧ x * (s ^ 2 - x) % 1378 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1379 (hp : Nat.Prime 1379) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1379 ∧ x * (s ^ 2 - x) % 1379 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1380 (hp : Nat.Prime 1380) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1380 ∧ x * (s ^ 2 - x) % 1380 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1381 (hp : Nat.Prime 1381) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1381 ∧ x * (s ^ 2 - x) % 1381 = 1 :=
  ⟨18, 160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (hp : Nat.Prime 1382) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1382 ∧ x * (s ^ 2 - x) % 1382 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1383 (hp : Nat.Prime 1383) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1383 ∧ x * (s ^ 2 - x) % 1383 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1384 (hp : Nat.Prime 1384) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1384 ∧ x * (s ^ 2 - x) % 1384 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1385 (hp : Nat.Prime 1385) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1385 ∧ x * (s ^ 2 - x) % 1385 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1386 (hp : Nat.Prime 1386) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1386 ∧ x * (s ^ 2 - x) % 1386 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1387 (hp : Nat.Prime 1387) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1387 ∧ x * (s ^ 2 - x) % 1387 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1388 (hp : Nat.Prime 1388) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1388 ∧ x * (s ^ 2 - x) % 1388 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1389 (hp : Nat.Prime 1389) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1389 ∧ x * (s ^ 2 - x) % 1389 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1390 (hp : Nat.Prime 1390) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1390 ∧ x * (s ^ 2 - x) % 1390 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1391 (hp : Nat.Prime 1391) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1391 ∧ x * (s ^ 2 - x) % 1391 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1392 (hp : Nat.Prime 1392) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1392 ∧ x * (s ^ 2 - x) % 1392 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1393 (hp : Nat.Prime 1393) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1393 ∧ x * (s ^ 2 - x) % 1393 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1394 (hp : Nat.Prime 1394) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1394 ∧ x * (s ^ 2 - x) % 1394 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1395 (hp : Nat.Prime 1395) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1395 ∧ x * (s ^ 2 - x) % 1395 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1396 (hp : Nat.Prime 1396) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1396 ∧ x * (s ^ 2 - x) % 1396 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1397 (hp : Nat.Prime 1397) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1397 ∧ x * (s ^ 2 - x) % 1397 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1398 (hp : Nat.Prime 1398) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1398 ∧ x * (s ^ 2 - x) % 1398 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1399 (hp : Nat.Prime 1399) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1399 ∧ x * (s ^ 2 - x) % 1399 = 1 :=
  ⟨9, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hp : Nat.Prime 1400) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1400 ∧ x * (s ^ 2 - x) % 1400 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1401 (hp : Nat.Prime 1401) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1401 ∧ x * (s ^ 2 - x) % 1401 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1402 (hp : Nat.Prime 1402) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1402 ∧ x * (s ^ 2 - x) % 1402 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1403 (hp : Nat.Prime 1403) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1403 ∧ x * (s ^ 2 - x) % 1403 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1404 (hp : Nat.Prime 1404) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1404 ∧ x * (s ^ 2 - x) % 1404 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1405 (hp : Nat.Prime 1405) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1405 ∧ x * (s ^ 2 - x) % 1405 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1406 (hp : Nat.Prime 1406) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1406 ∧ x * (s ^ 2 - x) % 1406 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1407 (hp : Nat.Prime 1407) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1407 ∧ x * (s ^ 2 - x) % 1407 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1408 (hp : Nat.Prime 1408) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1408 ∧ x * (s ^ 2 - x) % 1408 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1409 (hp : Nat.Prime 1409) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1409 ∧ x * (s ^ 2 - x) % 1409 = 1 :=
  ⟨22, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (hp : Nat.Prime 1410) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1410 ∧ x * (s ^ 2 - x) % 1410 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1411 (hp : Nat.Prime 1411) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1411 ∧ x * (s ^ 2 - x) % 1411 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1412 (hp : Nat.Prime 1412) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1412 ∧ x * (s ^ 2 - x) % 1412 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1413 (hp : Nat.Prime 1413) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1413 ∧ x * (s ^ 2 - x) % 1413 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1414 (hp : Nat.Prime 1414) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1414 ∧ x * (s ^ 2 - x) % 1414 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1415 (hp : Nat.Prime 1415) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1415 ∧ x * (s ^ 2 - x) % 1415 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1416 (hp : Nat.Prime 1416) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1416 ∧ x * (s ^ 2 - x) % 1416 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1417 (hp : Nat.Prime 1417) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1417 ∧ x * (s ^ 2 - x) % 1417 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1418 (hp : Nat.Prime 1418) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1418 ∧ x * (s ^ 2 - x) % 1418 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1419 (hp : Nat.Prime 1419) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1419 ∧ x * (s ^ 2 - x) % 1419 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1420 (hp : Nat.Prime 1420) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1420 ∧ x * (s ^ 2 - x) % 1420 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1421 (hp : Nat.Prime 1421) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1421 ∧ x * (s ^ 2 - x) % 1421 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1422 (hp : Nat.Prime 1422) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1422 ∧ x * (s ^ 2 - x) % 1422 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1423 (hp : Nat.Prime 1423) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1423 ∧ x * (s ^ 2 - x) % 1423 = 1 :=
  ⟨18, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (hp : Nat.Prime 1424) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1424 ∧ x * (s ^ 2 - x) % 1424 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1425 (hp : Nat.Prime 1425) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1425 ∧ x * (s ^ 2 - x) % 1425 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1426 (hp : Nat.Prime 1426) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1426 ∧ x * (s ^ 2 - x) % 1426 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1427 (hp : Nat.Prime 1427) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1427 ∧ x * (s ^ 2 - x) % 1427 = 1 :=
  ⟨19, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (hp : Nat.Prime 1428) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1428 ∧ x * (s ^ 2 - x) % 1428 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1429 (hp : Nat.Prime 1429) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1429 ∧ x * (s ^ 2 - x) % 1429 = 1 :=
  ⟨9, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (hp : Nat.Prime 1430) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1430 ∧ x * (s ^ 2 - x) % 1430 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1431 (hp : Nat.Prime 1431) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1431 ∧ x * (s ^ 2 - x) % 1431 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1432 (hp : Nat.Prime 1432) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1432 ∧ x * (s ^ 2 - x) % 1432 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1433 (hp : Nat.Prime 1433) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1433 ∧ x * (s ^ 2 - x) % 1433 = 1 :=
  ⟨29, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (hp : Nat.Prime 1434) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1434 ∧ x * (s ^ 2 - x) % 1434 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1435 (hp : Nat.Prime 1435) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1435 ∧ x * (s ^ 2 - x) % 1435 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1436 (hp : Nat.Prime 1436) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1436 ∧ x * (s ^ 2 - x) % 1436 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1437 (hp : Nat.Prime 1437) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1437 ∧ x * (s ^ 2 - x) % 1437 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1438 (hp : Nat.Prime 1438) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1438 ∧ x * (s ^ 2 - x) % 1438 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1439 (hp : Nat.Prime 1439) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1439 ∧ x * (s ^ 2 - x) % 1439 = 1 :=
  ⟨13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (hp : Nat.Prime 1440) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1440 ∧ x * (s ^ 2 - x) % 1440 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1441 (hp : Nat.Prime 1441) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1441 ∧ x * (s ^ 2 - x) % 1441 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1442 (hp : Nat.Prime 1442) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1442 ∧ x * (s ^ 2 - x) % 1442 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1443 (hp : Nat.Prime 1443) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1443 ∧ x * (s ^ 2 - x) % 1443 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1444 (hp : Nat.Prime 1444) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1444 ∧ x * (s ^ 2 - x) % 1444 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1445 (hp : Nat.Prime 1445) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1445 ∧ x * (s ^ 2 - x) % 1445 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1446 (hp : Nat.Prime 1446) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1446 ∧ x * (s ^ 2 - x) % 1446 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1447 (hp : Nat.Prime 1447) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1447 ∧ x * (s ^ 2 - x) % 1447 = 1 :=
  ⟨26, 218, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (hp : Nat.Prime 1448) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1448 ∧ x * (s ^ 2 - x) % 1448 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1449 (hp : Nat.Prime 1449) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1449 ∧ x * (s ^ 2 - x) % 1449 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1450 (hp : Nat.Prime 1450) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1450 ∧ x * (s ^ 2 - x) % 1450 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1451 (hp : Nat.Prime 1451) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1451 ∧ x * (s ^ 2 - x) % 1451 = 1 :=
  ⟨18, 85, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (hp : Nat.Prime 1452) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1452 ∧ x * (s ^ 2 - x) % 1452 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1453 (hp : Nat.Prime 1453) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1453 ∧ x * (s ^ 2 - x) % 1453 = 1 :=
  ⟨16, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (hp : Nat.Prime 1454) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1454 ∧ x * (s ^ 2 - x) % 1454 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1455 (hp : Nat.Prime 1455) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1455 ∧ x * (s ^ 2 - x) % 1455 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1456 (hp : Nat.Prime 1456) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1456 ∧ x * (s ^ 2 - x) % 1456 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1457 (hp : Nat.Prime 1457) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1457 ∧ x * (s ^ 2 - x) % 1457 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1458 (hp : Nat.Prime 1458) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1458 ∧ x * (s ^ 2 - x) % 1458 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1459 (hp : Nat.Prime 1459) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1459 ∧ x * (s ^ 2 - x) % 1459 = 1 :=
  ⟨17, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (hp : Nat.Prime 1460) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1460 ∧ x * (s ^ 2 - x) % 1460 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1461 (hp : Nat.Prime 1461) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1461 ∧ x * (s ^ 2 - x) % 1461 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1462 (hp : Nat.Prime 1462) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1462 ∧ x * (s ^ 2 - x) % 1462 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1463 (hp : Nat.Prime 1463) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1463 ∧ x * (s ^ 2 - x) % 1463 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1464 (hp : Nat.Prime 1464) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1464 ∧ x * (s ^ 2 - x) % 1464 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1465 (hp : Nat.Prime 1465) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1465 ∧ x * (s ^ 2 - x) % 1465 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1466 (hp : Nat.Prime 1466) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1466 ∧ x * (s ^ 2 - x) % 1466 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1467 (hp : Nat.Prime 1467) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1467 ∧ x * (s ^ 2 - x) % 1467 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1468 (hp : Nat.Prime 1468) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1468 ∧ x * (s ^ 2 - x) % 1468 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1469 (hp : Nat.Prime 1469) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1469 ∧ x * (s ^ 2 - x) % 1469 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1470 (hp : Nat.Prime 1470) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1470 ∧ x * (s ^ 2 - x) % 1470 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1471 (hp : Nat.Prime 1471) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1471 ∧ x * (s ^ 2 - x) % 1471 = 1 :=
  ⟨25, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (hp : Nat.Prime 1472) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1472 ∧ x * (s ^ 2 - x) % 1472 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1473 (hp : Nat.Prime 1473) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1473 ∧ x * (s ^ 2 - x) % 1473 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1474 (hp : Nat.Prime 1474) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1474 ∧ x * (s ^ 2 - x) % 1474 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1475 (hp : Nat.Prime 1475) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1475 ∧ x * (s ^ 2 - x) % 1475 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1476 (hp : Nat.Prime 1476) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1476 ∧ x * (s ^ 2 - x) % 1476 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1477 (hp : Nat.Prime 1477) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1477 ∧ x * (s ^ 2 - x) % 1477 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1478 (hp : Nat.Prime 1478) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1478 ∧ x * (s ^ 2 - x) % 1478 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1479 (hp : Nat.Prime 1479) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1479 ∧ x * (s ^ 2 - x) % 1479 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1480 (hp : Nat.Prime 1480) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1480 ∧ x * (s ^ 2 - x) % 1480 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1481 (hp : Nat.Prime 1481) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1481 ∧ x * (s ^ 2 - x) % 1481 = 1 :=
  ⟨18, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (hp : Nat.Prime 1482) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1482 ∧ x * (s ^ 2 - x) % 1482 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1483 (hp : Nat.Prime 1483) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1483 ∧ x * (s ^ 2 - x) % 1483 = 1 :=
  ⟨9, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (hp : Nat.Prime 1484) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1484 ∧ x * (s ^ 2 - x) % 1484 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1485 (hp : Nat.Prime 1485) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1485 ∧ x * (s ^ 2 - x) % 1485 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1486 (hp : Nat.Prime 1486) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1486 ∧ x * (s ^ 2 - x) % 1486 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1487 (hp : Nat.Prime 1487) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1487 ∧ x * (s ^ 2 - x) % 1487 = 1 :=
  ⟨12, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (hp : Nat.Prime 1488) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1488 ∧ x * (s ^ 2 - x) % 1488 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1489 (hp : Nat.Prime 1489) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1489 ∧ x * (s ^ 2 - x) % 1489 = 1 :=
  ⟨16, 126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (hp : Nat.Prime 1490) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1490 ∧ x * (s ^ 2 - x) % 1490 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1491 (hp : Nat.Prime 1491) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1491 ∧ x * (s ^ 2 - x) % 1491 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1492 (hp : Nat.Prime 1492) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1492 ∧ x * (s ^ 2 - x) % 1492 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1493 (hp : Nat.Prime 1493) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1493 ∧ x * (s ^ 2 - x) % 1493 = 1 :=
  ⟨21, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (hp : Nat.Prime 1494) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1494 ∧ x * (s ^ 2 - x) % 1494 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1495 (hp : Nat.Prime 1495) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1495 ∧ x * (s ^ 2 - x) % 1495 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1496 (hp : Nat.Prime 1496) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1496 ∧ x * (s ^ 2 - x) % 1496 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1497 (hp : Nat.Prime 1497) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1497 ∧ x * (s ^ 2 - x) % 1497 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1498 (hp : Nat.Prime 1498) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1498 ∧ x * (s ^ 2 - x) % 1498 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1499 (hp : Nat.Prime 1499) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1499 ∧ x * (s ^ 2 - x) % 1499 = 1 :=
  ⟨15, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (hp : Nat.Prime 1500) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1500 ∧ x * (s ^ 2 - x) % 1500 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1501 (hp : Nat.Prime 1501) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1501 ∧ x * (s ^ 2 - x) % 1501 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1502 (hp : Nat.Prime 1502) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1502 ∧ x * (s ^ 2 - x) % 1502 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1503 (hp : Nat.Prime 1503) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1503 ∧ x * (s ^ 2 - x) % 1503 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1504 (hp : Nat.Prime 1504) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1504 ∧ x * (s ^ 2 - x) % 1504 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1505 (hp : Nat.Prime 1505) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1505 ∧ x * (s ^ 2 - x) % 1505 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1506 (hp : Nat.Prime 1506) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1506 ∧ x * (s ^ 2 - x) % 1506 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1507 (hp : Nat.Prime 1507) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1507 ∧ x * (s ^ 2 - x) % 1507 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1508 (hp : Nat.Prime 1508) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1508 ∧ x * (s ^ 2 - x) % 1508 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1509 (hp : Nat.Prime 1509) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1509 ∧ x * (s ^ 2 - x) % 1509 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1510 (hp : Nat.Prime 1510) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1510 ∧ x * (s ^ 2 - x) % 1510 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1511 (hp : Nat.Prime 1511) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1511 ∧ x * (s ^ 2 - x) % 1511 = 1 :=
  ⟨17, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hp : Nat.Prime 1512) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1512 ∧ x * (s ^ 2 - x) % 1512 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1513 (hp : Nat.Prime 1513) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1513 ∧ x * (s ^ 2 - x) % 1513 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1514 (hp : Nat.Prime 1514) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1514 ∧ x * (s ^ 2 - x) % 1514 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1515 (hp : Nat.Prime 1515) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1515 ∧ x * (s ^ 2 - x) % 1515 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1516 (hp : Nat.Prime 1516) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1516 ∧ x * (s ^ 2 - x) % 1516 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1517 (hp : Nat.Prime 1517) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1517 ∧ x * (s ^ 2 - x) % 1517 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1518 (hp : Nat.Prime 1518) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1518 ∧ x * (s ^ 2 - x) % 1518 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1519 (hp : Nat.Prime 1519) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1519 ∧ x * (s ^ 2 - x) % 1519 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1520 (hp : Nat.Prime 1520) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1520 ∧ x * (s ^ 2 - x) % 1520 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1521 (hp : Nat.Prime 1521) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1521 ∧ x * (s ^ 2 - x) % 1521 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1522 (hp : Nat.Prime 1522) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1522 ∧ x * (s ^ 2 - x) % 1522 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1523 (hp : Nat.Prime 1523) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1523 ∧ x * (s ^ 2 - x) % 1523 = 1 :=
  ⟨21, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (hp : Nat.Prime 1524) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1524 ∧ x * (s ^ 2 - x) % 1524 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1525 (hp : Nat.Prime 1525) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1525 ∧ x * (s ^ 2 - x) % 1525 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1526 (hp : Nat.Prime 1526) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1526 ∧ x * (s ^ 2 - x) % 1526 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1527 (hp : Nat.Prime 1527) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1527 ∧ x * (s ^ 2 - x) % 1527 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1528 (hp : Nat.Prime 1528) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1528 ∧ x * (s ^ 2 - x) % 1528 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1529 (hp : Nat.Prime 1529) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1529 ∧ x * (s ^ 2 - x) % 1529 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1530 (hp : Nat.Prime 1530) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1530 ∧ x * (s ^ 2 - x) % 1530 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1531 (hp : Nat.Prime 1531) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1531 ∧ x * (s ^ 2 - x) % 1531 = 1 :=
  ⟨25, 184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (hp : Nat.Prime 1532) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1532 ∧ x * (s ^ 2 - x) % 1532 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1533 (hp : Nat.Prime 1533) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1533 ∧ x * (s ^ 2 - x) % 1533 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1534 (hp : Nat.Prime 1534) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1534 ∧ x * (s ^ 2 - x) % 1534 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1535 (hp : Nat.Prime 1535) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1535 ∧ x * (s ^ 2 - x) % 1535 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1536 (hp : Nat.Prime 1536) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1536 ∧ x * (s ^ 2 - x) % 1536 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1537 (hp : Nat.Prime 1537) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1537 ∧ x * (s ^ 2 - x) % 1537 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1538 (hp : Nat.Prime 1538) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1538 ∧ x * (s ^ 2 - x) % 1538 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1539 (hp : Nat.Prime 1539) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1539 ∧ x * (s ^ 2 - x) % 1539 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1540 (hp : Nat.Prime 1540) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1540 ∧ x * (s ^ 2 - x) % 1540 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1541 (hp : Nat.Prime 1541) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1541 ∧ x * (s ^ 2 - x) % 1541 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1542 (hp : Nat.Prime 1542) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1542 ∧ x * (s ^ 2 - x) % 1542 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1543 (hp : Nat.Prime 1543) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1543 ∧ x * (s ^ 2 - x) % 1543 = 1 :=
  ⟨17, 82, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (hp : Nat.Prime 1544) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1544 ∧ x * (s ^ 2 - x) % 1544 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1545 (hp : Nat.Prime 1545) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1545 ∧ x * (s ^ 2 - x) % 1545 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1546 (hp : Nat.Prime 1546) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1546 ∧ x * (s ^ 2 - x) % 1546 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1547 (hp : Nat.Prime 1547) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1547 ∧ x * (s ^ 2 - x) % 1547 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1548 (hp : Nat.Prime 1548) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1548 ∧ x * (s ^ 2 - x) % 1548 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1549 (hp : Nat.Prime 1549) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1549 ∧ x * (s ^ 2 - x) % 1549 = 1 :=
  ⟨9, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (hp : Nat.Prime 1550) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1550 ∧ x * (s ^ 2 - x) % 1550 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1551 (hp : Nat.Prime 1551) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1551 ∧ x * (s ^ 2 - x) % 1551 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1552 (hp : Nat.Prime 1552) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1552 ∧ x * (s ^ 2 - x) % 1552 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1553 (hp : Nat.Prime 1553) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1553 ∧ x * (s ^ 2 - x) % 1553 = 1 :=
  ⟨28, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (hp : Nat.Prime 1554) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1554 ∧ x * (s ^ 2 - x) % 1554 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1555 (hp : Nat.Prime 1555) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1555 ∧ x * (s ^ 2 - x) % 1555 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1556 (hp : Nat.Prime 1556) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1556 ∧ x * (s ^ 2 - x) % 1556 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1557 (hp : Nat.Prime 1557) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1557 ∧ x * (s ^ 2 - x) % 1557 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1558 (hp : Nat.Prime 1558) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1558 ∧ x * (s ^ 2 - x) % 1558 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1559 (hp : Nat.Prime 1559) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1559 ∧ x * (s ^ 2 - x) % 1559 = 1 :=
  ⟨20, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (hp : Nat.Prime 1560) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1560 ∧ x * (s ^ 2 - x) % 1560 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1561 (hp : Nat.Prime 1561) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1561 ∧ x * (s ^ 2 - x) % 1561 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1562 (hp : Nat.Prime 1562) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1562 ∧ x * (s ^ 2 - x) % 1562 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1563 (hp : Nat.Prime 1563) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1563 ∧ x * (s ^ 2 - x) % 1563 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1564 (hp : Nat.Prime 1564) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1564 ∧ x * (s ^ 2 - x) % 1564 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1565 (hp : Nat.Prime 1565) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1565 ∧ x * (s ^ 2 - x) % 1565 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1566 (hp : Nat.Prime 1566) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1566 ∧ x * (s ^ 2 - x) % 1566 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1567 (hp : Nat.Prime 1567) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1567 ∧ x * (s ^ 2 - x) % 1567 = 1 :=
  ⟨9, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (hp : Nat.Prime 1568) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1568 ∧ x * (s ^ 2 - x) % 1568 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1569 (hp : Nat.Prime 1569) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1569 ∧ x * (s ^ 2 - x) % 1569 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1570 (hp : Nat.Prime 1570) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1570 ∧ x * (s ^ 2 - x) % 1570 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1571 (hp : Nat.Prime 1571) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1571 ∧ x * (s ^ 2 - x) % 1571 = 1 :=
  ⟨25, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (hp : Nat.Prime 1572) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1572 ∧ x * (s ^ 2 - x) % 1572 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1573 (hp : Nat.Prime 1573) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1573 ∧ x * (s ^ 2 - x) % 1573 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1574 (hp : Nat.Prime 1574) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1574 ∧ x * (s ^ 2 - x) % 1574 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1575 (hp : Nat.Prime 1575) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1575 ∧ x * (s ^ 2 - x) % 1575 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1576 (hp : Nat.Prime 1576) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1576 ∧ x * (s ^ 2 - x) % 1576 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1577 (hp : Nat.Prime 1577) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1577 ∧ x * (s ^ 2 - x) % 1577 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1578 (hp : Nat.Prime 1578) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1578 ∧ x * (s ^ 2 - x) % 1578 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1579 (hp : Nat.Prime 1579) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1579 ∧ x * (s ^ 2 - x) % 1579 = 1 :=
  ⟨12, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (hp : Nat.Prime 1580) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1580 ∧ x * (s ^ 2 - x) % 1580 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1581 (hp : Nat.Prime 1581) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1581 ∧ x * (s ^ 2 - x) % 1581 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1582 (hp : Nat.Prime 1582) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1582 ∧ x * (s ^ 2 - x) % 1582 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1583 (hp : Nat.Prime 1583) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1583 ∧ x * (s ^ 2 - x) % 1583 = 1 :=
  ⟨9, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (hp : Nat.Prime 1584) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1584 ∧ x * (s ^ 2 - x) % 1584 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1585 (hp : Nat.Prime 1585) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1585 ∧ x * (s ^ 2 - x) % 1585 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1586 (hp : Nat.Prime 1586) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1586 ∧ x * (s ^ 2 - x) % 1586 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1587 (hp : Nat.Prime 1587) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1587 ∧ x * (s ^ 2 - x) % 1587 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1588 (hp : Nat.Prime 1588) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1588 ∧ x * (s ^ 2 - x) % 1588 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1589 (hp : Nat.Prime 1589) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1589 ∧ x * (s ^ 2 - x) % 1589 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1590 (hp : Nat.Prime 1590) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1590 ∧ x * (s ^ 2 - x) % 1590 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1591 (hp : Nat.Prime 1591) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1591 ∧ x * (s ^ 2 - x) % 1591 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1592 (hp : Nat.Prime 1592) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1592 ∧ x * (s ^ 2 - x) % 1592 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1593 (hp : Nat.Prime 1593) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1593 ∧ x * (s ^ 2 - x) % 1593 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1594 (hp : Nat.Prime 1594) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1594 ∧ x * (s ^ 2 - x) % 1594 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1595 (hp : Nat.Prime 1595) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1595 ∧ x * (s ^ 2 - x) % 1595 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1596 (hp : Nat.Prime 1596) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1596 ∧ x * (s ^ 2 - x) % 1596 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1597 (hp : Nat.Prime 1597) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1597 ∧ x * (s ^ 2 - x) % 1597 = 1 :=
  ⟨9, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (hp : Nat.Prime 1598) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1598 ∧ x * (s ^ 2 - x) % 1598 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1599 (hp : Nat.Prime 1599) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1599 ∧ x * (s ^ 2 - x) % 1599 = 1 :=
  absurd hp (by norm_num)
private theorem exists_1600 (hp : Nat.Prime 1600) : ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < 1600 ∧ x * (s ^ 2 - x) % 1600 = 1 :=
  absurd hp (by norm_num)
private theorem exists_block_1001_1020 (p : ℕ) (hlo : 1001 ≤ p) (hhi : p ≤ 1020) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1021_1040 (p : ℕ) (hlo : 1021 ≤ p) (hhi : p ≤ 1040) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1041_1060 (p : ℕ) (hlo : 1041 ≤ p) (hhi : p ≤ 1060) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1061_1080 (p : ℕ) (hlo : 1061 ≤ p) (hhi : p ≤ 1080) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1081_1100 (p : ℕ) (hlo : 1081 ≤ p) (hhi : p ≤ 1100) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1101_1120 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1120) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1121_1140 (p : ℕ) (hlo : 1121 ≤ p) (hhi : p ≤ 1140) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
private theorem exists_block_1141_1160 (p : ℕ) (hlo : 1141 ≤ p) (hhi : p ≤ 1160) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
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
  · exact exists_1151 hp
  · exact exists_1152 hp
  · exact exists_1153 hp
  · exact exists_1154 hp
  · exact exists_1155 hp
  · exact exists_1156 hp
  · exact exists_1157 hp
  · exact exists_1158 hp
  · exact exists_1159 hp
  · exact exists_1160 hp
private theorem exists_block_1161_1180 (p : ℕ) (hlo : 1161 ≤ p) (hhi : p ≤ 1180) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1161 hp
  · exact exists_1162 hp
  · exact exists_1163 hp
  · exact exists_1164 hp
  · exact exists_1165 hp
  · exact exists_1166 hp
  · exact exists_1167 hp
  · exact exists_1168 hp
  · exact exists_1169 hp
  · exact exists_1170 hp
  · exact exists_1171 hp
  · exact exists_1172 hp
  · exact exists_1173 hp
  · exact exists_1174 hp
  · exact exists_1175 hp
  · exact exists_1176 hp
  · exact exists_1177 hp
  · exact exists_1178 hp
  · exact exists_1179 hp
  · exact exists_1180 hp
private theorem exists_block_1181_1200 (p : ℕ) (hlo : 1181 ≤ p) (hhi : p ≤ 1200) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1181 hp
  · exact exists_1182 hp
  · exact exists_1183 hp
  · exact exists_1184 hp
  · exact exists_1185 hp
  · exact exists_1186 hp
  · exact exists_1187 hp
  · exact exists_1188 hp
  · exact exists_1189 hp
  · exact exists_1190 hp
  · exact exists_1191 hp
  · exact exists_1192 hp
  · exact exists_1193 hp
  · exact exists_1194 hp
  · exact exists_1195 hp
  · exact exists_1196 hp
  · exact exists_1197 hp
  · exact exists_1198 hp
  · exact exists_1199 hp
  · exact exists_1200 hp
private theorem exists_block_1201_1220 (p : ℕ) (hlo : 1201 ≤ p) (hhi : p ≤ 1220) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1201 hp
  · exact exists_1202 hp
  · exact exists_1203 hp
  · exact exists_1204 hp
  · exact exists_1205 hp
  · exact exists_1206 hp
  · exact exists_1207 hp
  · exact exists_1208 hp
  · exact exists_1209 hp
  · exact exists_1210 hp
  · exact exists_1211 hp
  · exact exists_1212 hp
  · exact exists_1213 hp
  · exact exists_1214 hp
  · exact exists_1215 hp
  · exact exists_1216 hp
  · exact exists_1217 hp
  · exact exists_1218 hp
  · exact exists_1219 hp
  · exact exists_1220 hp
private theorem exists_block_1221_1240 (p : ℕ) (hlo : 1221 ≤ p) (hhi : p ≤ 1240) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1221 hp
  · exact exists_1222 hp
  · exact exists_1223 hp
  · exact exists_1224 hp
  · exact exists_1225 hp
  · exact exists_1226 hp
  · exact exists_1227 hp
  · exact exists_1228 hp
  · exact exists_1229 hp
  · exact exists_1230 hp
  · exact exists_1231 hp
  · exact exists_1232 hp
  · exact exists_1233 hp
  · exact exists_1234 hp
  · exact exists_1235 hp
  · exact exists_1236 hp
  · exact exists_1237 hp
  · exact exists_1238 hp
  · exact exists_1239 hp
  · exact exists_1240 hp
private theorem exists_block_1241_1260 (p : ℕ) (hlo : 1241 ≤ p) (hhi : p ≤ 1260) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1241 hp
  · exact exists_1242 hp
  · exact exists_1243 hp
  · exact exists_1244 hp
  · exact exists_1245 hp
  · exact exists_1246 hp
  · exact exists_1247 hp
  · exact exists_1248 hp
  · exact exists_1249 hp
  · exact exists_1250 hp
  · exact exists_1251 hp
  · exact exists_1252 hp
  · exact exists_1253 hp
  · exact exists_1254 hp
  · exact exists_1255 hp
  · exact exists_1256 hp
  · exact exists_1257 hp
  · exact exists_1258 hp
  · exact exists_1259 hp
  · exact exists_1260 hp
private theorem exists_block_1261_1280 (p : ℕ) (hlo : 1261 ≤ p) (hhi : p ≤ 1280) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1261 hp
  · exact exists_1262 hp
  · exact exists_1263 hp
  · exact exists_1264 hp
  · exact exists_1265 hp
  · exact exists_1266 hp
  · exact exists_1267 hp
  · exact exists_1268 hp
  · exact exists_1269 hp
  · exact exists_1270 hp
  · exact exists_1271 hp
  · exact exists_1272 hp
  · exact exists_1273 hp
  · exact exists_1274 hp
  · exact exists_1275 hp
  · exact exists_1276 hp
  · exact exists_1277 hp
  · exact exists_1278 hp
  · exact exists_1279 hp
  · exact exists_1280 hp
private theorem exists_block_1281_1300 (p : ℕ) (hlo : 1281 ≤ p) (hhi : p ≤ 1300) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1281 hp
  · exact exists_1282 hp
  · exact exists_1283 hp
  · exact exists_1284 hp
  · exact exists_1285 hp
  · exact exists_1286 hp
  · exact exists_1287 hp
  · exact exists_1288 hp
  · exact exists_1289 hp
  · exact exists_1290 hp
  · exact exists_1291 hp
  · exact exists_1292 hp
  · exact exists_1293 hp
  · exact exists_1294 hp
  · exact exists_1295 hp
  · exact exists_1296 hp
  · exact exists_1297 hp
  · exact exists_1298 hp
  · exact exists_1299 hp
  · exact exists_1300 hp
private theorem exists_block_1301_1320 (p : ℕ) (hlo : 1301 ≤ p) (hhi : p ≤ 1320) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1301 hp
  · exact exists_1302 hp
  · exact exists_1303 hp
  · exact exists_1304 hp
  · exact exists_1305 hp
  · exact exists_1306 hp
  · exact exists_1307 hp
  · exact exists_1308 hp
  · exact exists_1309 hp
  · exact exists_1310 hp
  · exact exists_1311 hp
  · exact exists_1312 hp
  · exact exists_1313 hp
  · exact exists_1314 hp
  · exact exists_1315 hp
  · exact exists_1316 hp
  · exact exists_1317 hp
  · exact exists_1318 hp
  · exact exists_1319 hp
  · exact exists_1320 hp
private theorem exists_block_1321_1340 (p : ℕ) (hlo : 1321 ≤ p) (hhi : p ≤ 1340) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1321 hp
  · exact exists_1322 hp
  · exact exists_1323 hp
  · exact exists_1324 hp
  · exact exists_1325 hp
  · exact exists_1326 hp
  · exact exists_1327 hp
  · exact exists_1328 hp
  · exact exists_1329 hp
  · exact exists_1330 hp
  · exact exists_1331 hp
  · exact exists_1332 hp
  · exact exists_1333 hp
  · exact exists_1334 hp
  · exact exists_1335 hp
  · exact exists_1336 hp
  · exact exists_1337 hp
  · exact exists_1338 hp
  · exact exists_1339 hp
  · exact exists_1340 hp
private theorem exists_block_1341_1360 (p : ℕ) (hlo : 1341 ≤ p) (hhi : p ≤ 1360) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1341 hp
  · exact exists_1342 hp
  · exact exists_1343 hp
  · exact exists_1344 hp
  · exact exists_1345 hp
  · exact exists_1346 hp
  · exact exists_1347 hp
  · exact exists_1348 hp
  · exact exists_1349 hp
  · exact exists_1350 hp
  · exact exists_1351 hp
  · exact exists_1352 hp
  · exact exists_1353 hp
  · exact exists_1354 hp
  · exact exists_1355 hp
  · exact exists_1356 hp
  · exact exists_1357 hp
  · exact exists_1358 hp
  · exact exists_1359 hp
  · exact exists_1360 hp
private theorem exists_block_1361_1380 (p : ℕ) (hlo : 1361 ≤ p) (hhi : p ≤ 1380) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1361 hp
  · exact exists_1362 hp
  · exact exists_1363 hp
  · exact exists_1364 hp
  · exact exists_1365 hp
  · exact exists_1366 hp
  · exact exists_1367 hp
  · exact exists_1368 hp
  · exact exists_1369 hp
  · exact exists_1370 hp
  · exact exists_1371 hp
  · exact exists_1372 hp
  · exact exists_1373 hp
  · exact exists_1374 hp
  · exact exists_1375 hp
  · exact exists_1376 hp
  · exact exists_1377 hp
  · exact exists_1378 hp
  · exact exists_1379 hp
  · exact exists_1380 hp
private theorem exists_block_1381_1400 (p : ℕ) (hlo : 1381 ≤ p) (hhi : p ≤ 1400) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1381 hp
  · exact exists_1382 hp
  · exact exists_1383 hp
  · exact exists_1384 hp
  · exact exists_1385 hp
  · exact exists_1386 hp
  · exact exists_1387 hp
  · exact exists_1388 hp
  · exact exists_1389 hp
  · exact exists_1390 hp
  · exact exists_1391 hp
  · exact exists_1392 hp
  · exact exists_1393 hp
  · exact exists_1394 hp
  · exact exists_1395 hp
  · exact exists_1396 hp
  · exact exists_1397 hp
  · exact exists_1398 hp
  · exact exists_1399 hp
  · exact exists_1400 hp
private theorem exists_block_1401_1420 (p : ℕ) (hlo : 1401 ≤ p) (hhi : p ≤ 1420) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1401 hp
  · exact exists_1402 hp
  · exact exists_1403 hp
  · exact exists_1404 hp
  · exact exists_1405 hp
  · exact exists_1406 hp
  · exact exists_1407 hp
  · exact exists_1408 hp
  · exact exists_1409 hp
  · exact exists_1410 hp
  · exact exists_1411 hp
  · exact exists_1412 hp
  · exact exists_1413 hp
  · exact exists_1414 hp
  · exact exists_1415 hp
  · exact exists_1416 hp
  · exact exists_1417 hp
  · exact exists_1418 hp
  · exact exists_1419 hp
  · exact exists_1420 hp
private theorem exists_block_1421_1440 (p : ℕ) (hlo : 1421 ≤ p) (hhi : p ≤ 1440) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1421 hp
  · exact exists_1422 hp
  · exact exists_1423 hp
  · exact exists_1424 hp
  · exact exists_1425 hp
  · exact exists_1426 hp
  · exact exists_1427 hp
  · exact exists_1428 hp
  · exact exists_1429 hp
  · exact exists_1430 hp
  · exact exists_1431 hp
  · exact exists_1432 hp
  · exact exists_1433 hp
  · exact exists_1434 hp
  · exact exists_1435 hp
  · exact exists_1436 hp
  · exact exists_1437 hp
  · exact exists_1438 hp
  · exact exists_1439 hp
  · exact exists_1440 hp
private theorem exists_block_1441_1460 (p : ℕ) (hlo : 1441 ≤ p) (hhi : p ≤ 1460) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1441 hp
  · exact exists_1442 hp
  · exact exists_1443 hp
  · exact exists_1444 hp
  · exact exists_1445 hp
  · exact exists_1446 hp
  · exact exists_1447 hp
  · exact exists_1448 hp
  · exact exists_1449 hp
  · exact exists_1450 hp
  · exact exists_1451 hp
  · exact exists_1452 hp
  · exact exists_1453 hp
  · exact exists_1454 hp
  · exact exists_1455 hp
  · exact exists_1456 hp
  · exact exists_1457 hp
  · exact exists_1458 hp
  · exact exists_1459 hp
  · exact exists_1460 hp
private theorem exists_block_1461_1480 (p : ℕ) (hlo : 1461 ≤ p) (hhi : p ≤ 1480) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1461 hp
  · exact exists_1462 hp
  · exact exists_1463 hp
  · exact exists_1464 hp
  · exact exists_1465 hp
  · exact exists_1466 hp
  · exact exists_1467 hp
  · exact exists_1468 hp
  · exact exists_1469 hp
  · exact exists_1470 hp
  · exact exists_1471 hp
  · exact exists_1472 hp
  · exact exists_1473 hp
  · exact exists_1474 hp
  · exact exists_1475 hp
  · exact exists_1476 hp
  · exact exists_1477 hp
  · exact exists_1478 hp
  · exact exists_1479 hp
  · exact exists_1480 hp
private theorem exists_block_1481_1500 (p : ℕ) (hlo : 1481 ≤ p) (hhi : p ≤ 1500) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1481 hp
  · exact exists_1482 hp
  · exact exists_1483 hp
  · exact exists_1484 hp
  · exact exists_1485 hp
  · exact exists_1486 hp
  · exact exists_1487 hp
  · exact exists_1488 hp
  · exact exists_1489 hp
  · exact exists_1490 hp
  · exact exists_1491 hp
  · exact exists_1492 hp
  · exact exists_1493 hp
  · exact exists_1494 hp
  · exact exists_1495 hp
  · exact exists_1496 hp
  · exact exists_1497 hp
  · exact exists_1498 hp
  · exact exists_1499 hp
  · exact exists_1500 hp
private theorem exists_block_1501_1520 (p : ℕ) (hlo : 1501 ≤ p) (hhi : p ≤ 1520) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1501 hp
  · exact exists_1502 hp
  · exact exists_1503 hp
  · exact exists_1504 hp
  · exact exists_1505 hp
  · exact exists_1506 hp
  · exact exists_1507 hp
  · exact exists_1508 hp
  · exact exists_1509 hp
  · exact exists_1510 hp
  · exact exists_1511 hp
  · exact exists_1512 hp
  · exact exists_1513 hp
  · exact exists_1514 hp
  · exact exists_1515 hp
  · exact exists_1516 hp
  · exact exists_1517 hp
  · exact exists_1518 hp
  · exact exists_1519 hp
  · exact exists_1520 hp
private theorem exists_block_1521_1540 (p : ℕ) (hlo : 1521 ≤ p) (hhi : p ≤ 1540) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1521 hp
  · exact exists_1522 hp
  · exact exists_1523 hp
  · exact exists_1524 hp
  · exact exists_1525 hp
  · exact exists_1526 hp
  · exact exists_1527 hp
  · exact exists_1528 hp
  · exact exists_1529 hp
  · exact exists_1530 hp
  · exact exists_1531 hp
  · exact exists_1532 hp
  · exact exists_1533 hp
  · exact exists_1534 hp
  · exact exists_1535 hp
  · exact exists_1536 hp
  · exact exists_1537 hp
  · exact exists_1538 hp
  · exact exists_1539 hp
  · exact exists_1540 hp
private theorem exists_block_1541_1560 (p : ℕ) (hlo : 1541 ≤ p) (hhi : p ≤ 1560) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1541 hp
  · exact exists_1542 hp
  · exact exists_1543 hp
  · exact exists_1544 hp
  · exact exists_1545 hp
  · exact exists_1546 hp
  · exact exists_1547 hp
  · exact exists_1548 hp
  · exact exists_1549 hp
  · exact exists_1550 hp
  · exact exists_1551 hp
  · exact exists_1552 hp
  · exact exists_1553 hp
  · exact exists_1554 hp
  · exact exists_1555 hp
  · exact exists_1556 hp
  · exact exists_1557 hp
  · exact exists_1558 hp
  · exact exists_1559 hp
  · exact exists_1560 hp
private theorem exists_block_1561_1580 (p : ℕ) (hlo : 1561 ≤ p) (hhi : p ≤ 1580) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1561 hp
  · exact exists_1562 hp
  · exact exists_1563 hp
  · exact exists_1564 hp
  · exact exists_1565 hp
  · exact exists_1566 hp
  · exact exists_1567 hp
  · exact exists_1568 hp
  · exact exists_1569 hp
  · exact exists_1570 hp
  · exact exists_1571 hp
  · exact exists_1572 hp
  · exact exists_1573 hp
  · exact exists_1574 hp
  · exact exists_1575 hp
  · exact exists_1576 hp
  · exact exists_1577 hp
  · exact exists_1578 hp
  · exact exists_1579 hp
  · exact exists_1580 hp
private theorem exists_block_1581_1600 (p : ℕ) (hlo : 1581 ≤ p) (hhi : p ≤ 1600) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  interval_cases p
  · exact exists_1581 hp
  · exact exists_1582 hp
  · exact exists_1583 hp
  · exact exists_1584 hp
  · exact exists_1585 hp
  · exact exists_1586 hp
  · exact exists_1587 hp
  · exact exists_1588 hp
  · exact exists_1589 hp
  · exact exists_1590 hp
  · exact exists_1591 hp
  · exact exists_1592 hp
  · exact exists_1593 hp
  · exact exists_1594 hp
  · exact exists_1595 hp
  · exact exists_1596 hp
  · exact exists_1597 hp
  · exact exists_1598 hp
  · exact exists_1599 hp
  · exact exists_1600 hp

private theorem exists_of_range (p : ℕ) (hlo : 1001 ≤ p) (hN : p ≤ 1600) (hp : Nat.Prime p) :
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1 := by
  rcases Nat.lt_or_ge p 1021 with h1021 | h1021
  · exact exists_block_1001_1020 p hlo (Nat.lt_succ_iff.mp h1021) hp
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
  rcases Nat.lt_or_ge p 1161 with h1161 | h1161
  · exact exists_block_1141_1160 p h1141 (Nat.lt_succ_iff.mp h1161) hp
  rcases Nat.lt_or_ge p 1181 with h1181 | h1181
  · exact exists_block_1161_1180 p h1161 (Nat.lt_succ_iff.mp h1181) hp
  rcases Nat.lt_or_ge p 1201 with h1201 | h1201
  · exact exists_block_1181_1200 p h1181 (Nat.lt_succ_iff.mp h1201) hp
  rcases Nat.lt_or_ge p 1221 with h1221 | h1221
  · exact exists_block_1201_1220 p h1201 (Nat.lt_succ_iff.mp h1221) hp
  rcases Nat.lt_or_ge p 1241 with h1241 | h1241
  · exact exists_block_1221_1240 p h1221 (Nat.lt_succ_iff.mp h1241) hp
  rcases Nat.lt_or_ge p 1261 with h1261 | h1261
  · exact exists_block_1241_1260 p h1241 (Nat.lt_succ_iff.mp h1261) hp
  rcases Nat.lt_or_ge p 1281 with h1281 | h1281
  · exact exists_block_1261_1280 p h1261 (Nat.lt_succ_iff.mp h1281) hp
  rcases Nat.lt_or_ge p 1301 with h1301 | h1301
  · exact exists_block_1281_1300 p h1281 (Nat.lt_succ_iff.mp h1301) hp
  rcases Nat.lt_or_ge p 1321 with h1321 | h1321
  · exact exists_block_1301_1320 p h1301 (Nat.lt_succ_iff.mp h1321) hp
  rcases Nat.lt_or_ge p 1341 with h1341 | h1341
  · exact exists_block_1321_1340 p h1321 (Nat.lt_succ_iff.mp h1341) hp
  rcases Nat.lt_or_ge p 1361 with h1361 | h1361
  · exact exists_block_1341_1360 p h1341 (Nat.lt_succ_iff.mp h1361) hp
  rcases Nat.lt_or_ge p 1381 with h1381 | h1381
  · exact exists_block_1361_1380 p h1361 (Nat.lt_succ_iff.mp h1381) hp
  rcases Nat.lt_or_ge p 1401 with h1401 | h1401
  · exact exists_block_1381_1400 p h1381 (Nat.lt_succ_iff.mp h1401) hp
  rcases Nat.lt_or_ge p 1421 with h1421 | h1421
  · exact exists_block_1401_1420 p h1401 (Nat.lt_succ_iff.mp h1421) hp
  rcases Nat.lt_or_ge p 1441 with h1441 | h1441
  · exact exists_block_1421_1440 p h1421 (Nat.lt_succ_iff.mp h1441) hp
  rcases Nat.lt_or_ge p 1461 with h1461 | h1461
  · exact exists_block_1441_1460 p h1441 (Nat.lt_succ_iff.mp h1461) hp
  rcases Nat.lt_or_ge p 1481 with h1481 | h1481
  · exact exists_block_1461_1480 p h1461 (Nat.lt_succ_iff.mp h1481) hp
  rcases Nat.lt_or_ge p 1501 with h1501 | h1501
  · exact exists_block_1481_1500 p h1481 (Nat.lt_succ_iff.mp h1501) hp
  rcases Nat.lt_or_ge p 1521 with h1521 | h1521
  · exact exists_block_1501_1520 p h1501 (Nat.lt_succ_iff.mp h1521) hp
  rcases Nat.lt_or_ge p 1541 with h1541 | h1541
  · exact exists_block_1521_1540 p h1521 (Nat.lt_succ_iff.mp h1541) hp
  rcases Nat.lt_or_ge p 1561 with h1561 | h1561
  · exact exists_block_1541_1560 p h1541 (Nat.lt_succ_iff.mp h1561) hp
  rcases Nat.lt_or_ge p 1581 with h1581 | h1581
  · exact exists_block_1561_1580 p h1561 (Nat.lt_succ_iff.mp h1581) hp
  exact exists_block_1581_1600 p h1581 hN hp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 1600 → ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1600 < p → ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1

theorem H1_holds : H1 := by
  intro p hp hlo hhi
  exact exists_of_range p (by omega) hhi hp

theorem main : H1 → H2 → OMA.R_oeis_a260928_R1.H2 := by
  intro h1 h2 p hp hlo
  rcases Nat.lt_or_ge 1600 p with h | h
  · exact h2 p hp h
  · exact h1 p hp hlo h

end OMA.R_oeis_a260928_R1_H2_R1
