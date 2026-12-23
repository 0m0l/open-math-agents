import OMAReductions.R_oeis_a219026_R1_H1_R1
import Mathlib

/-
  Every odd n with 1000 < n ≤ 1150 has a prime p ≤ n with 2n - p and 2n + p - 2 prime.
  The leftover is every odd n > 1150.
-/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1

private theorem exists_1001 (ho : Odd 1001) : ∃ p : ℕ, p ≤ 1001 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1001 - p) ∧ Nat.Prime (2 * 1001 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (ho : Odd 1002) : ∃ p : ℕ, p ≤ 1002 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1002 - p) ∧ Nat.Prime (2 * 1002 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1003 (ho : Odd 1003) : ∃ p : ℕ, p ≤ 1003 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1003 - p) ∧ Nat.Prime (2 * 1003 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (ho : Odd 1004) : ∃ p : ℕ, p ≤ 1004 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1004 - p) ∧ Nat.Prime (2 * 1004 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1005 (ho : Odd 1005) : ∃ p : ℕ, p ≤ 1005 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1005 - p) ∧ Nat.Prime (2 * 1005 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (ho : Odd 1006) : ∃ p : ℕ, p ≤ 1006 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1006 - p) ∧ Nat.Prime (2 * 1006 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1007 (ho : Odd 1007) : ∃ p : ℕ, p ≤ 1007 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1007 - p) ∧ Nat.Prime (2 * 1007 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (ho : Odd 1008) : ∃ p : ℕ, p ≤ 1008 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1008 - p) ∧ Nat.Prime (2 * 1008 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1009 (ho : Odd 1009) : ∃ p : ℕ, p ≤ 1009 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1009 - p) ∧ Nat.Prime (2 * 1009 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (ho : Odd 1010) : ∃ p : ℕ, p ≤ 1010 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1010 - p) ∧ Nat.Prime (2 * 1010 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1011 (ho : Odd 1011) : ∃ p : ℕ, p ≤ 1011 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1011 - p) ∧ Nat.Prime (2 * 1011 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (ho : Odd 1012) : ∃ p : ℕ, p ≤ 1012 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1012 - p) ∧ Nat.Prime (2 * 1012 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1013 (ho : Odd 1013) : ∃ p : ℕ, p ≤ 1013 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1013 - p) ∧ Nat.Prime (2 * 1013 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (ho : Odd 1014) : ∃ p : ℕ, p ≤ 1014 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1014 - p) ∧ Nat.Prime (2 * 1014 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1015 (ho : Odd 1015) : ∃ p : ℕ, p ≤ 1015 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1015 - p) ∧ Nat.Prime (2 * 1015 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (ho : Odd 1016) : ∃ p : ℕ, p ≤ 1016 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1016 - p) ∧ Nat.Prime (2 * 1016 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1017 (ho : Odd 1017) : ∃ p : ℕ, p ≤ 1017 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1017 - p) ∧ Nat.Prime (2 * 1017 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (ho : Odd 1018) : ∃ p : ℕ, p ≤ 1018 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1018 - p) ∧ Nat.Prime (2 * 1018 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1019 (ho : Odd 1019) : ∃ p : ℕ, p ≤ 1019 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1019 - p) ∧ Nat.Prime (2 * 1019 + p - 2) :=
  ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (ho : Odd 1020) : ∃ p : ℕ, p ≤ 1020 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1020 - p) ∧ Nat.Prime (2 * 1020 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1021 (ho : Odd 1021) : ∃ p : ℕ, p ≤ 1021 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1021 - p) ∧ Nat.Prime (2 * 1021 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (ho : Odd 1022) : ∃ p : ℕ, p ≤ 1022 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1022 - p) ∧ Nat.Prime (2 * 1022 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1023 (ho : Odd 1023) : ∃ p : ℕ, p ≤ 1023 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1023 - p) ∧ Nat.Prime (2 * 1023 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (ho : Odd 1024) : ∃ p : ℕ, p ≤ 1024 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1024 - p) ∧ Nat.Prime (2 * 1024 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1025 (ho : Odd 1025) : ∃ p : ℕ, p ≤ 1025 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1025 - p) ∧ Nat.Prime (2 * 1025 + p - 2) :=
  ⟨173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (ho : Odd 1026) : ∃ p : ℕ, p ≤ 1026 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1026 - p) ∧ Nat.Prime (2 * 1026 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1027 (ho : Odd 1027) : ∃ p : ℕ, p ≤ 1027 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1027 - p) ∧ Nat.Prime (2 * 1027 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (ho : Odd 1028) : ∃ p : ℕ, p ≤ 1028 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1028 - p) ∧ Nat.Prime (2 * 1028 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1029 (ho : Odd 1029) : ∃ p : ℕ, p ≤ 1029 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1029 - p) ∧ Nat.Prime (2 * 1029 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (ho : Odd 1030) : ∃ p : ℕ, p ≤ 1030 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1030 - p) ∧ Nat.Prime (2 * 1030 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1031 (ho : Odd 1031) : ∃ p : ℕ, p ≤ 1031 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1031 - p) ∧ Nat.Prime (2 * 1031 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (ho : Odd 1032) : ∃ p : ℕ, p ≤ 1032 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1032 - p) ∧ Nat.Prime (2 * 1032 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1033 (ho : Odd 1033) : ∃ p : ℕ, p ≤ 1033 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1033 - p) ∧ Nat.Prime (2 * 1033 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (ho : Odd 1034) : ∃ p : ℕ, p ≤ 1034 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1034 - p) ∧ Nat.Prime (2 * 1034 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1035 (ho : Odd 1035) : ∃ p : ℕ, p ≤ 1035 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1035 - p) ∧ Nat.Prime (2 * 1035 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (ho : Odd 1036) : ∃ p : ℕ, p ≤ 1036 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1036 - p) ∧ Nat.Prime (2 * 1036 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1037 (ho : Odd 1037) : ∃ p : ℕ, p ≤ 1037 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1037 - p) ∧ Nat.Prime (2 * 1037 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (ho : Odd 1038) : ∃ p : ℕ, p ≤ 1038 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1038 - p) ∧ Nat.Prime (2 * 1038 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1039 (ho : Odd 1039) : ∃ p : ℕ, p ≤ 1039 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1039 - p) ∧ Nat.Prime (2 * 1039 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (ho : Odd 1040) : ∃ p : ℕ, p ≤ 1040 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1040 - p) ∧ Nat.Prime (2 * 1040 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1041 (ho : Odd 1041) : ∃ p : ℕ, p ≤ 1041 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1041 - p) ∧ Nat.Prime (2 * 1041 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (ho : Odd 1042) : ∃ p : ℕ, p ≤ 1042 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1042 - p) ∧ Nat.Prime (2 * 1042 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1043 (ho : Odd 1043) : ∃ p : ℕ, p ≤ 1043 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1043 - p) ∧ Nat.Prime (2 * 1043 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (ho : Odd 1044) : ∃ p : ℕ, p ≤ 1044 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1044 - p) ∧ Nat.Prime (2 * 1044 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1045 (ho : Odd 1045) : ∃ p : ℕ, p ≤ 1045 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1045 - p) ∧ Nat.Prime (2 * 1045 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (ho : Odd 1046) : ∃ p : ℕ, p ≤ 1046 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1046 - p) ∧ Nat.Prime (2 * 1046 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1047 (ho : Odd 1047) : ∃ p : ℕ, p ≤ 1047 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1047 - p) ∧ Nat.Prime (2 * 1047 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (ho : Odd 1048) : ∃ p : ℕ, p ≤ 1048 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1048 - p) ∧ Nat.Prime (2 * 1048 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1049 (ho : Odd 1049) : ∃ p : ℕ, p ≤ 1049 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1049 - p) ∧ Nat.Prime (2 * 1049 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (ho : Odd 1050) : ∃ p : ℕ, p ≤ 1050 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1050 - p) ∧ Nat.Prime (2 * 1050 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1051 (ho : Odd 1051) : ∃ p : ℕ, p ≤ 1051 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1051 - p) ∧ Nat.Prime (2 * 1051 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (ho : Odd 1052) : ∃ p : ℕ, p ≤ 1052 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1052 - p) ∧ Nat.Prime (2 * 1052 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1053 (ho : Odd 1053) : ∃ p : ℕ, p ≤ 1053 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1053 - p) ∧ Nat.Prime (2 * 1053 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (ho : Odd 1054) : ∃ p : ℕ, p ≤ 1054 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1054 - p) ∧ Nat.Prime (2 * 1054 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1055 (ho : Odd 1055) : ∃ p : ℕ, p ≤ 1055 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1055 - p) ∧ Nat.Prime (2 * 1055 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (ho : Odd 1056) : ∃ p : ℕ, p ≤ 1056 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1056 - p) ∧ Nat.Prime (2 * 1056 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1057 (ho : Odd 1057) : ∃ p : ℕ, p ≤ 1057 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1057 - p) ∧ Nat.Prime (2 * 1057 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (ho : Odd 1058) : ∃ p : ℕ, p ≤ 1058 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1058 - p) ∧ Nat.Prime (2 * 1058 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1059 (ho : Odd 1059) : ∃ p : ℕ, p ≤ 1059 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1059 - p) ∧ Nat.Prime (2 * 1059 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (ho : Odd 1060) : ∃ p : ℕ, p ≤ 1060 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1060 - p) ∧ Nat.Prime (2 * 1060 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1061 (ho : Odd 1061) : ∃ p : ℕ, p ≤ 1061 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1061 - p) ∧ Nat.Prime (2 * 1061 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (ho : Odd 1062) : ∃ p : ℕ, p ≤ 1062 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1062 - p) ∧ Nat.Prime (2 * 1062 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1063 (ho : Odd 1063) : ∃ p : ℕ, p ≤ 1063 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1063 - p) ∧ Nat.Prime (2 * 1063 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (ho : Odd 1064) : ∃ p : ℕ, p ≤ 1064 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1064 - p) ∧ Nat.Prime (2 * 1064 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1065 (ho : Odd 1065) : ∃ p : ℕ, p ≤ 1065 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1065 - p) ∧ Nat.Prime (2 * 1065 + p - 2) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (ho : Odd 1066) : ∃ p : ℕ, p ≤ 1066 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1066 - p) ∧ Nat.Prime (2 * 1066 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1067 (ho : Odd 1067) : ∃ p : ℕ, p ≤ 1067 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1067 - p) ∧ Nat.Prime (2 * 1067 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (ho : Odd 1068) : ∃ p : ℕ, p ≤ 1068 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1068 - p) ∧ Nat.Prime (2 * 1068 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1069 (ho : Odd 1069) : ∃ p : ℕ, p ≤ 1069 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1069 - p) ∧ Nat.Prime (2 * 1069 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (ho : Odd 1070) : ∃ p : ℕ, p ≤ 1070 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1070 - p) ∧ Nat.Prime (2 * 1070 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1071 (ho : Odd 1071) : ∃ p : ℕ, p ≤ 1071 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1071 - p) ∧ Nat.Prime (2 * 1071 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (ho : Odd 1072) : ∃ p : ℕ, p ≤ 1072 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1072 - p) ∧ Nat.Prime (2 * 1072 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1073 (ho : Odd 1073) : ∃ p : ℕ, p ≤ 1073 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1073 - p) ∧ Nat.Prime (2 * 1073 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (ho : Odd 1074) : ∃ p : ℕ, p ≤ 1074 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1074 - p) ∧ Nat.Prime (2 * 1074 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1075 (ho : Odd 1075) : ∃ p : ℕ, p ≤ 1075 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1075 - p) ∧ Nat.Prime (2 * 1075 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (ho : Odd 1076) : ∃ p : ℕ, p ≤ 1076 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1076 - p) ∧ Nat.Prime (2 * 1076 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1077 (ho : Odd 1077) : ∃ p : ℕ, p ≤ 1077 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1077 - p) ∧ Nat.Prime (2 * 1077 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (ho : Odd 1078) : ∃ p : ℕ, p ≤ 1078 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1078 - p) ∧ Nat.Prime (2 * 1078 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1079 (ho : Odd 1079) : ∃ p : ℕ, p ≤ 1079 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1079 - p) ∧ Nat.Prime (2 * 1079 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (ho : Odd 1080) : ∃ p : ℕ, p ≤ 1080 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1080 - p) ∧ Nat.Prime (2 * 1080 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1081 (ho : Odd 1081) : ∃ p : ℕ, p ≤ 1081 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1081 - p) ∧ Nat.Prime (2 * 1081 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (ho : Odd 1082) : ∃ p : ℕ, p ≤ 1082 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1082 - p) ∧ Nat.Prime (2 * 1082 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1083 (ho : Odd 1083) : ∃ p : ℕ, p ≤ 1083 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1083 - p) ∧ Nat.Prime (2 * 1083 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (ho : Odd 1084) : ∃ p : ℕ, p ≤ 1084 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1084 - p) ∧ Nat.Prime (2 * 1084 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1085 (ho : Odd 1085) : ∃ p : ℕ, p ≤ 1085 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1085 - p) ∧ Nat.Prime (2 * 1085 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (ho : Odd 1086) : ∃ p : ℕ, p ≤ 1086 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1086 - p) ∧ Nat.Prime (2 * 1086 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1087 (ho : Odd 1087) : ∃ p : ℕ, p ≤ 1087 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1087 - p) ∧ Nat.Prime (2 * 1087 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (ho : Odd 1088) : ∃ p : ℕ, p ≤ 1088 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1088 - p) ∧ Nat.Prime (2 * 1088 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1089 (ho : Odd 1089) : ∃ p : ℕ, p ≤ 1089 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1089 - p) ∧ Nat.Prime (2 * 1089 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (ho : Odd 1090) : ∃ p : ℕ, p ≤ 1090 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1090 - p) ∧ Nat.Prime (2 * 1090 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1091 (ho : Odd 1091) : ∃ p : ℕ, p ≤ 1091 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1091 - p) ∧ Nat.Prime (2 * 1091 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (ho : Odd 1092) : ∃ p : ℕ, p ≤ 1092 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1092 - p) ∧ Nat.Prime (2 * 1092 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1093 (ho : Odd 1093) : ∃ p : ℕ, p ≤ 1093 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1093 - p) ∧ Nat.Prime (2 * 1093 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (ho : Odd 1094) : ∃ p : ℕ, p ≤ 1094 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1094 - p) ∧ Nat.Prime (2 * 1094 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1095 (ho : Odd 1095) : ∃ p : ℕ, p ≤ 1095 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1095 - p) ∧ Nat.Prime (2 * 1095 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (ho : Odd 1096) : ∃ p : ℕ, p ≤ 1096 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1096 - p) ∧ Nat.Prime (2 * 1096 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1097 (ho : Odd 1097) : ∃ p : ℕ, p ≤ 1097 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1097 - p) ∧ Nat.Prime (2 * 1097 + p - 2) :=
  ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (ho : Odd 1098) : ∃ p : ℕ, p ≤ 1098 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1098 - p) ∧ Nat.Prime (2 * 1098 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1099 (ho : Odd 1099) : ∃ p : ℕ, p ≤ 1099 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1099 - p) ∧ Nat.Prime (2 * 1099 + p - 2) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (ho : Odd 1100) : ∃ p : ℕ, p ≤ 1100 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1100 - p) ∧ Nat.Prime (2 * 1100 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1101 (ho : Odd 1101) : ∃ p : ℕ, p ≤ 1101 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1101 - p) ∧ Nat.Prime (2 * 1101 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (ho : Odd 1102) : ∃ p : ℕ, p ≤ 1102 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1102 - p) ∧ Nat.Prime (2 * 1102 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1103 (ho : Odd 1103) : ∃ p : ℕ, p ≤ 1103 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1103 - p) ∧ Nat.Prime (2 * 1103 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (ho : Odd 1104) : ∃ p : ℕ, p ≤ 1104 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1104 - p) ∧ Nat.Prime (2 * 1104 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1105 (ho : Odd 1105) : ∃ p : ℕ, p ≤ 1105 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1105 - p) ∧ Nat.Prime (2 * 1105 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (ho : Odd 1106) : ∃ p : ℕ, p ≤ 1106 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1106 - p) ∧ Nat.Prime (2 * 1106 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1107 (ho : Odd 1107) : ∃ p : ℕ, p ≤ 1107 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1107 - p) ∧ Nat.Prime (2 * 1107 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (ho : Odd 1108) : ∃ p : ℕ, p ≤ 1108 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1108 - p) ∧ Nat.Prime (2 * 1108 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1109 (ho : Odd 1109) : ∃ p : ℕ, p ≤ 1109 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1109 - p) ∧ Nat.Prime (2 * 1109 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (ho : Odd 1110) : ∃ p : ℕ, p ≤ 1110 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1110 - p) ∧ Nat.Prime (2 * 1110 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1111 (ho : Odd 1111) : ∃ p : ℕ, p ≤ 1111 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1111 - p) ∧ Nat.Prime (2 * 1111 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (ho : Odd 1112) : ∃ p : ℕ, p ≤ 1112 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1112 - p) ∧ Nat.Prime (2 * 1112 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1113 (ho : Odd 1113) : ∃ p : ℕ, p ≤ 1113 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1113 - p) ∧ Nat.Prime (2 * 1113 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (ho : Odd 1114) : ∃ p : ℕ, p ≤ 1114 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1114 - p) ∧ Nat.Prime (2 * 1114 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1115 (ho : Odd 1115) : ∃ p : ℕ, p ≤ 1115 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1115 - p) ∧ Nat.Prime (2 * 1115 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (ho : Odd 1116) : ∃ p : ℕ, p ≤ 1116 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1116 - p) ∧ Nat.Prime (2 * 1116 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1117 (ho : Odd 1117) : ∃ p : ℕ, p ≤ 1117 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1117 - p) ∧ Nat.Prime (2 * 1117 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (ho : Odd 1118) : ∃ p : ℕ, p ≤ 1118 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1118 - p) ∧ Nat.Prime (2 * 1118 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1119 (ho : Odd 1119) : ∃ p : ℕ, p ≤ 1119 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1119 - p) ∧ Nat.Prime (2 * 1119 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (ho : Odd 1120) : ∃ p : ℕ, p ≤ 1120 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1120 - p) ∧ Nat.Prime (2 * 1120 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1121 (ho : Odd 1121) : ∃ p : ℕ, p ≤ 1121 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1121 - p) ∧ Nat.Prime (2 * 1121 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (ho : Odd 1122) : ∃ p : ℕ, p ≤ 1122 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1122 - p) ∧ Nat.Prime (2 * 1122 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1123 (ho : Odd 1123) : ∃ p : ℕ, p ≤ 1123 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1123 - p) ∧ Nat.Prime (2 * 1123 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (ho : Odd 1124) : ∃ p : ℕ, p ≤ 1124 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1124 - p) ∧ Nat.Prime (2 * 1124 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1125 (ho : Odd 1125) : ∃ p : ℕ, p ≤ 1125 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1125 - p) ∧ Nat.Prime (2 * 1125 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (ho : Odd 1126) : ∃ p : ℕ, p ≤ 1126 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1126 - p) ∧ Nat.Prime (2 * 1126 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1127 (ho : Odd 1127) : ∃ p : ℕ, p ≤ 1127 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1127 - p) ∧ Nat.Prime (2 * 1127 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (ho : Odd 1128) : ∃ p : ℕ, p ≤ 1128 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1128 - p) ∧ Nat.Prime (2 * 1128 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1129 (ho : Odd 1129) : ∃ p : ℕ, p ≤ 1129 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1129 - p) ∧ Nat.Prime (2 * 1129 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (ho : Odd 1130) : ∃ p : ℕ, p ≤ 1130 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1130 - p) ∧ Nat.Prime (2 * 1130 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1131 (ho : Odd 1131) : ∃ p : ℕ, p ≤ 1131 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1131 - p) ∧ Nat.Prime (2 * 1131 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (ho : Odd 1132) : ∃ p : ℕ, p ≤ 1132 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1132 - p) ∧ Nat.Prime (2 * 1132 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1133 (ho : Odd 1133) : ∃ p : ℕ, p ≤ 1133 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1133 - p) ∧ Nat.Prime (2 * 1133 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (ho : Odd 1134) : ∃ p : ℕ, p ≤ 1134 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1134 - p) ∧ Nat.Prime (2 * 1134 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1135 (ho : Odd 1135) : ∃ p : ℕ, p ≤ 1135 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1135 - p) ∧ Nat.Prime (2 * 1135 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (ho : Odd 1136) : ∃ p : ℕ, p ≤ 1136 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1136 - p) ∧ Nat.Prime (2 * 1136 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1137 (ho : Odd 1137) : ∃ p : ℕ, p ≤ 1137 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1137 - p) ∧ Nat.Prime (2 * 1137 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (ho : Odd 1138) : ∃ p : ℕ, p ≤ 1138 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1138 - p) ∧ Nat.Prime (2 * 1138 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1139 (ho : Odd 1139) : ∃ p : ℕ, p ≤ 1139 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1139 - p) ∧ Nat.Prime (2 * 1139 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (ho : Odd 1140) : ∃ p : ℕ, p ≤ 1140 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1140 - p) ∧ Nat.Prime (2 * 1140 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1141 (ho : Odd 1141) : ∃ p : ℕ, p ≤ 1141 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1141 - p) ∧ Nat.Prime (2 * 1141 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (ho : Odd 1142) : ∃ p : ℕ, p ≤ 1142 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1142 - p) ∧ Nat.Prime (2 * 1142 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1143 (ho : Odd 1143) : ∃ p : ℕ, p ≤ 1143 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1143 - p) ∧ Nat.Prime (2 * 1143 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (ho : Odd 1144) : ∃ p : ℕ, p ≤ 1144 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1144 - p) ∧ Nat.Prime (2 * 1144 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1145 (ho : Odd 1145) : ∃ p : ℕ, p ≤ 1145 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1145 - p) ∧ Nat.Prime (2 * 1145 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (ho : Odd 1146) : ∃ p : ℕ, p ≤ 1146 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1146 - p) ∧ Nat.Prime (2 * 1146 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1147 (ho : Odd 1147) : ∃ p : ℕ, p ≤ 1147 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1147 - p) ∧ Nat.Prime (2 * 1147 + p - 2) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (ho : Odd 1148) : ∃ p : ℕ, p ≤ 1148 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1148 - p) ∧ Nat.Prime (2 * 1148 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1149 (ho : Odd 1149) : ∃ p : ℕ, p ≤ 1149 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1149 - p) ∧ Nat.Prime (2 * 1149 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (ho : Odd 1150) : ∃ p : ℕ, p ≤ 1150 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1150 - p) ∧ Nat.Prime (2 * 1150 + p - 2) :=
  absurd ho (by decide)
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1001 ho
  · exact exists_1002 ho
  · exact exists_1003 ho
  · exact exists_1004 ho
  · exact exists_1005 ho
  · exact exists_1006 ho
  · exact exists_1007 ho
  · exact exists_1008 ho
  · exact exists_1009 ho
  · exact exists_1010 ho
  · exact exists_1011 ho
  · exact exists_1012 ho
  · exact exists_1013 ho
  · exact exists_1014 ho
  · exact exists_1015 ho
  · exact exists_1016 ho
  · exact exists_1017 ho
  · exact exists_1018 ho
  · exact exists_1019 ho
  · exact exists_1020 ho
private theorem exists_block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1021 ho
  · exact exists_1022 ho
  · exact exists_1023 ho
  · exact exists_1024 ho
  · exact exists_1025 ho
  · exact exists_1026 ho
  · exact exists_1027 ho
  · exact exists_1028 ho
  · exact exists_1029 ho
  · exact exists_1030 ho
  · exact exists_1031 ho
  · exact exists_1032 ho
  · exact exists_1033 ho
  · exact exists_1034 ho
  · exact exists_1035 ho
  · exact exists_1036 ho
  · exact exists_1037 ho
  · exact exists_1038 ho
  · exact exists_1039 ho
  · exact exists_1040 ho
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1041 ho
  · exact exists_1042 ho
  · exact exists_1043 ho
  · exact exists_1044 ho
  · exact exists_1045 ho
  · exact exists_1046 ho
  · exact exists_1047 ho
  · exact exists_1048 ho
  · exact exists_1049 ho
  · exact exists_1050 ho
  · exact exists_1051 ho
  · exact exists_1052 ho
  · exact exists_1053 ho
  · exact exists_1054 ho
  · exact exists_1055 ho
  · exact exists_1056 ho
  · exact exists_1057 ho
  · exact exists_1058 ho
  · exact exists_1059 ho
  · exact exists_1060 ho
private theorem exists_block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1061 ho
  · exact exists_1062 ho
  · exact exists_1063 ho
  · exact exists_1064 ho
  · exact exists_1065 ho
  · exact exists_1066 ho
  · exact exists_1067 ho
  · exact exists_1068 ho
  · exact exists_1069 ho
  · exact exists_1070 ho
  · exact exists_1071 ho
  · exact exists_1072 ho
  · exact exists_1073 ho
  · exact exists_1074 ho
  · exact exists_1075 ho
  · exact exists_1076 ho
  · exact exists_1077 ho
  · exact exists_1078 ho
  · exact exists_1079 ho
  · exact exists_1080 ho
private theorem exists_block_1081_1100 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1100) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1081 ho
  · exact exists_1082 ho
  · exact exists_1083 ho
  · exact exists_1084 ho
  · exact exists_1085 ho
  · exact exists_1086 ho
  · exact exists_1087 ho
  · exact exists_1088 ho
  · exact exists_1089 ho
  · exact exists_1090 ho
  · exact exists_1091 ho
  · exact exists_1092 ho
  · exact exists_1093 ho
  · exact exists_1094 ho
  · exact exists_1095 ho
  · exact exists_1096 ho
  · exact exists_1097 ho
  · exact exists_1098 ho
  · exact exists_1099 ho
  · exact exists_1100 ho
private theorem exists_block_1101_1120 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1120) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1101 ho
  · exact exists_1102 ho
  · exact exists_1103 ho
  · exact exists_1104 ho
  · exact exists_1105 ho
  · exact exists_1106 ho
  · exact exists_1107 ho
  · exact exists_1108 ho
  · exact exists_1109 ho
  · exact exists_1110 ho
  · exact exists_1111 ho
  · exact exists_1112 ho
  · exact exists_1113 ho
  · exact exists_1114 ho
  · exact exists_1115 ho
  · exact exists_1116 ho
  · exact exists_1117 ho
  · exact exists_1118 ho
  · exact exists_1119 ho
  · exact exists_1120 ho
private theorem exists_block_1121_1140 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1140) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1121 ho
  · exact exists_1122 ho
  · exact exists_1123 ho
  · exact exists_1124 ho
  · exact exists_1125 ho
  · exact exists_1126 ho
  · exact exists_1127 ho
  · exact exists_1128 ho
  · exact exists_1129 ho
  · exact exists_1130 ho
  · exact exists_1131 ho
  · exact exists_1132 ho
  · exact exists_1133 ho
  · exact exists_1134 ho
  · exact exists_1135 ho
  · exact exists_1136 ho
  · exact exists_1137 ho
  · exact exists_1138 ho
  · exact exists_1139 ho
  · exact exists_1140 ho
private theorem exists_block_1141_1150 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1150) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1141 ho
  · exact exists_1142 ho
  · exact exists_1143 ho
  · exact exists_1144 ho
  · exact exists_1145 ho
  · exact exists_1146 ho
  · exact exists_1147 ho
  · exact exists_1148 ho
  · exact exists_1149 ho
  · exact exists_1150 ho

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1150) (ho : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact exists_block_1001_1020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) ho
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact exists_block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041) ho
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061) ho
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact exists_block_1061_1080 n h1061 (Nat.lt_succ_iff.mp h1081) ho
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1081_1100 n h1081 (Nat.lt_succ_iff.mp h1101) ho
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact exists_block_1101_1120 n h1101 (Nat.lt_succ_iff.mp h1121) ho
  rcases Nat.lt_or_ge n 1141 with h1141 | h1141
  · exact exists_block_1121_1140 n h1121 (Nat.lt_succ_iff.mp h1141) ho
  exact exists_block_1141_1150 n h1141 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1.H2 := by
  intro h1 h2 n h150 ho hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h h150 ho
  · exact h1 n hl h ho

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1
