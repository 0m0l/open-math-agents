import OMAReductions.R_mo_334474_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 is x^2 + y^2 + (2^a 3^b)^2 + (2^c 5^d)^2.
  The leftover is every n > 1150.
-/

namespace OMA.R_mo_334474_R1_H2_R1

private theorem exists_1001 : ∃ x y a b c d : ℕ, 1001 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 0, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1002 : ∃ x y a b c d : ℕ, 1002 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 10, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1003 : ∃ x y a b c d : ℕ, 1003 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 4, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1004 : ∃ x y a b c d : ℕ, 1004 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 3, 0, 1, 0, 1, by norm_num⟩
private theorem exists_1005 : ∃ x y a b c d : ℕ, 1005 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 10, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1006 : ∃ x y a b c d : ℕ, 1006 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨28, 14, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1007 : ∃ x y a b c d : ℕ, 1007 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 9, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1008 : ∃ x y a b c d : ℕ, 1008 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 10, 1, 0, 1, 0, by norm_num⟩
private theorem exists_1009 : ∃ x y a b c d : ℕ, 1009 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 0, 0, 1, 1, 1, by norm_num⟩
private theorem exists_1010 : ∃ x y a b c d : ℕ, 1010 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 3, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1011 : ∃ x y a b c d : ℕ, 1011 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨28, 15, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1012 : ∃ x y a b c d : ℕ, 1012 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 7, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1013 : ∃ x y a b c d : ℕ, 1013 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 6, 0, 0, 2, 1, by norm_num⟩
private theorem exists_1014 : ∃ x y a b c d : ℕ, 1014 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨18, 8, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1015 : ∃ x y a b c d : ℕ, 1015 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨23, 22, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1016 : ∃ x y a b c d : ℕ, 1016 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 6, 1, 0, 2, 1, by norm_num⟩
private theorem exists_1017 : ∃ x y a b c d : ℕ, 1017 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 4, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1018 : ∃ x y a b c d : ℕ, 1018 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨14, 14, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1019 : ∃ x y a b c d : ℕ, 1019 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 21, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1020 : ∃ x y a b c d : ℕ, 1020 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 17, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1021 : ∃ x y a b c d : ℕ, 1021 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 6, 0, 1, 2, 1, by norm_num⟩
private theorem exists_1022 : ∃ x y a b c d : ℕ, 1022 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 21, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1023 : ∃ x y a b c d : ℕ, 1023 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 11, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1024 : ∃ x y a b c d : ℕ, 1024 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨16, 16, 4, 0, 4, 0, by norm_num⟩
private theorem exists_1025 : ∃ x y a b c d : ℕ, 1025 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨0, 0, 0, 0, 5, 0, by norm_num⟩
private theorem exists_1026 : ∃ x y a b c d : ℕ, 1026 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1027 : ∃ x y a b c d : ℕ, 1027 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 1, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1028 : ∃ x y a b c d : ℕ, 1028 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 17, 0, 1, 0, 0, by norm_num⟩
private theorem exists_1029 : ∃ x y a b c d : ℕ, 1029 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1030 : ∃ x y a b c d : ℕ, 1030 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 2, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1031 : ∃ x y a b c d : ℕ, 1031 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨18, 9, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1032 : ∃ x y a b c d : ℕ, 1032 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 1, 0, 1, 0, by norm_num⟩
private theorem exists_1033 : ∃ x y a b c d : ℕ, 1033 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 2, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1034 : ∃ x y a b c d : ℕ, 1034 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 21, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1035 : ∃ x y a b c d : ℕ, 1035 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 3, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1036 : ∃ x y a b c d : ℕ, 1036 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 7, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1037 : ∃ x y a b c d : ℕ, 1037 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 6, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1038 : ∃ x y a b c d : ℕ, 1038 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 3, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1039 : ∃ x y a b c d : ℕ, 1039 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨29, 14, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1040 : ∃ x y a b c d : ℕ, 1040 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 6, 1, 0, 1, 1, by norm_num⟩
private theorem exists_1041 : ∃ x y a b c d : ℕ, 1041 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1042 : ∃ x y a b c d : ℕ, 1042 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1043 : ∃ x y a b c d : ℕ, 1043 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 21, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1044 : ∃ x y a b c d : ℕ, 1044 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 9, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1045 : ∃ x y a b c d : ℕ, 1045 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1046 : ∃ x y a b c d : ℕ, 1046 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1047 : ∃ x y a b c d : ℕ, 1047 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 11, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1048 : ∃ x y a b c d : ℕ, 1048 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 1, 0, 1, 0, by norm_num⟩
private theorem exists_1049 : ∃ x y a b c d : ℕ, 1049 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1050 : ∃ x y a b c d : ℕ, 1050 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1051 : ∃ x y a b c d : ℕ, 1051 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 5, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1052 : ∃ x y a b c d : ℕ, 1052 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 9, 0, 1, 0, 0, by norm_num⟩
private theorem exists_1053 : ∃ x y a b c d : ℕ, 1053 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 1, 1, 0, by norm_num⟩
private theorem exists_1054 : ∃ x y a b c d : ℕ, 1054 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 2, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1055 : ∃ x y a b c d : ℕ, 1055 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 18, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1056 : ∃ x y a b c d : ℕ, 1056 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 2, 0, 2, 0, by norm_num⟩
private theorem exists_1057 : ∃ x y a b c d : ℕ, 1057 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1058 : ∃ x y a b c d : ℕ, 1058 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 18, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1059 : ∃ x y a b c d : ℕ, 1059 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 3, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1060 : ∃ x y a b c d : ℕ, 1060 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨23, 23, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1061 : ∃ x y a b c d : ℕ, 1061 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1062 : ∃ x y a b c d : ℕ, 1062 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 6, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1063 : ∃ x y a b c d : ℕ, 1063 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 10, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1064 : ∃ x y a b c d : ℕ, 1064 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 1, 0, 2, 0, by norm_num⟩
private theorem exists_1065 : ∃ x y a b c d : ℕ, 1065 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 6, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1066 : ∃ x y a b c d : ℕ, 1066 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1067 : ∃ x y a b c d : ℕ, 1067 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨21, 0, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1068 : ∃ x y a b c d : ℕ, 1068 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨29, 15, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1069 : ∃ x y a b c d : ℕ, 1069 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨22, 22, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1070 : ∃ x y a b c d : ℕ, 1070 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1071 : ∃ x y a b c d : ℕ, 1071 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 13, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1072 : ∃ x y a b c d : ℕ, 1072 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨22, 22, 1, 0, 1, 1, by norm_num⟩
private theorem exists_1073 : ∃ x y a b c d : ℕ, 1073 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 6, 0, 1, 1, 0, by norm_num⟩
private theorem exists_1074 : ∃ x y a b c d : ℕ, 1074 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 13, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1075 : ∃ x y a b c d : ℕ, 1075 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 7, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1076 : ∃ x y a b c d : ℕ, 1076 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨21, 3, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1077 : ∃ x y a b c d : ℕ, 1077 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 20, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1078 : ∃ x y a b c d : ℕ, 1078 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨26, 20, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1079 : ∃ x y a b c d : ℕ, 1079 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 18, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1080 : ∃ x y a b c d : ℕ, 1080 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 20, 1, 0, 1, 1, by norm_num⟩
private theorem exists_1081 : ∃ x y a b c d : ℕ, 1081 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨26, 20, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1082 : ∃ x y a b c d : ℕ, 1082 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 9, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1083 : ∃ x y a b c d : ℕ, 1083 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨21, 4, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1084 : ∃ x y a b c d : ℕ, 1084 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 11, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1085 : ∃ x y a b c d : ℕ, 1085 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 20, 0, 1, 1, 1, by norm_num⟩
private theorem exists_1086 : ∃ x y a b c d : ℕ, 1086 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 6, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1087 : ∃ x y a b c d : ℕ, 1087 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 10, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1088 : ∃ x y a b c d : ℕ, 1088 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨28, 12, 2, 1, 2, 0, by norm_num⟩
private theorem exists_1089 : ∃ x y a b c d : ℕ, 1089 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 0, 3, 0, by norm_num⟩
private theorem exists_1090 : ∃ x y a b c d : ℕ, 1090 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 8, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1091 : ∃ x y a b c d : ℕ, 1091 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 0, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1092 : ∃ x y a b c d : ℕ, 1092 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 1, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1093 : ∃ x y a b c d : ℕ, 1093 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 8, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1094 : ∃ x y a b c d : ℕ, 1094 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨18, 12, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1095 : ∃ x y a b c d : ℕ, 1095 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 2, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1096 : ∃ x y a b c d : ℕ, 1096 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 8, 1, 0, 1, 0, by norm_num⟩
private theorem exists_1097 : ∃ x y a b c d : ℕ, 1097 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨6, 6, 0, 0, 5, 0, by norm_num⟩
private theorem exists_1098 : ∃ x y a b c d : ℕ, 1098 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 14, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1099 : ∃ x y a b c d : ℕ, 1099 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨29, 16, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1100 : ∃ x y a b c d : ℕ, 1100 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 3, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1101 : ∃ x y a b c d : ℕ, 1101 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 14, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1102 : ∃ x y a b c d : ℕ, 1102 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨26, 20, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1103 : ∃ x y a b c d : ℕ, 1103 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨21, 6, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1104 : ∃ x y a b c d : ℕ, 1104 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 14, 1, 0, 1, 0, by norm_num⟩
private theorem exists_1105 : ∃ x y a b c d : ℕ, 1105 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 8, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1106 : ∃ x y a b c d : ℕ, 1106 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 0, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1107 : ∃ x y a b c d : ℕ, 1107 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 4, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1108 : ∃ x y a b c d : ℕ, 1108 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 11, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1109 : ∃ x y a b c d : ℕ, 1109 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 0, 3, 0, by norm_num⟩
private theorem exists_1110 : ∃ x y a b c d : ℕ, 1110 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨28, 18, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1111 : ∃ x y a b c d : ℕ, 1111 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨25, 22, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1112 : ∃ x y a b c d : ℕ, 1112 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 1, 0, 3, 0, by norm_num⟩
private theorem exists_1113 : ∃ x y a b c d : ℕ, 1113 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨28, 18, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1114 : ∃ x y a b c d : ℕ, 1114 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 8, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1115 : ∃ x y a b c d : ℕ, 1115 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 0, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1116 : ∃ x y a b c d : ℕ, 1116 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 5, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1117 : ∃ x y a b c d : ℕ, 1117 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 1, 3, 0, by norm_num⟩
private theorem exists_1118 : ∃ x y a b c d : ℕ, 1118 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 21, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1119 : ∃ x y a b c d : ℕ, 1119 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨26, 21, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1120 : ∃ x y a b c d : ℕ, 1120 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 8, 2, 0, 2, 0, by norm_num⟩
private theorem exists_1121 : ∃ x y a b c d : ℕ, 1121 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨24, 12, 0, 0, 2, 1, by norm_num⟩
private theorem exists_1122 : ∃ x y a b c d : ℕ, 1122 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 14, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1123 : ∃ x y a b c d : ℕ, 1123 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨29, 16, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1124 : ∃ x y a b c d : ℕ, 1124 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 3, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1125 : ∃ x y a b c d : ℕ, 1125 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1126 : ∃ x y a b c d : ℕ, 1126 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 10, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1127 : ∃ x y a b c d : ℕ, 1127 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 6, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1128 : ∃ x y a b c d : ℕ, 1128 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 1, 0, 1, 1, by norm_num⟩
private theorem exists_1129 : ∃ x y a b c d : ℕ, 1129 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 10, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1130 : ∃ x y a b c d : ℕ, 1130 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 6, 0, 0, 1, 0, by norm_num⟩
private theorem exists_1131 : ∃ x y a b c d : ℕ, 1131 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 20, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1132 : ∃ x y a b c d : ℕ, 1132 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨31, 13, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1133 : ∃ x y a b c d : ℕ, 1133 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 0, 0, 1, 1, 1, by norm_num⟩
private theorem exists_1134 : ∃ x y a b c d : ℕ, 1134 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨28, 18, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1135 : ∃ x y a b c d : ℕ, 1135 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨25, 22, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1136 : ∃ x y a b c d : ℕ, 1136 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 14, 1, 1, 1, 0, by norm_num⟩
private theorem exists_1137 : ∃ x y a b c d : ℕ, 1137 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 10, 0, 1, 1, 0, by norm_num⟩
private theorem exists_1138 : ∃ x y a b c d : ℕ, 1138 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨16, 16, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1139 : ∃ x y a b c d : ℕ, 1139 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨27, 3, 0, 0, 2, 1, by norm_num⟩
private theorem exists_1140 : ∃ x y a b c d : ℕ, 1140 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 7, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1141 : ∃ x y a b c d : ℕ, 1141 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1142 : ∃ x y a b c d : ℕ, 1142 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨33, 6, 0, 0, 2, 0, by norm_num⟩
private theorem exists_1143 : ∃ x y a b c d : ℕ, 1143 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨26, 21, 0, 0, 0, 1, by norm_num⟩
private theorem exists_1144 : ∃ x y a b c d : ℕ, 1144 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 1, 0, 1, 1, by norm_num⟩
private theorem exists_1145 : ∃ x y a b c d : ℕ, 1145 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨30, 12, 0, 0, 1, 1, by norm_num⟩
private theorem exists_1146 : ∃ x y a b c d : ℕ, 1146 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨22, 6, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1147 : ∃ x y a b c d : ℕ, 1147 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 11, 0, 0, 0, 0, by norm_num⟩
private theorem exists_1148 : ∃ x y a b c d : ℕ, 1148 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨21, 9, 0, 0, 0, 2, by norm_num⟩
private theorem exists_1149 : ∃ x y a b c d : ℕ, 1149 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 4, 0, 1, 1, 1, by norm_num⟩
private theorem exists_1150 : ∃ x y a b c d : ℕ, 1150 = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 :=
  ⟨32, 10, 0, 0, 0, 1, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
    ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_mo_334474_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_mo_334474_R1_H2_R1
