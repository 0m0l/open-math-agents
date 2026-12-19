import OMAReductions.R_oeis_a220272_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 is x^2 + y with x, y positive and 2xy - 1 prime.
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a220272_R1_H2_R1

private theorem exists_1001 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1001 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1000, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1002 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1002 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 977, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1003 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1003 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1002, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1004 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1004 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨12, 860, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1005 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1005 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1001, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1006 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1006 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1002, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1007 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1007 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1006, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1008 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1008 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 983, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1009 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1009 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1005, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1010 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1010 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1009, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1011 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1011 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1007, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1012 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1012 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨15, 787, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1013 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1013 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨13, 844, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1014 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1014 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1005, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1015 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1015 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1014, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1016 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1016 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1015, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1017 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1017 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1013, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1018 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1018 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1009, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1019 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1019 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨9, 938, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1020 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1020 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 995, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1021 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1021 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1020, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1022 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1022 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 986, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1023 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1023 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨11, 902, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1024 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1024 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1020, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1025 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1025 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 989, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1026 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1026 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1017, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1027 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1027 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1023, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1028 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1028 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1027, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1029 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1029 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1025, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1030 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1030 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1014, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1031 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1031 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1022, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1032 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1032 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1028, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1033 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1033 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1032, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1034 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1034 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 985, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1035 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1035 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1010, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1036 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1036 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1035, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1037 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1037 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1021, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1038 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1038 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1029, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1039 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1039 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1035, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1040 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1040 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1024, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1041 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1041 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1016, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1042 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1042 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1041, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1043 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1043 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1042, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1044 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1044 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1040, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1045 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1045 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1044, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1046 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1046 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1045, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1047 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1047 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨8, 983, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1048 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1048 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1012, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1049 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1049 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1033, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1050 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1050 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨14, 854, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1051 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1051 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1050, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1052 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1052 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1043, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1053 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1053 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1044, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1054 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1054 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1045, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1055 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1055 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1039, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1056 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1056 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1020, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1057 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1057 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1056, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1058 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1058 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1057, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1059 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1059 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1055, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1060 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1060 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 1011, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1061 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1061 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1052, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1062 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1062 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1058, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1063 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1063 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1054, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1064 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1064 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1055, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1065 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1065 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1061, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1066 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1066 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1065, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1067 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1067 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1066, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1068 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1068 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1059, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1069 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1069 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1065, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1070 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1070 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1069, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1071 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1071 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1046, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1072 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1072 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1071, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1073 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1073 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1072, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1074 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1074 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1065, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1075 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1075 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1071, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1076 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1076 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1040, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1077 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1077 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1041, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1078 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1078 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1077, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1079 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1079 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 1030, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1080 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1080 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1044, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1081 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1081 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1056, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1082 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1082 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1081, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1083 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1083 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨11, 962, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1084 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1084 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1075, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1085 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1085 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 1036, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1086 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1086 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1082, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1087 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1087 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1051, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1088 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1088 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1079, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1089 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1089 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1085, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1090 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1090 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1054, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1091 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1091 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1090, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1092 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1092 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1056, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1093 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1093 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨11, 972, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1094 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1094 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1078, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1095 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1095 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1091, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1096 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1096 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1087, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1097 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1097 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1081, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1098 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1098 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1073, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1099 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1099 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1083, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1100 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1100 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 1051, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1101 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1101 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1092, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1102 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1102 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1098, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1103 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1103 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1102, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1104 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1104 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1095, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1105 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1105 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1104, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1106 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1106 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1097, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1107 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1107 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨15, 882, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1108 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1108 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1107, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1109 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1109 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1100, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1110 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1110 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1106, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1111 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1111 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1086, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1112 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1112 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1111, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1113 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1113 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1077, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1114 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1114 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨4, 1098, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1115 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1115 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 1066, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1116 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1116 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1112, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1117 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1117 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1113, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1118 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1118 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1109, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1119 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1119 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1110, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1120 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1120 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1119, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1121 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1121 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1120, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1122 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1122 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨8, 1058, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1123 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1123 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1122, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1124 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1124 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1115, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1125 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1125 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1121, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1126 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1126 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1117, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1127 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1127 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1126, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1128 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1128 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1092, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1129 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1129 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1120, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1130 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1130 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1094, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1131 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1131 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1127, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1132 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1132 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1123, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1133 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1133 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨6, 1097, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1134 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1134 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1130, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1135 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1135 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1134, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1136 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1136 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1135, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1137 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1137 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1112, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1138 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1138 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1137, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1139 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1139 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1130, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1140 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1140 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1115, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1141 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1141 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1137, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1142 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1142 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1141, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1143 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1143 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1134, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1144 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1144 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨7, 1095, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1145 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1145 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1144, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1146 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1146 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨2, 1142, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1147 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1147 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨3, 1138, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1148 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1148 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1147, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1149 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1149 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨5, 1124, by decide, by decide, by decide, by norm_num⟩
private theorem exists_1150 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1150 = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  refine ⟨1, 1149, by decide, by decide, by decide, by norm_num⟩

private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  have hlo : 1001 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1150 := hN
  rcases Nat.lt_or_ge n 1021 with hcut1021 | hcut1021
  · exact exists_block_1001_1020 n hlo (Nat.lt_succ_iff.mp hcut1021)
  rcases Nat.lt_or_ge n 1041 with hcut1041 | hcut1041
  · exact exists_block_1021_1040 n hcut1021 (Nat.lt_succ_iff.mp hcut1041)
  rcases Nat.lt_or_ge n 1061 with hcut1061 | hcut1061
  · exact exists_block_1041_1060 n hcut1041 (Nat.lt_succ_iff.mp hcut1061)
  rcases Nat.lt_or_ge n 1081 with hcut1081 | hcut1081
  · exact exists_block_1061_1080 n hcut1061 (Nat.lt_succ_iff.mp hcut1081)
  rcases Nat.lt_or_ge n 1101 with hcut1101 | hcut1101
  · exact exists_block_1081_1100 n hcut1081 (Nat.lt_succ_iff.mp hcut1101)
  rcases Nat.lt_or_ge n 1121 with hcut1121 | hcut1121
  · exact exists_block_1101_1120 n hcut1101 (Nat.lt_succ_iff.mp hcut1121)
  rcases Nat.lt_or_ge n 1141 with hcut1141 | hcut1141
  · exact exists_block_1121_1140 n hcut1121 (Nat.lt_succ_iff.mp hcut1141)
  exact exists_block_1141_1150 n hcut1141 hhi

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a220272_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a220272_R1_H2_R1
