import OMAReductions.R_oeis_a005385_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 has a safe prime strictly between n and 2n.
  The leftover is the same claim for every n > 1150.
-/

open OMA.S_oeis_a005385

namespace OMA.R_oeis_a005385_R1_H2_R1

private theorem exists_1001 :
    ∃ p : ℕ, 1001 < p ∧ p < 2 * 1001 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1002 :
    ∃ p : ℕ, 1002 < p ∧ p < 2 * 1002 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1003 :
    ∃ p : ℕ, 1003 < p ∧ p < 2 * 1003 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1004 :
    ∃ p : ℕ, 1004 < p ∧ p < 2 * 1004 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1005 :
    ∃ p : ℕ, 1005 < p ∧ p < 2 * 1005 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1006 :
    ∃ p : ℕ, 1006 < p ∧ p < 2 * 1006 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1007 :
    ∃ p : ℕ, 1007 < p ∧ p < 2 * 1007 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1008 :
    ∃ p : ℕ, 1008 < p ∧ p < 2 * 1008 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1009 :
    ∃ p : ℕ, 1009 < p ∧ p < 2 * 1009 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1010 :
    ∃ p : ℕ, 1010 < p ∧ p < 2 * 1010 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1011 :
    ∃ p : ℕ, 1011 < p ∧ p < 2 * 1011 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1012 :
    ∃ p : ℕ, 1012 < p ∧ p < 2 * 1012 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1013 :
    ∃ p : ℕ, 1013 < p ∧ p < 2 * 1013 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1014 :
    ∃ p : ℕ, 1014 < p ∧ p < 2 * 1014 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1015 :
    ∃ p : ℕ, 1015 < p ∧ p < 2 * 1015 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1016 :
    ∃ p : ℕ, 1016 < p ∧ p < 2 * 1016 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1017 :
    ∃ p : ℕ, 1017 < p ∧ p < 2 * 1017 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1018 :
    ∃ p : ℕ, 1018 < p ∧ p < 2 * 1018 ∧ IsSafePrime p := by
  refine ⟨1019, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1019 :
    ∃ p : ℕ, 1019 < p ∧ p < 2 * 1019 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1020 :
    ∃ p : ℕ, 1020 < p ∧ p < 2 * 1020 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1021 :
    ∃ p : ℕ, 1021 < p ∧ p < 2 * 1021 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1022 :
    ∃ p : ℕ, 1022 < p ∧ p < 2 * 1022 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1023 :
    ∃ p : ℕ, 1023 < p ∧ p < 2 * 1023 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1024 :
    ∃ p : ℕ, 1024 < p ∧ p < 2 * 1024 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1025 :
    ∃ p : ℕ, 1025 < p ∧ p < 2 * 1025 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1026 :
    ∃ p : ℕ, 1026 < p ∧ p < 2 * 1026 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1027 :
    ∃ p : ℕ, 1027 < p ∧ p < 2 * 1027 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1028 :
    ∃ p : ℕ, 1028 < p ∧ p < 2 * 1028 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1029 :
    ∃ p : ℕ, 1029 < p ∧ p < 2 * 1029 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1030 :
    ∃ p : ℕ, 1030 < p ∧ p < 2 * 1030 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1031 :
    ∃ p : ℕ, 1031 < p ∧ p < 2 * 1031 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1032 :
    ∃ p : ℕ, 1032 < p ∧ p < 2 * 1032 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1033 :
    ∃ p : ℕ, 1033 < p ∧ p < 2 * 1033 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1034 :
    ∃ p : ℕ, 1034 < p ∧ p < 2 * 1034 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1035 :
    ∃ p : ℕ, 1035 < p ∧ p < 2 * 1035 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1036 :
    ∃ p : ℕ, 1036 < p ∧ p < 2 * 1036 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1037 :
    ∃ p : ℕ, 1037 < p ∧ p < 2 * 1037 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1038 :
    ∃ p : ℕ, 1038 < p ∧ p < 2 * 1038 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1039 :
    ∃ p : ℕ, 1039 < p ∧ p < 2 * 1039 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1040 :
    ∃ p : ℕ, 1040 < p ∧ p < 2 * 1040 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1041 :
    ∃ p : ℕ, 1041 < p ∧ p < 2 * 1041 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1042 :
    ∃ p : ℕ, 1042 < p ∧ p < 2 * 1042 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1043 :
    ∃ p : ℕ, 1043 < p ∧ p < 2 * 1043 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1044 :
    ∃ p : ℕ, 1044 < p ∧ p < 2 * 1044 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1045 :
    ∃ p : ℕ, 1045 < p ∧ p < 2 * 1045 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1046 :
    ∃ p : ℕ, 1046 < p ∧ p < 2 * 1046 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1047 :
    ∃ p : ℕ, 1047 < p ∧ p < 2 * 1047 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1048 :
    ∃ p : ℕ, 1048 < p ∧ p < 2 * 1048 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1049 :
    ∃ p : ℕ, 1049 < p ∧ p < 2 * 1049 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1050 :
    ∃ p : ℕ, 1050 < p ∧ p < 2 * 1050 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1051 :
    ∃ p : ℕ, 1051 < p ∧ p < 2 * 1051 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1052 :
    ∃ p : ℕ, 1052 < p ∧ p < 2 * 1052 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1053 :
    ∃ p : ℕ, 1053 < p ∧ p < 2 * 1053 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1054 :
    ∃ p : ℕ, 1054 < p ∧ p < 2 * 1054 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1055 :
    ∃ p : ℕ, 1055 < p ∧ p < 2 * 1055 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1056 :
    ∃ p : ℕ, 1056 < p ∧ p < 2 * 1056 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1057 :
    ∃ p : ℕ, 1057 < p ∧ p < 2 * 1057 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1058 :
    ∃ p : ℕ, 1058 < p ∧ p < 2 * 1058 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1059 :
    ∃ p : ℕ, 1059 < p ∧ p < 2 * 1059 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1060 :
    ∃ p : ℕ, 1060 < p ∧ p < 2 * 1060 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1061 :
    ∃ p : ℕ, 1061 < p ∧ p < 2 * 1061 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1062 :
    ∃ p : ℕ, 1062 < p ∧ p < 2 * 1062 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1063 :
    ∃ p : ℕ, 1063 < p ∧ p < 2 * 1063 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1064 :
    ∃ p : ℕ, 1064 < p ∧ p < 2 * 1064 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1065 :
    ∃ p : ℕ, 1065 < p ∧ p < 2 * 1065 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1066 :
    ∃ p : ℕ, 1066 < p ∧ p < 2 * 1066 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1067 :
    ∃ p : ℕ, 1067 < p ∧ p < 2 * 1067 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1068 :
    ∃ p : ℕ, 1068 < p ∧ p < 2 * 1068 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1069 :
    ∃ p : ℕ, 1069 < p ∧ p < 2 * 1069 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1070 :
    ∃ p : ℕ, 1070 < p ∧ p < 2 * 1070 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1071 :
    ∃ p : ℕ, 1071 < p ∧ p < 2 * 1071 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1072 :
    ∃ p : ℕ, 1072 < p ∧ p < 2 * 1072 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1073 :
    ∃ p : ℕ, 1073 < p ∧ p < 2 * 1073 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1074 :
    ∃ p : ℕ, 1074 < p ∧ p < 2 * 1074 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1075 :
    ∃ p : ℕ, 1075 < p ∧ p < 2 * 1075 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1076 :
    ∃ p : ℕ, 1076 < p ∧ p < 2 * 1076 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1077 :
    ∃ p : ℕ, 1077 < p ∧ p < 2 * 1077 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1078 :
    ∃ p : ℕ, 1078 < p ∧ p < 2 * 1078 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1079 :
    ∃ p : ℕ, 1079 < p ∧ p < 2 * 1079 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1080 :
    ∃ p : ℕ, 1080 < p ∧ p < 2 * 1080 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1081 :
    ∃ p : ℕ, 1081 < p ∧ p < 2 * 1081 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1082 :
    ∃ p : ℕ, 1082 < p ∧ p < 2 * 1082 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1083 :
    ∃ p : ℕ, 1083 < p ∧ p < 2 * 1083 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1084 :
    ∃ p : ℕ, 1084 < p ∧ p < 2 * 1084 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1085 :
    ∃ p : ℕ, 1085 < p ∧ p < 2 * 1085 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1086 :
    ∃ p : ℕ, 1086 < p ∧ p < 2 * 1086 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1087 :
    ∃ p : ℕ, 1087 < p ∧ p < 2 * 1087 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1088 :
    ∃ p : ℕ, 1088 < p ∧ p < 2 * 1088 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1089 :
    ∃ p : ℕ, 1089 < p ∧ p < 2 * 1089 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1090 :
    ∃ p : ℕ, 1090 < p ∧ p < 2 * 1090 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1091 :
    ∃ p : ℕ, 1091 < p ∧ p < 2 * 1091 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1092 :
    ∃ p : ℕ, 1092 < p ∧ p < 2 * 1092 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1093 :
    ∃ p : ℕ, 1093 < p ∧ p < 2 * 1093 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1094 :
    ∃ p : ℕ, 1094 < p ∧ p < 2 * 1094 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1095 :
    ∃ p : ℕ, 1095 < p ∧ p < 2 * 1095 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1096 :
    ∃ p : ℕ, 1096 < p ∧ p < 2 * 1096 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1097 :
    ∃ p : ℕ, 1097 < p ∧ p < 2 * 1097 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1098 :
    ∃ p : ℕ, 1098 < p ∧ p < 2 * 1098 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1099 :
    ∃ p : ℕ, 1099 < p ∧ p < 2 * 1099 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1100 :
    ∃ p : ℕ, 1100 < p ∧ p < 2 * 1100 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1101 :
    ∃ p : ℕ, 1101 < p ∧ p < 2 * 1101 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1102 :
    ∃ p : ℕ, 1102 < p ∧ p < 2 * 1102 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1103 :
    ∃ p : ℕ, 1103 < p ∧ p < 2 * 1103 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1104 :
    ∃ p : ℕ, 1104 < p ∧ p < 2 * 1104 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1105 :
    ∃ p : ℕ, 1105 < p ∧ p < 2 * 1105 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1106 :
    ∃ p : ℕ, 1106 < p ∧ p < 2 * 1106 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1107 :
    ∃ p : ℕ, 1107 < p ∧ p < 2 * 1107 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1108 :
    ∃ p : ℕ, 1108 < p ∧ p < 2 * 1108 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1109 :
    ∃ p : ℕ, 1109 < p ∧ p < 2 * 1109 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1110 :
    ∃ p : ℕ, 1110 < p ∧ p < 2 * 1110 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1111 :
    ∃ p : ℕ, 1111 < p ∧ p < 2 * 1111 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1112 :
    ∃ p : ℕ, 1112 < p ∧ p < 2 * 1112 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1113 :
    ∃ p : ℕ, 1113 < p ∧ p < 2 * 1113 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1114 :
    ∃ p : ℕ, 1114 < p ∧ p < 2 * 1114 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1115 :
    ∃ p : ℕ, 1115 < p ∧ p < 2 * 1115 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1116 :
    ∃ p : ℕ, 1116 < p ∧ p < 2 * 1116 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1117 :
    ∃ p : ℕ, 1117 < p ∧ p < 2 * 1117 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1118 :
    ∃ p : ℕ, 1118 < p ∧ p < 2 * 1118 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1119 :
    ∃ p : ℕ, 1119 < p ∧ p < 2 * 1119 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1120 :
    ∃ p : ℕ, 1120 < p ∧ p < 2 * 1120 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1121 :
    ∃ p : ℕ, 1121 < p ∧ p < 2 * 1121 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1122 :
    ∃ p : ℕ, 1122 < p ∧ p < 2 * 1122 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1123 :
    ∃ p : ℕ, 1123 < p ∧ p < 2 * 1123 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1124 :
    ∃ p : ℕ, 1124 < p ∧ p < 2 * 1124 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1125 :
    ∃ p : ℕ, 1125 < p ∧ p < 2 * 1125 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1126 :
    ∃ p : ℕ, 1126 < p ∧ p < 2 * 1126 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1127 :
    ∃ p : ℕ, 1127 < p ∧ p < 2 * 1127 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1128 :
    ∃ p : ℕ, 1128 < p ∧ p < 2 * 1128 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1129 :
    ∃ p : ℕ, 1129 < p ∧ p < 2 * 1129 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1130 :
    ∃ p : ℕ, 1130 < p ∧ p < 2 * 1130 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1131 :
    ∃ p : ℕ, 1131 < p ∧ p < 2 * 1131 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1132 :
    ∃ p : ℕ, 1132 < p ∧ p < 2 * 1132 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1133 :
    ∃ p : ℕ, 1133 < p ∧ p < 2 * 1133 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1134 :
    ∃ p : ℕ, 1134 < p ∧ p < 2 * 1134 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1135 :
    ∃ p : ℕ, 1135 < p ∧ p < 2 * 1135 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1136 :
    ∃ p : ℕ, 1136 < p ∧ p < 2 * 1136 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1137 :
    ∃ p : ℕ, 1137 < p ∧ p < 2 * 1137 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1138 :
    ∃ p : ℕ, 1138 < p ∧ p < 2 * 1138 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1139 :
    ∃ p : ℕ, 1139 < p ∧ p < 2 * 1139 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1140 :
    ∃ p : ℕ, 1140 < p ∧ p < 2 * 1140 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1141 :
    ∃ p : ℕ, 1141 < p ∧ p < 2 * 1141 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1142 :
    ∃ p : ℕ, 1142 < p ∧ p < 2 * 1142 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1143 :
    ∃ p : ℕ, 1143 < p ∧ p < 2 * 1143 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1144 :
    ∃ p : ℕ, 1144 < p ∧ p < 2 * 1144 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1145 :
    ∃ p : ℕ, 1145 < p ∧ p < 2 * 1145 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1146 :
    ∃ p : ℕ, 1146 < p ∧ p < 2 * 1146 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1147 :
    ∃ p : ℕ, 1147 < p ∧ p < 2 * 1147 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1148 :
    ∃ p : ℕ, 1148 < p ∧ p < 2 * 1148 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1149 :
    ∃ p : ℕ, 1149 < p ∧ p < 2 * 1149 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩
private theorem exists_1150 :
    ∃ p : ℕ, 1150 < p ∧ p < 2 * 1150 ∧ IsSafePrime p := by
  refine ⟨1187, by decide, by decide, ?_⟩
  unfold IsSafePrime
  exact ⟨by norm_num, by norm_num⟩

private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 →
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n →
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a005385_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a005385_R1_H2_R1
