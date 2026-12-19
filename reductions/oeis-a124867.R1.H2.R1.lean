import OMAReductions.R_oeis_a124867_R1
import Mathlib

/-
  Every n with 1017 < n ≤ 1167 is the sum of three distinct primes.
  The leftover is the same claim for every n > 1167.
-/

namespace OMA.R_oeis_a124867_R1_H2_R1

private theorem exists_1018 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1018 := by
  refine ⟨2, 3, 1013, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1019 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1019 := by
  refine ⟨3, 7, 1009, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1020 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1020 := by
  refine ⟨2, 5, 1013, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1021 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1021 := by
  refine ⟨3, 5, 1013, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1022 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1022 := by
  refine ⟨2, 7, 1013, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1023 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1023 := by
  refine ⟨3, 7, 1013, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1024 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1024 := by
  refine ⟨2, 3, 1019, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1025 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1025 := by
  refine ⟨3, 13, 1009, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1026 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1026 := by
  refine ⟨2, 3, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1027 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1027 := by
  refine ⟨3, 5, 1019, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1028 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1028 := by
  refine ⟨2, 5, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1029 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1029 := by
  refine ⟨3, 5, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1030 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1030 := by
  refine ⟨2, 7, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1031 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1031 := by
  refine ⟨3, 7, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1032 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1032 := by
  refine ⟨2, 11, 1019, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1033 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1033 := by
  refine ⟨3, 11, 1019, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1034 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1034 := by
  refine ⟨2, 11, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1035 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1035 := by
  refine ⟨3, 11, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1036 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1036 := by
  refine ⟨2, 3, 1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1037 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1037 := by
  refine ⟨3, 13, 1021, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1038 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1038 := by
  refine ⟨2, 3, 1033, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1039 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1039 := by
  refine ⟨3, 5, 1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1040 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1040 := by
  refine ⟨2, 5, 1033, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1041 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1041 := by
  refine ⟨3, 5, 1033, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1042 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1042 := by
  refine ⟨2, 7, 1033, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1043 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1043 := by
  refine ⟨3, 7, 1033, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1044 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1044 := by
  refine ⟨2, 3, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1045 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1045 := by
  refine ⟨3, 11, 1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1046 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1046 := by
  refine ⟨2, 5, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1047 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1047 := by
  refine ⟨3, 5, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1048 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1048 := by
  refine ⟨2, 7, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1049 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1049 := by
  refine ⟨3, 7, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1050 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1050 := by
  refine ⟨2, 17, 1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1051 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1051 := by
  refine ⟨3, 17, 1031, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1052 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1052 := by
  refine ⟨2, 11, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1053 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1053 := by
  refine ⟨3, 11, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1054 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1054 := by
  refine ⟨2, 3, 1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1055 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1055 := by
  refine ⟨3, 13, 1039, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1056 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1056 := by
  refine ⟨2, 3, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1057 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1057 := by
  refine ⟨3, 5, 1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1058 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1058 := by
  refine ⟨2, 5, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1059 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1059 := by
  refine ⟨3, 5, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1060 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1060 := by
  refine ⟨2, 7, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1061 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1061 := by
  refine ⟨3, 7, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1062 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1062 := by
  refine ⟨2, 11, 1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1063 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1063 := by
  refine ⟨3, 11, 1049, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1064 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1064 := by
  refine ⟨2, 11, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1065 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1065 := by
  refine ⟨3, 11, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1066 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1066 := by
  refine ⟨2, 3, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1067 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1067 := by
  refine ⟨3, 13, 1051, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1068 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1068 := by
  refine ⟨2, 3, 1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1069 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1069 := by
  refine ⟨3, 5, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1070 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1070 := by
  refine ⟨2, 5, 1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1071 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1071 := by
  refine ⟨3, 5, 1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1072 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1072 := by
  refine ⟨2, 7, 1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1073 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1073 := by
  refine ⟨3, 7, 1063, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1074 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1074 := by
  refine ⟨2, 3, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1075 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1075 := by
  refine ⟨3, 11, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1076 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1076 := by
  refine ⟨2, 5, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1077 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1077 := by
  refine ⟨3, 5, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1078 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1078 := by
  refine ⟨2, 7, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1079 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1079 := by
  refine ⟨3, 7, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1080 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1080 := by
  refine ⟨2, 17, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1081 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1081 := by
  refine ⟨3, 17, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1082 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1082 := by
  refine ⟨2, 11, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1083 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1083 := by
  refine ⟨3, 11, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1084 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1084 := by
  refine ⟨2, 13, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1085 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1085 := by
  refine ⟨3, 13, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1086 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1086 := by
  refine ⟨2, 23, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1087 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1087 := by
  refine ⟨3, 23, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1088 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1088 := by
  refine ⟨2, 17, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1089 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1089 := by
  refine ⟨3, 17, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1090 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1090 := by
  refine ⟨2, 19, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1091 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1091 := by
  refine ⟨3, 19, 1069, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1092 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1092 := by
  refine ⟨2, 3, 1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1093 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1093 := by
  refine ⟨3, 29, 1061, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1094 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1094 := by
  refine ⟨2, 5, 1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1095 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1095 := by
  refine ⟨3, 5, 1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1096 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1096 := by
  refine ⟨2, 3, 1091, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1097 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1097 := by
  refine ⟨3, 7, 1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1098 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1098 := by
  refine ⟨2, 3, 1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1099 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1099 := by
  refine ⟨3, 5, 1091, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1100 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1100 := by
  refine ⟨2, 5, 1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1101 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1101 := by
  refine ⟨3, 5, 1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1102 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1102 := by
  refine ⟨2, 3, 1097, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1103 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1103 := by
  refine ⟨3, 7, 1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1104 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1104 := by
  refine ⟨2, 5, 1097, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1105 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1105 := by
  refine ⟨3, 5, 1097, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1106 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1106 := by
  refine ⟨2, 7, 1097, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1107 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1107 := by
  refine ⟨3, 7, 1097, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1108 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1108 := by
  refine ⟨2, 3, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1109 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1109 := by
  refine ⟨3, 13, 1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1110 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1110 := by
  refine ⟨2, 5, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1111 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1111 := by
  refine ⟨3, 5, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1112 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1112 := by
  refine ⟨2, 7, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1113 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1113 := by
  refine ⟨3, 7, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1114 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1114 := by
  refine ⟨2, 3, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1115 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1115 := by
  refine ⟨3, 19, 1093, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1116 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1116 := by
  refine ⟨2, 5, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1117 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1117 := by
  refine ⟨3, 5, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1118 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1118 := by
  refine ⟨2, 7, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1119 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1119 := by
  refine ⟨3, 7, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1120 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1120 := by
  refine ⟨2, 31, 1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1121 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1121 := by
  refine ⟨3, 31, 1087, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1122 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1122 := by
  refine ⟨2, 3, 1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1123 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1123 := by
  refine ⟨3, 11, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1124 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1124 := by
  refine ⟨2, 5, 1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1125 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1125 := by
  refine ⟨3, 5, 1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1126 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1126 := by
  refine ⟨2, 7, 1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1127 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1127 := by
  refine ⟨3, 7, 1117, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1128 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1128 := by
  refine ⟨2, 3, 1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1129 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1129 := by
  refine ⟨3, 17, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1130 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1130 := by
  refine ⟨2, 5, 1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1131 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1131 := by
  refine ⟨3, 5, 1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1132 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1132 := by
  refine ⟨2, 7, 1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1133 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1133 := by
  refine ⟨3, 7, 1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1134 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1134 := by
  refine ⟨2, 3, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1135 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1135 := by
  refine ⟨3, 23, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1136 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1136 := by
  refine ⟨2, 5, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1137 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1137 := by
  refine ⟨3, 5, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1138 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1138 := by
  refine ⟨2, 7, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1139 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1139 := by
  refine ⟨3, 7, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1140 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1140 := by
  refine ⟨2, 29, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1141 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1141 := by
  refine ⟨3, 29, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1142 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1142 := by
  refine ⟨2, 11, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1143 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1143 := by
  refine ⟨3, 11, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1144 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1144 := by
  refine ⟨2, 13, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1145 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1145 := by
  refine ⟨3, 13, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1146 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1146 := by
  refine ⟨2, 41, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1147 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1147 := by
  refine ⟨3, 41, 1103, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1148 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1148 := by
  refine ⟨2, 17, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1149 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1149 := by
  refine ⟨3, 17, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1150 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1150 := by
  refine ⟨2, 19, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1151 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1151 := by
  refine ⟨3, 19, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1152 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1152 := by
  refine ⟨2, 41, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1153 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1153 := by
  refine ⟨3, 41, 1109, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1154 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1154 := by
  refine ⟨2, 23, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1155 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1155 := by
  refine ⟨3, 23, 1129, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1156 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1156 := by
  refine ⟨2, 3, 1151, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1157 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1157 := by
  refine ⟨3, 31, 1123, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1158 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1158 := by
  refine ⟨2, 3, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1159 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1159 := by
  refine ⟨3, 5, 1151, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1160 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1160 := by
  refine ⟨2, 5, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1161 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1161 := by
  refine ⟨3, 5, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1162 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1162 := by
  refine ⟨2, 7, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1163 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1163 := by
  refine ⟨3, 7, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1164 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1164 := by
  refine ⟨2, 11, 1151, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1165 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1165 := by
  refine ⟨3, 11, 1151, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1166 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1166 := by
  refine ⟨2, 11, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩
private theorem exists_1167 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = 1167 := by
  refine ⟨3, 11, 1153, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem exists_block_1018_1037 (n : ℕ) (hlo : 1018 ≤ n) (hhi : n ≤ 1037) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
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
private theorem exists_block_1038_1057 (n : ℕ) (hlo : 1038 ≤ n) (hhi : n ≤ 1057) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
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
private theorem exists_block_1058_1077 (n : ℕ) (hlo : 1058 ≤ n) (hhi : n ≤ 1077) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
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
private theorem exists_block_1078_1097 (n : ℕ) (hlo : 1078 ≤ n) (hhi : n ≤ 1097) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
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
private theorem exists_block_1098_1117 (n : ℕ) (hlo : 1098 ≤ n) (hhi : n ≤ 1117) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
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
private theorem exists_block_1118_1137 (n : ℕ) (hlo : 1118 ≤ n) (hhi : n ≤ 1137) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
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
private theorem exists_block_1138_1157 (n : ℕ) (hlo : 1138 ≤ n) (hhi : n ≤ 1157) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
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
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
private theorem exists_block_1158_1167 (n : ℕ) (hlo : 1158 ≤ n) (hhi : n ≤ 1167) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167

private theorem exists_of_range (n : ℕ) (hn : 1017 < n) (hN : n ≤ 1167) (h17 : 17 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  have hlo : 1018 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1167 := hN
  rcases Nat.lt_or_ge n 1038 with hcut1038 | hcut1038
  · exact exists_block_1018_1037 n hlo (Nat.lt_succ_iff.mp hcut1038) h17
  rcases Nat.lt_or_ge n 1058 with hcut1058 | hcut1058
  · exact exists_block_1038_1057 n hcut1038 (Nat.lt_succ_iff.mp hcut1058) h17
  rcases Nat.lt_or_ge n 1078 with hcut1078 | hcut1078
  · exact exists_block_1058_1077 n hcut1058 (Nat.lt_succ_iff.mp hcut1078) h17
  rcases Nat.lt_or_ge n 1098 with hcut1098 | hcut1098
  · exact exists_block_1078_1097 n hcut1078 (Nat.lt_succ_iff.mp hcut1098) h17
  rcases Nat.lt_or_ge n 1118 with hcut1118 | hcut1118
  · exact exists_block_1098_1117 n hcut1098 (Nat.lt_succ_iff.mp hcut1118) h17
  rcases Nat.lt_or_ge n 1138 with hcut1138 | hcut1138
  · exact exists_block_1118_1137 n hcut1118 (Nat.lt_succ_iff.mp hcut1138) h17
  rcases Nat.lt_or_ge n 1158 with hcut1158 | hcut1158
  · exact exists_block_1138_1157 n hcut1138 (Nat.lt_succ_iff.mp hcut1158) h17
  exact exists_block_1158_1167 n hcut1158 hhi h17

def H1 : Prop :=
  ∀ n : ℕ, 17 < n → 1017 < n → n ≤ 1167 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 17 < n → 1167 < n →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n h17 hn hN
  exact exists_of_range n hn hN h17

theorem main : H1 → H2 → OMA.R_oeis_a124867_R1.H2 := by
  intro h1 h2 n h17 hn
  rcases Nat.lt_or_ge 1167 n with h | h
  · exact h2 n h17 h
  · exact h1 n h17 hn h

end OMA.R_oeis_a124867_R1_H2_R1
