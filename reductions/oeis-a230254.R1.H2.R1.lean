import OMAReductions.R_oeis_a230254_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 is p + q with p prime, (p+1)q even, and
  (p+1)q/2 + 1 prime. The leftover is the same claim for every n > 1150.
-/

namespace OMA.R_oeis_a230254_R1_H2_R1

private theorem exists_1001 :
    ∃ p q : ℕ, p + q = 1001 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 998, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1002 :
    ∃ p q : ℕ, p + q = 1002 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 999, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1003 :
    ∃ p q : ℕ, p + q = 1003 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 992, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1004 :
    ∃ p q : ℕ, p + q = 1004 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1001, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1005 :
    ∃ p q : ℕ, p + q = 1005 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1000, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1006 :
    ∃ p q : ℕ, p + q = 1006 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 987, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1007 :
    ∃ p q : ℕ, p + q = 1007 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1000, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1008 :
    ∃ p q : ℕ, p + q = 1008 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1005, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1009 :
    ∃ p q : ℕ, p + q = 1009 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨17, 992, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1010 :
    ∃ p q : ℕ, p + q = 1010 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1003, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1011 :
    ∃ p q : ℕ, p + q = 1011 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1008, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1012 :
    ∃ p q : ℕ, p + q = 1012 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1005, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1013 :
    ∃ p q : ℕ, p + q = 1013 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨13, 1000, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1014 :
    ∃ p q : ℕ, p + q = 1014 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨47, 967, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1015 :
    ∃ p q : ℕ, p + q = 1015 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨37, 978, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1016 :
    ∃ p q : ℕ, p + q = 1016 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1013, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1017 :
    ∃ p q : ℕ, p + q = 1017 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1014, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1018 :
    ∃ p q : ℕ, p + q = 1018 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1007, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1019 :
    ∃ p q : ℕ, p + q = 1019 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1012, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1020 :
    ∃ p q : ℕ, p + q = 1020 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨227, 793, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1021 :
    ∃ p q : ℕ, p + q = 1021 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1016, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1022 :
    ∃ p q : ℕ, p + q = 1022 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1020, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1023 :
    ∃ p q : ℕ, p + q = 1023 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1012, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1024 :
    ∃ p q : ℕ, p + q = 1024 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1013, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1025 :
    ∃ p q : ℕ, p + q = 1025 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1020, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1026 :
    ∃ p q : ℕ, p + q = 1026 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1015, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1027 :
    ∃ p q : ℕ, p + q = 1027 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1022, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1028 :
    ∃ p q : ℕ, p + q = 1028 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1009, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1029 :
    ∃ p q : ℕ, p + q = 1029 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1026, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1030 :
    ∃ p q : ℕ, p + q = 1030 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1028, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1031 :
    ∃ p q : ℕ, p + q = 1031 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1026, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1032 :
    ∃ p q : ℕ, p + q = 1032 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨23, 1009, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1033 :
    ∃ p q : ℕ, p + q = 1033 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1022, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1034 :
    ∃ p q : ℕ, p + q = 1034 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1032, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1035 :
    ∃ p q : ℕ, p + q = 1035 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨29, 1006, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1036 :
    ∃ p q : ℕ, p + q = 1036 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1025, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1037 :
    ∃ p q : ℕ, p + q = 1037 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1034, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1038 :
    ∃ p q : ℕ, p + q = 1038 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1027, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1039 :
    ∃ p q : ℕ, p + q = 1039 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1032, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1040 :
    ∃ p q : ℕ, p + q = 1040 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1033, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1041 :
    ∃ p q : ℕ, p + q = 1041 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1036, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1042 :
    ∃ p q : ℕ, p + q = 1042 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨67, 975, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1043 :
    ∃ p q : ℕ, p + q = 1043 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1040, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1044 :
    ∃ p q : ℕ, p + q = 1044 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1041, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1045 :
    ∃ p q : ℕ, p + q = 1045 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1040, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1046 :
    ∃ p q : ℕ, p + q = 1046 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1044, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1047 :
    ∃ p q : ℕ, p + q = 1047 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1044, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1048 :
    ∃ p q : ℕ, p + q = 1048 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨23, 1025, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1049 :
    ∃ p q : ℕ, p + q = 1049 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1038, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1050 :
    ∃ p q : ℕ, p + q = 1050 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨107, 943, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1051 :
    ∃ p q : ℕ, p + q = 1051 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1044, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1052 :
    ∃ p q : ℕ, p + q = 1052 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1049, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1053 :
    ∃ p q : ℕ, p + q = 1053 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨29, 1024, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1054 :
    ∃ p q : ℕ, p + q = 1054 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1052, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1055 :
    ∃ p q : ℕ, p + q = 1055 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨17, 1038, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1056 :
    ∃ p q : ℕ, p + q = 1056 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1045, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1057 :
    ∃ p q : ℕ, p + q = 1057 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1050, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1058 :
    ∃ p q : ℕ, p + q = 1058 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1055, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1059 :
    ∃ p q : ℕ, p + q = 1059 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1056, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1060 :
    ∃ p q : ℕ, p + q = 1060 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨79, 981, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1061 :
    ∃ p q : ℕ, p + q = 1061 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1056, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1062 :
    ∃ p q : ℕ, p + q = 1062 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨59, 1003, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1063 :
    ∃ p q : ℕ, p + q = 1063 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨13, 1050, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1064 :
    ∃ p q : ℕ, p + q = 1064 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1057, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1065 :
    ∃ p q : ℕ, p + q = 1065 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1060, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1066 :
    ∃ p q : ℕ, p + q = 1066 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1064, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1067 :
    ∃ p q : ℕ, p + q = 1067 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1064, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1068 :
    ∃ p q : ℕ, p + q = 1068 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1065, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1069 :
    ∃ p q : ℕ, p + q = 1069 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨13, 1056, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1070 :
    ∃ p q : ℕ, p + q = 1070 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1063, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1071 :
    ∃ p q : ℕ, p + q = 1071 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1068, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1072 :
    ∃ p q : ℕ, p + q = 1072 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1065, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1073 :
    ∃ p q : ℕ, p + q = 1073 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1070, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1074 :
    ∃ p q : ℕ, p + q = 1074 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1072, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1075 :
    ∃ p q : ℕ, p + q = 1075 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1068, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1076 :
    ∃ p q : ℕ, p + q = 1076 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨23, 1053, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1077 :
    ∃ p q : ℕ, p + q = 1077 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1072, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1078 :
    ∃ p q : ℕ, p + q = 1078 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨139, 939, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1079 :
    ∃ p q : ℕ, p + q = 1079 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1076, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1080 :
    ∃ p q : ℕ, p + q = 1080 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨47, 1033, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1081 :
    ∃ p q : ℕ, p + q = 1081 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1076, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1082 :
    ∃ p q : ℕ, p + q = 1082 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1080, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1083 :
    ∃ p q : ℕ, p + q = 1083 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1080, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1084 :
    ∃ p q : ℕ, p + q = 1084 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1065, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1085 :
    ∃ p q : ℕ, p + q = 1085 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨17, 1068, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1086 :
    ∃ p q : ℕ, p + q = 1086 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1084, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1087 :
    ∃ p q : ℕ, p + q = 1087 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨17, 1070, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1088 :
    ∃ p q : ℕ, p + q = 1088 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1069, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1089 :
    ∃ p q : ℕ, p + q = 1089 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1084, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1090 :
    ∃ p q : ℕ, p + q = 1090 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1071, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1091 :
    ∃ p q : ℕ, p + q = 1091 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1086, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1092 :
    ∃ p q : ℕ, p + q = 1092 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1089, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1093 :
    ∃ p q : ℕ, p + q = 1093 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨13, 1080, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1094 :
    ∃ p q : ℕ, p + q = 1094 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1087, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1095 :
    ∃ p q : ℕ, p + q = 1095 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1090, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1096 :
    ∃ p q : ℕ, p + q = 1096 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1089, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1097 :
    ∃ p q : ℕ, p + q = 1097 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨13, 1084, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1098 :
    ∃ p q : ℕ, p + q = 1098 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨71, 1027, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1099 :
    ∃ p q : ℕ, p + q = 1099 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1088, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1100 :
    ∃ p q : ℕ, p + q = 1100 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1093, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1101 :
    ∃ p q : ℕ, p + q = 1101 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨53, 1048, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1102 :
    ∃ p q : ℕ, p + q = 1102 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1091, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1103 :
    ∃ p q : ℕ, p + q = 1103 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1092, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1104 :
    ∃ p q : ℕ, p + q = 1104 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1101, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1105 :
    ∃ p q : ℕ, p + q = 1105 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1100, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1106 :
    ∃ p q : ℕ, p + q = 1106 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1104, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1107 :
    ∃ p q : ℕ, p + q = 1107 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1102, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1108 :
    ∃ p q : ℕ, p + q = 1108 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1089, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1109 :
    ∃ p q : ℕ, p + q = 1109 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1106, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1110 :
    ∃ p q : ℕ, p + q = 1110 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1108, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1111 :
    ∃ p q : ℕ, p + q = 1111 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1106, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1112 :
    ∃ p q : ℕ, p + q = 1112 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1105, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1113 :
    ∃ p q : ℕ, p + q = 1113 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1110, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1114 :
    ∃ p q : ℕ, p + q = 1114 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1112, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1115 :
    ∃ p q : ℕ, p + q = 1115 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1110, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1116 :
    ∃ p q : ℕ, p + q = 1116 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨47, 1069, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1117 :
    ∃ p q : ℕ, p + q = 1117 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1110, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1118 :
    ∃ p q : ℕ, p + q = 1118 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨31, 1087, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1119 :
    ∃ p q : ℕ, p + q = 1119 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1114, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1120 :
    ∃ p q : ℕ, p + q = 1120 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨67, 1053, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1121 :
    ∃ p q : ℕ, p + q = 1121 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1118, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1122 :
    ∃ p q : ℕ, p + q = 1122 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1119, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1123 :
    ∃ p q : ℕ, p + q = 1123 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1112, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1124 :
    ∃ p q : ℕ, p + q = 1124 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1121, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1125 :
    ∃ p q : ℕ, p + q = 1125 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1120, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1126 :
    ∃ p q : ℕ, p + q = 1126 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1115, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1127 :
    ∃ p q : ℕ, p + q = 1127 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1120, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1128 :
    ∃ p q : ℕ, p + q = 1128 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1125, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1129 :
    ∃ p q : ℕ, p + q = 1129 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1124, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1130 :
    ∃ p q : ℕ, p + q = 1130 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1128, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1131 :
    ∃ p q : ℕ, p + q = 1131 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨23, 1108, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1132 :
    ∃ p q : ℕ, p + q = 1132 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1113, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1133 :
    ∃ p q : ℕ, p + q = 1133 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1122, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1134 :
    ∃ p q : ℕ, p + q = 1134 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1132, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1135 :
    ∃ p q : ℕ, p + q = 1135 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨5, 1130, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1136 :
    ∃ p q : ℕ, p + q = 1136 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1133, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1137 :
    ∃ p q : ℕ, p + q = 1137 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1134, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1138 :
    ∃ p q : ℕ, p + q = 1138 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1127, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1139 :
    ∃ p q : ℕ, p + q = 1139 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1136, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1140 :
    ∃ p q : ℕ, p + q = 1140 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨179, 961, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1141 :
    ∃ p q : ℕ, p + q = 1141 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1130, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1142 :
    ∃ p q : ℕ, p + q = 1142 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨43, 1099, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1143 :
    ∃ p q : ℕ, p + q = 1143 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1140, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1144 :
    ∃ p q : ℕ, p + q = 1144 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1137, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1145 :
    ∃ p q : ℕ, p + q = 1145 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨19, 1126, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1146 :
    ∃ p q : ℕ, p + q = 1146 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1143, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1147 :
    ∃ p q : ℕ, p + q = 1147 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨7, 1140, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1148 :
    ∃ p q : ℕ, p + q = 1148 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨11, 1137, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1149 :
    ∃ p q : ℕ, p + q = 1149 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨3, 1146, by decide, by norm_num, by decide, by norm_num⟩
private theorem exists_1150 :
    ∃ p q : ℕ, p + q = 1150 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  refine ⟨2, 1148, by decide, by norm_num, by decide, by norm_num⟩

private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n →
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230254_R1_H2_R1
