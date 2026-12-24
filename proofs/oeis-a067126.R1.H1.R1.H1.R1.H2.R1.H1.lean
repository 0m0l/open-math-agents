import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a067126.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a067126.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ p : ℕ, 1000 < p → p ≤ 1150 → p.Prime → ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

theorem OMA.solution : OMA.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hp1 hp2 hp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  by_cases h_1073 : p ≤ 1073
  ·
    by_cases h_1035 : p ≤ 1035
    ·
      by_cases h_1017 : p ≤ 1017
      ·
        by_cases h_1007 : p ≤ 1007
        ·
          rcases (show p = 1001 ∨ p = 1003 ∨ p = 1005 ∨ p = 1007 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1009 ∨ p = 1011 ∨ p = 1013 ∨ p = 1015 ∨ p = 1017 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1017077, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨1025161, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
      ·
        by_cases h_1025 : p ≤ 1025
        ·
          rcases (show p = 1019 ∨ p = 1021 ∨ p = 1023 ∨ p = 1025 by omega) with rfl | rfl | rfl | rfl
          · exact ⟨1037347, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨1041427, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1027 ∨ p = 1029 ∨ p = 1031 ∨ p = 1033 ∨ p = 1035 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1061959, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨1066063, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
    ·
      by_cases h_1053 : p ≤ 1053
      ·
        by_cases h_1043 : p ≤ 1043
        ·
          rcases (show p = 1037 ∨ p = 1039 ∨ p = 1041 ∨ p = 1043 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact ⟨1078489, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1045 ∨ p = 1047 ∨ p = 1049 ∨ p = 1051 ∨ p = 1053 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1099363, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨1103561, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
      ·
        by_cases h_1063 : p ≤ 1063
        ·
          rcases (show p = 1055 ∨ p = 1057 ∨ p = 1059 ∨ p = 1061 ∨ p = 1063 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1124681, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨1128917, by norm_num, by norm_num, by norm_num⟩
        ·
          rcases (show p = 1065 ∨ p = 1067 ∨ p = 1069 ∨ p = 1071 ∨ p = 1073 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1141717, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
  ·
    by_cases h_1111 : p ≤ 1111
    ·
      by_cases h_1091 : p ≤ 1091
      ·
        by_cases h_1081 : p ≤ 1081
        ·
          rcases (show p = 1075 ∨ p = 1077 ∨ p = 1079 ∨ p = 1081 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1083 ∨ p = 1085 ∨ p = 1087 ∨ p = 1089 ∨ p = 1091 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1180493, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨1189193, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_1101 : p ≤ 1101
        ·
          rcases (show p = 1093 ∨ p = 1095 ∨ p = 1097 ∨ p = 1099 ∨ p = 1101 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1193567, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨1202317, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1103 ∨ p = 1105 ∨ p = 1107 ∨ p = 1109 ∨ p = 1111 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1215509, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1228783, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
    ·
      by_cases h_1129 : p ≤ 1129
      ·
        by_cases h_1119 : p ≤ 1119
        ·
          rcases (show p = 1113 ∨ p = 1115 ∨ p = 1117 ∨ p = 1119 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1246579, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1121 ∨ p = 1123 ∨ p = 1125 ∨ p = 1127 ∨ p = 1129 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact ⟨1260011, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1273541, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_1139 : p ≤ 1139
        ·
          rcases (show p = 1131 ∨ p = 1133 ∨ p = 1135 ∨ p = 1137 ∨ p = 1139 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          rcases (show p = 1141 ∨ p = 1143 ∨ p = 1145 ∨ p = 1147 ∨ p = 1149 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
