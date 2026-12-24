import OMAReductions.R_oeis_a073411_R2_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a073411.R2.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let r := 3 * i + 2
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases152 (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 166) : Row i := by
  interval_cases i
  · exact ⟨5, 911, by norm_num⟩
  · exact ⟨3, 919, by norm_num⟩
  · exact ⟨17, 911, by norm_num⟩
  · exact ⟨5, 929, by norm_num⟩
  · exact ⟨3, 937, by norm_num⟩
  · exact ⟨5, 941, by norm_num⟩
  · exact ⟨5, 947, by norm_num⟩
  · exact ⟨5, 953, by norm_num⟩
  · exact ⟨11, 953, by norm_num⟩
  · exact ⟨3, 967, by norm_num⟩
  · exact ⟨5, 971, by norm_num⟩
  · exact ⟨5, 977, by norm_num⟩
  · exact ⟨5, 983, by norm_num⟩
  · exact ⟨3, 991, by norm_num⟩
  · exact ⟨3, 997, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases167 (i : ℕ) (lo : 167 ≤ i) (hi : i ≤ 181) : Row i := by
  interval_cases i
  · exact ⟨23, 983, by norm_num⟩
  · exact ⟨3, 1009, by norm_num⟩
  · exact ⟨5, 1013, by norm_num⟩
  · exact ⟨3, 1021, by norm_num⟩
  · exact ⟨11, 1019, by norm_num⟩
  · exact ⟨3, 1033, by norm_num⟩
  · exact ⟨3, 1039, by norm_num⟩
  · exact ⟨17, 1031, by norm_num⟩
  · exact ⟨3, 1051, by norm_num⟩
  · exact ⟨11, 1049, by norm_num⟩
  · exact ⟨3, 1063, by norm_num⟩
  · exact ⟨3, 1069, by norm_num⟩
  · exact ⟨17, 1061, by norm_num⟩
  · exact ⟨23, 1061, by norm_num⟩
  · exact ⟨3, 1087, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases182 (i : ℕ) (lo : 182 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact ⟨3, 1093, by norm_num⟩
  · exact ⟨5, 1097, by norm_num⟩
  · exact ⟨5, 1103, by norm_num⟩
  · exact ⟨5, 1109, by norm_num⟩
  · exact ⟨3, 1117, by norm_num⟩
  · exact ⟨3, 1123, by norm_num⟩
  · exact ⟨3, 1129, by norm_num⟩
  · exact ⟨29, 1109, by norm_num⟩
  · exact ⟨41, 1103, by norm_num⟩
  · exact ⟨41, 1109, by norm_num⟩
  · exact ⟨3, 1153, by norm_num⟩
  · exact ⟨11, 1151, by norm_num⟩
  · exact ⟨5, 1163, by norm_num⟩
  · exact ⟨3, 1171, by norm_num⟩
  · exact ⟨17, 1163, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 211) : Row i := by
  interval_cases i
  · exact ⟨5, 1181, by norm_num⟩
  · exact ⟨5, 1187, by norm_num⟩
  · exact ⟨5, 1193, by norm_num⟩
  · exact ⟨3, 1201, by norm_num⟩
  · exact ⟨17, 1193, by norm_num⟩
  · exact ⟨3, 1213, by norm_num⟩
  · exact ⟨5, 1217, by norm_num⟩
  · exact ⟨5, 1223, by norm_num⟩
  · exact ⟨3, 1231, by norm_num⟩
  · exact ⟨3, 1237, by norm_num⟩
  · exact ⟨17, 1229, by norm_num⟩
  · exact ⟨3, 1249, by norm_num⟩
  · exact ⟨29, 1229, by norm_num⟩
  · exact ⟨5, 1259, by norm_num⟩
  · exact ⟨11, 1259, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases212 (i : ℕ) (lo : 212 ≤ i) (hi : i ≤ 226) : Row i := by
  interval_cases i
  · exact ⟨17, 1259, by norm_num⟩
  · exact ⟨3, 1279, by norm_num⟩
  · exact ⟨5, 1283, by norm_num⟩
  · exact ⟨3, 1291, by norm_num⟩
  · exact ⟨3, 1297, by norm_num⟩
  · exact ⟨3, 1303, by norm_num⟩
  · exact ⟨5, 1307, by norm_num⟩
  · exact ⟨11, 1307, by norm_num⟩
  · exact ⟨3, 1321, by norm_num⟩
  · exact ⟨3, 1327, by norm_num⟩
  · exact ⟨17, 1319, by norm_num⟩
  · exact ⟨23, 1319, by norm_num⟩
  · exact ⟨29, 1319, by norm_num⟩
  · exact ⟨47, 1307, by norm_num⟩
  · exact ⟨41, 1319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases227 (i : ℕ) (lo : 227 ≤ i) (hi : i ≤ 241) : Row i := by
  interval_cases i
  · exact ⟨5, 1361, by norm_num⟩
  · exact ⟨5, 1367, by norm_num⟩
  · exact ⟨5, 1373, by norm_num⟩
  · exact ⟨3, 1381, by norm_num⟩
  · exact ⟨17, 1373, by norm_num⟩
  · exact ⟨23, 1373, by norm_num⟩
  · exact ⟨3, 1399, by norm_num⟩
  · exact ⟨41, 1367, by norm_num⟩
  · exact ⟨5, 1409, by norm_num⟩
  · exact ⟨11, 1409, by norm_num⟩
  · exact ⟨3, 1423, by norm_num⟩
  · exact ⟨3, 1429, by norm_num⟩
  · exact ⟨5, 1433, by norm_num⟩
  · exact ⟨5, 1439, by norm_num⟩
  · exact ⟨3, 1447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases242 (i : ℕ) (lo : 242 ≤ i) (hi : i ≤ 251) : Row i := by
  interval_cases i
  · exact ⟨3, 1453, by norm_num⟩
  · exact ⟨3, 1459, by norm_num⟩
  · exact ⟨17, 1451, by norm_num⟩
  · exact ⟨3, 1471, by norm_num⟩
  · exact ⟨29, 1451, by norm_num⟩
  · exact ⟨3, 1483, by norm_num⟩
  · exact ⟨3, 1489, by norm_num⟩
  · exact ⟨5, 1493, by norm_num⟩
  · exact ⟨5, 1499, by norm_num⟩
  · exact ⟨11, 1499, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 251) : Row i := by
  by_cases hb152 : i ≤ 166
  · exact cases152 i (by omega) hb152
  by_cases hb167 : i ≤ 181
  · exact cases167 i (by omega) hb167
  by_cases hb182 : i ≤ 196
  · exact cases182 i (by omega) hb182
  by_cases hb197 : i ≤ 211
  · exact cases197 i (by omega) hb197
  by_cases hb212 : i ≤ 226
  · exact cases212 i (by omega) hb212
  by_cases hb227 : i ≤ 241
  · exact cases227 i (by omega) hb227
  exact cases242 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a073411_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1 h2 h3
  have h := allCases (n / 3) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 3 * (n / 3) + 2 by omega] at h
