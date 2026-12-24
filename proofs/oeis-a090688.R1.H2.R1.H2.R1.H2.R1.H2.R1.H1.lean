import OMAReductions.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Squares are excluded by an explicit factorization. For the other inputs use a positive x.
private abbrev Row (i : ℕ) : Prop :=
  ¬ (2 < i ∧ IsSquare i) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (i*x^2-1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1001 (i : ℕ) (lo : 1001 ≤ i) (hi : i ≤ 1015) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1016 (i : ℕ) (lo : 1016 ≤ i) (hi : i ≤ 1030) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨22, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => (h ⟨by norm_num, 32, rfl⟩).elim
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1031 (i : ℕ) (lo : 1031 ≤ i) (hi : i ≤ 1045) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1046 (i : ℕ) (lo : 1046 ≤ i) (hi : i ≤ 1060) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1061 (i : ℕ) (lo : 1061 ≤ i) (hi : i ≤ 1075) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1076 (i : ℕ) (lo : 1076 ≤ i) (hi : i ≤ 1090) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨26, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h ⟨by norm_num, 33, rfl⟩).elim
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1091 (i : ℕ) (lo : 1091 ≤ i) (hi : i ≤ 1105) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨34, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1106 (i : ℕ) (lo : 1106 ≤ i) (hi : i ≤ 1120) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨60, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1121 (i : ℕ) (lo : 1121 ≤ i) (hi : i ≤ 1135) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1136 (i : ℕ) (lo : 1136 ≤ i) (hi : i ≤ 1150) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨22, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1151 (i : ℕ) (lo : 1151 ≤ i) (hi : i ≤ 1165) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => (h ⟨by norm_num, 34, rfl⟩).elim
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1166 (i : ℕ) (lo : 1166 ≤ i) (hi : i ≤ 1180) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1181 (i : ℕ) (lo : 1181 ≤ i) (hi : i ≤ 1195) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨57, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨60, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1196 (i : ℕ) (lo : 1196 ≤ i) (hi : i ≤ 1210) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1211 (i : ℕ) (lo : 1211 ≤ i) (hi : i ≤ 1225) : Row i := by
  interval_cases i
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨66, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => (h ⟨by norm_num, 35, rfl⟩).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1226 (i : ℕ) (lo : 1226 ≤ i) (hi : i ≤ 1240) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨72, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨81, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1241 (i : ℕ) (lo : 1241 ≤ i) (hi : i ≤ 1255) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1256 (i : ℕ) (lo : 1256 ≤ i) (hi : i ≤ 1270) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1271 (i : ℕ) (lo : 1271 ≤ i) (hi : i ≤ 1285) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1286 (i : ℕ) (lo : 1286 ≤ i) (hi : i ≤ 1300) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨54, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => (h ⟨by norm_num, 36, rfl⟩).elim
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1001 ≤ i) (hi : i ≤ 1300) : Row i := by
  by_cases hb1001 : i ≤ 1015
  · exact cases1001 i (by omega) hb1001
  by_cases hb1016 : i ≤ 1030
  · exact cases1016 i (by omega) hb1016
  by_cases hb1031 : i ≤ 1045
  · exact cases1031 i (by omega) hb1031
  by_cases hb1046 : i ≤ 1060
  · exact cases1046 i (by omega) hb1046
  by_cases hb1061 : i ≤ 1075
  · exact cases1061 i (by omega) hb1061
  by_cases hb1076 : i ≤ 1090
  · exact cases1076 i (by omega) hb1076
  by_cases hb1091 : i ≤ 1105
  · exact cases1091 i (by omega) hb1091
  by_cases hb1106 : i ≤ 1120
  · exact cases1106 i (by omega) hb1106
  by_cases hb1121 : i ≤ 1135
  · exact cases1121 i (by omega) hb1121
  by_cases hb1136 : i ≤ 1150
  · exact cases1136 i (by omega) hb1136
  by_cases hb1151 : i ≤ 1165
  · exact cases1151 i (by omega) hb1151
  by_cases hb1166 : i ≤ 1180
  · exact cases1166 i (by omega) hb1166
  by_cases hb1181 : i ≤ 1195
  · exact cases1181 i (by omega) hb1181
  by_cases hb1196 : i ≤ 1210
  · exact cases1196 i (by omega) hb1196
  by_cases hb1211 : i ≤ 1225
  · exact cases1211 i (by omega) hb1211
  by_cases hb1226 : i ≤ 1240
  · exact cases1226 i (by omega) hb1226
  by_cases hb1241 : i ≤ 1255
  · exact cases1241 i (by omega) hb1241
  by_cases hb1256 : i ≤ 1270
  · exact cases1256 i (by omega) hb1256
  by_cases hb1271 : i ≤ 1285
  · exact cases1271 i (by omega) hb1271
  exact cases1286 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
