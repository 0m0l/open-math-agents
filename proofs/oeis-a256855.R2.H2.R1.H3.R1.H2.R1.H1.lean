import OMAReductions.R_oeis_a256855_R2_H2_R1_H3_R1_H2_R1

-- The third variable is an integer and may be negative.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, ∃ z : ℤ, (i : ℤ) = (x : ℤ)*(3*x+1)/2 + 3*(y : ℤ)*(3*y+1)/2 + z*(3*z+1)/2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1151 (i : ℕ) (lo : 1151 ≤ i) (hi : i ≤ 1165) : Row i := by
  interval_cases i
  · exact ⟨0, 11, -20, by decide +kernel⟩
  · exact ⟨0, 3, 27, by decide +kernel⟩
  · exact ⟨1, 11, -20, by decide +kernel⟩
  · exact ⟨1, 3, 27, by decide +kernel⟩
  · exact ⟨5, 9, 22, by decide +kernel⟩
  · exact ⟨0, 7, -25, by decide +kernel⟩
  · exact ⟨2, 14, -13, by decide +kernel⟩
  · exact ⟨0, 4, -27, by decide +kernel⟩
  · exact ⟨2, 3, 27, by decide +kernel⟩
  · exact ⟨0, 9, -23, by decide +kernel⟩
  · exact ⟨0, 12, 18, by decide +kernel⟩
  · exact ⟨0, 0, -28, by decide +kernel⟩
  · exact ⟨0, 14, 13, by decide +kernel⟩
  · exact ⟨1, 0, -28, by decide +kernel⟩
  · exact ⟨1, 14, 13, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1166 (i : ℕ) (lo : 1166 ≤ i) (hi : i ≤ 1180) : Row i := by
  interval_cases i
  · exact ⟨3, 11, -20, by decide +kernel⟩
  · exact ⟨2, 9, -23, by decide +kernel⟩
  · exact ⟨0, 1, -28, by decide +kernel⟩
  · exact ⟨2, 0, -28, by decide +kernel⟩
  · exact ⟨1, 1, -28, by decide +kernel⟩
  · exact ⟨0, 11, 20, by decide +kernel⟩
  · exact ⟨0, 6, -26, by decide +kernel⟩
  · exact ⟨1, 11, 20, by decide +kernel⟩
  · exact ⟨1, 6, -26, by decide +kernel⟩
  · exact ⟨2, 1, -28, by decide +kernel⟩
  · exact ⟨0, 8, 24, by decide +kernel⟩
  · exact ⟨0, 16, -1, by decide +kernel⟩
  · exact ⟨0, 16, 1, by decide +kernel⟩
  · exact ⟨1, 16, -1, by decide +kernel⟩
  · exact ⟨0, 10, -22, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1181 (i : ℕ) (lo : 1181 ≤ i) (hi : i ≤ 1195) : Row i := by
  interval_cases i
  · exact ⟨0, 7, 25, by decide +kernel⟩
  · exact ⟨1, 10, -22, by decide +kernel⟩
  · exact ⟨0, 2, -28, by decide +kernel⟩
  · exact ⟨2, 16, -1, by decide +kernel⟩
  · exact ⟨0, 4, 27, by decide +kernel⟩
  · exact ⟨3, 11, 20, by decide +kernel⟩
  · exact ⟨1, 4, 27, by decide +kernel⟩
  · exact ⟨0, 16, -3, by decide +kernel⟩
  · exact ⟨4, 14, 13, by decide +kernel⟩
  · exact ⟨0, 0, 28, by decide +kernel⟩
  · exact ⟨0, 16, 3, by decide +kernel⟩
  · exact ⟨1, 0, 28, by decide +kernel⟩
  · exact ⟨1, 16, 3, by decide +kernel⟩
  · exact ⟨4, 1, -28, by decide +kernel⟩
  · exact ⟨2, 16, -3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1196 (i : ℕ) (lo : 1196 ≤ i) (hi : i ≤ 1210) : Row i := by
  interval_cases i
  · exact ⟨0, 1, 28, by decide +kernel⟩
  · exact ⟨2, 0, 28, by decide +kernel⟩
  · exact ⟨0, 6, 26, by decide +kernel⟩
  · exact ⟨19, 6, -18, by decide +kernel⟩
  · exact ⟨0, 5, -27, by decide +kernel⟩
  · exact ⟨5, 12, 18, by decide +kernel⟩
  · exact ⟨0, 10, 22, by decide +kernel⟩
  · exact ⟨2, 1, 28, by decide +kernel⟩
  · exact ⟨0, 14, 14, by decide +kernel⟩
  · exact ⟨0, 13, -17, by decide +kernel⟩
  · exact ⟨1, 14, 14, by decide +kernel⟩
  · exact ⟨0, 3, -28, by decide +kernel⟩
  · exact ⟨5, 1, -28, by decide +kernel⟩
  · exact ⟨1, 3, -28, by decide +kernel⟩
  · exact ⟨8, 13, -15, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1211 (i : ℕ) (lo : 1211 ≤ i) (hi : i ≤ 1225) : Row i := by
  interval_cases i
  · exact ⟨0, 2, 28, by decide +kernel⟩
  · exact ⟨0, 11, -21, by decide +kernel⟩
  · exact ⟨1, 2, 28, by decide +kernel⟩
  · exact ⟨1, 11, -21, by decide +kernel⟩
  · exact ⟨3, 5, -27, by decide +kernel⟩
  · exact ⟨0, 16, 5, by decide +kernel⟩
  · exact ⟨0, 12, 19, by decide +kernel⟩
  · exact ⟨1, 16, 5, by decide +kernel⟩
  · exact ⟨1, 12, 19, by decide +kernel⟩
  · exact ⟨3, 13, -17, by decide +kernel⟩
  · exact ⟨5, 7, 25, by decide +kernel⟩
  · exact ⟨0, 13, 17, by decide +kernel⟩
  · exact ⟨2, 16, 5, by decide +kernel⟩
  · exact ⟨1, 13, 17, by decide +kernel⟩
  · exact ⟨0, 8, -25, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1226 (i : ℕ) (lo : 1226 ≤ i) (hi : i ≤ 1240) : Row i := by
  interval_cases i
  · exact ⟨3, 2, 28, by decide +kernel⟩
  · exact ⟨0, 5, 27, by decide +kernel⟩
  · exact ⟨4, 10, 22, by decide +kernel⟩
  · exact ⟨1, 5, 27, by decide +kernel⟩
  · exact ⟨0, 9, -24, by decide +kernel⟩
  · exact ⟨3, 16, 5, by decide +kernel⟩
  · exact ⟨0, 7, -26, by decide +kernel⟩
  · exact ⟨0, 11, 21, by decide +kernel⟩
  · exact ⟨1, 7, -26, by decide +kernel⟩
  · exact ⟨0, 3, 28, by decide +kernel⟩
  · exact ⟨5, 1, 28, by decide +kernel⟩
  · exact ⟨1, 3, 28, by decide +kernel⟩
  · exact ⟨4, 11, -21, by decide +kernel⟩
  · exact ⟨2, 7, -26, by decide +kernel⟩
  · exact ⟨0, 4, -28, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1241 (i : ℕ) (lo : 1241 ≤ i) (hi : i ≤ 1255) : Row i := by
  interval_cases i
  · exact ⟨9, 9, 22, by decide +kernel⟩
  · exact ⟨1, 4, -28, by decide +kernel⟩
  · exact ⟨4, 12, 19, by decide +kernel⟩
  · exact ⟨5, 14, 14, by decide +kernel⟩
  · exact ⟨0, 15, -12, by decide +kernel⟩
  · exact ⟨0, 16, -7, by decide +kernel⟩
  · exact ⟨0, 0, -29, by decide +kernel⟩
  · exact ⟨0, 14, 15, by decide +kernel⟩
  · exact ⟨1, 0, -29, by decide +kernel⟩
  · exact ⟨0, 8, 25, by decide +kernel⟩
  · exact ⟨0, 6, -27, by decide +kernel⟩
  · exact ⟨1, 8, 25, by decide +kernel⟩
  · exact ⟨0, 1, -29, by decide +kernel⟩
  · exact ⟨0, 9, 24, by decide +kernel⟩
  · exact ⟨1, 1, -29, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1256 (i : ℕ) (lo : 1256 ≤ i) (hi : i ≤ 1270) : Row i := by
  interval_cases i
  · exact ⟨0, 12, -20, by decide +kernel⟩
  · exact ⟨0, 13, -18, by decide +kernel⟩
  · exact ⟨0, 7, 26, by decide +kernel⟩
  · exact ⟨1, 13, -18, by decide +kernel⟩
  · exact ⟨1, 7, 26, by decide +kernel⟩
  · exact ⟨2, 9, 24, by decide +kernel⟩
  · exact ⟨3, 0, -29, by decide +kernel⟩
  · exact ⟨2, 12, -20, by decide +kernel⟩
  · exact ⟨2, 13, -18, by decide +kernel⟩
  · exact ⟨2, 7, 26, by decide +kernel⟩
  · exact ⟨3, 6, -27, by decide +kernel⟩
  · exact ⟨5, 5, 27, by decide +kernel⟩
  · exact ⟨0, 2, -29, by decide +kernel⟩
  · exact ⟨3, 9, 24, by decide +kernel⟩
  · exact ⟨0, 10, 23, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1271 (i : ℕ) (lo : 1271 ≤ i) (hi : i ≤ 1285) : Row i := by
  interval_cases i
  · exact ⟨3, 12, -20, by decide +kernel⟩
  · exact ⟨1, 10, 23, by decide +kernel⟩
  · exact ⟨3, 7, 26, by decide +kernel⟩
  · exact ⟨4, 14, 15, by decide +kernel⟩
  · exact ⟨0, 13, 18, by decide +kernel⟩
  · exact ⟨0, 0, 29, by decide +kernel⟩
  · exact ⟨1, 13, 18, by decide +kernel⟩
  · exact ⟨0, 6, 27, by decide +kernel⟩
  · exact ⟨0, 14, -16, by decide +kernel⟩
  · exact ⟨1, 6, 27, by decide +kernel⟩
  · exact ⟨1, 14, -16, by decide +kernel⟩
  · exact ⟨0, 1, 29, by decide +kernel⟩
  · exact ⟨2, 0, 29, by decide +kernel⟩
  · exact ⟨1, 1, 29, by decide +kernel⟩
  · exact ⟨2, 6, 27, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1286 (i : ℕ) (lo : 1286 ≤ i) (hi : i ≤ 1300) : Row i := by
  interval_cases i
  · exact ⟨2, 14, -16, by decide +kernel⟩
  · exact ⟨5, 0, -29, by decide +kernel⟩
  · exact ⟨5, 14, 15, by decide +kernel⟩
  · exact ⟨2, 1, 29, by decide +kernel⟩
  · exact ⟨3, 13, 18, by decide +kernel⟩
  · exact ⟨3, 0, 29, by decide +kernel⟩
  · exact ⟨0, 3, -29, by decide +kernel⟩
  · exact ⟨0, 16, -9, by decide +kernel⟩
  · exact ⟨1, 3, -29, by decide +kernel⟩
  · exact ⟨0, 14, 16, by decide +kernel⟩
  · exact ⟨4, 10, 23, by decide +kernel⟩
  · exact ⟨0, 2, 29, by decide +kernel⟩
  · exact ⟨0, 11, 22, by decide +kernel⟩
  · exact ⟨1, 2, 29, by decide +kernel⟩
  · exact ⟨1, 11, 22, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1301 (i : ℕ) (lo : 1301 ≤ i) (hi : i ≤ 1315) : Row i := by
  interval_cases i
  · exact ⟨0, 8, -26, by decide +kernel⟩
  · exact ⟨0, 16, 9, by decide +kernel⟩
  · exact ⟨0, 9, -25, by decide +kernel⟩
  · exact ⟨1, 16, 9, by decide +kernel⟩
  · exact ⟨1, 9, -25, by decide +kernel⟩
  · exact ⟨9, 10, -22, by decide +kernel⟩
  · exact ⟨3, 3, -29, by decide +kernel⟩
  · exact ⟨2, 8, -26, by decide +kernel⟩
  · exact ⟨2, 16, 9, by decide +kernel⟩
  · exact ⟨0, 5, 28, by decide +kernel⟩
  · exact ⟨0, 7, -27, by decide +kernel⟩
  · exact ⟨0, 13, -19, by decide +kernel⟩
  · exact ⟨1, 7, -27, by decide +kernel⟩
  · exact ⟨1, 13, -19, by decide +kernel⟩
  · exact ⟨5, 13, 18, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1316 (i : ℕ) (lo : 1316 ≤ i) (hi : i ≤ 1330) : Row i := by
  interval_cases i
  · exact ⟨3, 8, -26, by decide +kernel⟩
  · exact ⟨0, 10, -24, by decide +kernel⟩
  · exact ⟨2, 7, -27, by decide +kernel⟩
  · exact ⟨1, 10, -24, by decide +kernel⟩
  · exact ⟨20, 5, -20, by decide +kernel⟩
  · exact ⟨0, 3, 29, by decide +kernel⟩
  · exact ⟨0, 15, -14, by decide +kernel⟩
  · exact ⟨1, 3, 29, by decide +kernel⟩
  · exact ⟨1, 15, -14, by decide +kernel⟩
  · exact ⟨0, 4, -29, by decide +kernel⟩
  · exact ⟨0, 17, 0, by decide +kernel⟩
  · exact ⟨0, 8, 26, by decide +kernel⟩
  · exact ⟨0, 9, 25, by decide +kernel⟩
  · exact ⟨1, 8, 26, by decide +kernel⟩
  · exact ⟨1, 9, 25, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1331 (i : ℕ) (lo : 1331 ≤ i) (hi : i ≤ 1345) : Row i := by
  interval_cases i
  · exact ⟨0, 13, 19, by decide +kernel⟩
  · exact ⟨2, 4, -29, by decide +kernel⟩
  · exact ⟨0, 6, -28, by decide +kernel⟩
  · exact ⟨2, 8, 26, by decide +kernel⟩
  · exact ⟨0, 0, -30, by decide +kernel⟩
  · exact ⟨0, 15, 14, by decide +kernel⟩
  · exact ⟨1, 0, -30, by decide +kernel⟩
  · exact ⟨0, 7, 27, by decide +kernel⟩
  · exact ⟨6, 1, 29, by decide +kernel⟩
  · exact ⟨1, 7, 27, by decide +kernel⟩
  · exact ⟨0, 1, -30, by decide +kernel⟩
  · exact ⟨2, 0, -30, by decide +kernel⟩
  · exact ⟨0, 11, -23, by decide +kernel⟩
  · exact ⟨17, 5, -23, by decide +kernel⟩
  · exact ⟨0, 14, 17, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1346 (i : ℕ) (lo : 1346 ≤ i) (hi : i ≤ 1360) : Row i := by
  interval_cases i
  · exact ⟨3, 13, 19, by decide +kernel⟩
  · exact ⟨1, 14, 17, by decide +kernel⟩
  · exact ⟨0, 17, -4, by decide +kernel⟩
  · exact ⟨6, 3, -29, by decide +kernel⟩
  · exact ⟨1, 17, -4, by decide +kernel⟩
  · exact ⟨3, 15, 14, by decide +kernel⟩
  · exact ⟨0, 16, -11, by decide +kernel⟩
  · exact ⟨3, 7, 27, by decide +kernel⟩
  · exact ⟨0, 4, 29, by decide +kernel⟩
  · exact ⟨2, 17, -4, by decide +kernel⟩
  · exact ⟨0, 2, -30, by decide +kernel⟩
  · exact ⟨4, 13, 19, by decide +kernel⟩
  · exact ⟨1, 2, -30, by decide +kernel⟩
  · exact ⟨2, 16, -11, by decide +kernel⟩
  · exact ⟨3, 14, 17, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1361 (i : ℕ) (lo : 1361 ≤ i) (hi : i ≤ 1375) : Row i := by
  interval_cases i
  · exact ⟨0, 6, 28, by decide +kernel⟩
  · exact ⟨4, 15, 14, by decide +kernel⟩
  · exact ⟨0, 16, 11, by decide +kernel⟩
  · exact ⟨4, 7, 27, by decide +kernel⟩
  · exact ⟨0, 0, 30, by decide +kernel⟩
  · exact ⟨0, 11, 23, by decide +kernel⟩
  · exact ⟨0, 5, -29, by decide +kernel⟩
  · exact ⟨1, 11, 23, by decide +kernel⟩
  · exact ⟨1, 5, -29, by decide +kernel⟩
  · exact ⟨0, 13, -20, by decide +kernel⟩
  · exact ⟨0, 1, 30, by decide +kernel⟩
  · exact ⟨1, 13, -20, by decide +kernel⟩
  · exact ⟨1, 1, 30, by decide +kernel⟩
  · exact ⟨2, 5, -29, by decide +kernel⟩
  · exact ⟨5, 0, -30, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1376 (i : ℕ) (lo : 1376 ≤ i) (hi : i ≤ 1390) : Row i := by
  interval_cases i
  · exact ⟨3, 6, 28, by decide +kernel⟩
  · exact ⟨0, 17, -6, by decide +kernel⟩
  · exact ⟨2, 1, 30, by decide +kernel⟩
  · exact ⟨0, 9, -26, by decide +kernel⟩
  · exact ⟨0, 3, -30, by decide +kernel⟩
  · exact ⟨0, 12, -22, by decide +kernel⟩
  · exact ⟨1, 3, -30, by decide +kernel⟩
  · exact ⟨0, 17, 6, by decide +kernel⟩
  · exact ⟨2, 17, -6, by decide +kernel⟩
  · exact ⟨1, 17, 6, by decide +kernel⟩
  · exact ⟨0, 2, 30, by decide +kernel⟩
  · exact ⟨2, 3, -30, by decide +kernel⟩
  · exact ⟨1, 2, 30, by decide +kernel⟩
  · exact ⟨4, 16, 11, by decide +kernel⟩
  · exact ⟨0, 10, -25, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1391 (i : ℕ) (lo : 1391 ≤ i) (hi : i ≤ 1405) : Row i := by
  interval_cases i
  · exact ⟨4, 0, 30, by decide +kernel⟩
  · exact ⟨1, 10, -25, by decide +kernel⟩
  · exact ⟨0, 7, -28, by decide +kernel⟩
  · exact ⟨3, 9, -26, by decide +kernel⟩
  · exact ⟨1, 7, -28, by decide +kernel⟩
  · exact ⟨0, 5, 29, by decide +kernel⟩
  · exact ⟨2, 10, -25, by decide +kernel⟩
  · exact ⟨0, 14, 18, by decide +kernel⟩
  · exact ⟨7, 15, -14, by decide +kernel⟩
  · exact ⟨1, 14, 18, by decide +kernel⟩
  · exact ⟨3, 2, 30, by decide +kernel⟩
  · exact ⟨6, 14, 17, by decide +kernel⟩
  · exact ⟨0, 12, 22, by decide +kernel⟩
  · exact ⟨7, 8, 26, by decide +kernel⟩
  · exact ⟨0, 9, 26, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1406 (i : ℕ) (lo : 1406 ≤ i) (hi : i ≤ 1420) : Row i := by
  interval_cases i
  · exact ⟨4, 3, -30, by decide +kernel⟩
  · exact ⟨0, 8, 27, by decide +kernel⟩
  · exact ⟨3, 7, -28, by decide +kernel⟩
  · exact ⟨1, 8, 27, by decide +kernel⟩
  · exact ⟨0, 3, 30, by decide +kernel⟩
  · exact ⟨0, 15, -16, by decide +kernel⟩
  · exact ⟨1, 3, 30, by decide +kernel⟩
  · exact ⟨0, 4, -30, by decide +kernel⟩
  · exact ⟨2, 8, 27, by decide +kernel⟩
  · exact ⟨0, 10, 25, by decide +kernel⟩
  · exact ⟨4, 10, -25, by decide +kernel⟩
  · exact ⟨1, 10, 25, by decide +kernel⟩
  · exact ⟨0, 6, -29, by decide +kernel⟩
  · exact ⟨4, 7, -28, by decide +kernel⟩
  · exact ⟨1, 6, -29, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1421 (i : ℕ) (lo : 1421 ≤ i) (hi : i ≤ 1435) : Row i := by
  interval_cases i
  · exact ⟨0, 7, 28, by decide +kernel⟩
  · exact ⟨2, 10, 25, by decide +kernel⟩
  · exact ⟨0, 16, -13, by decide +kernel⟩
  · exact ⟨4, 14, 18, by decide +kernel⟩
  · exact ⟨1, 16, -13, by decide +kernel⟩
  · exact ⟨0, 0, -31, by decide +kernel⟩
  · exact ⟨0, 15, 16, by decide +kernel⟩
  · exact ⟨1, 0, -31, by decide +kernel⟩
  · exact ⟨1, 15, 16, by decide +kernel⟩
  · exact ⟨2, 16, -13, by decide +kernel⟩
  · exact ⟨0, 13, -21, by decide +kernel⟩
  · exact ⟨0, 1, -31, by decide +kernel⟩
  · exact ⟨1, 13, -21, by decide +kernel⟩
  · exact ⟨1, 1, -31, by decide +kernel⟩
  · exact ⟨0, 14, -19, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1436 (i : ℕ) (lo : 1436 ≤ i) (hi : i ≤ 1450) : Row i := by
  interval_cases i
  · exact ⟨0, 16, 13, by decide +kernel⟩
  · exact ⟨0, 11, 24, by decide +kernel⟩
  · exact ⟨1, 16, 13, by decide +kernel⟩
  · exact ⟨1, 11, 24, by decide +kernel⟩
  · exact ⟨6, 17, 6, by decide +kernel⟩
  · exact ⟨3, 0, -31, by decide +kernel⟩
  · exact ⟨2, 14, -19, by decide +kernel⟩
  · exact ⟨0, 4, 30, by decide +kernel⟩
  · exact ⟨2, 11, 24, by decide +kernel⟩
  · exact ⟨1, 4, 30, by decide +kernel⟩
  · exact ⟨3, 13, -21, by decide +kernel⟩
  · exact ⟨0, 2, -31, by decide +kernel⟩
  · exact ⟨0, 12, -23, by decide +kernel⟩
  · exact ⟨1, 2, -31, by decide +kernel⟩
  · exact ⟨1, 12, -23, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1151 ≤ i) (hi : i ≤ 1450) : Row i := by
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
  by_cases hb1286 : i ≤ 1300
  · exact cases1286 i (by omega) hb1286
  by_cases hb1301 : i ≤ 1315
  · exact cases1301 i (by omega) hb1301
  by_cases hb1316 : i ≤ 1330
  · exact cases1316 i (by omega) hb1316
  by_cases hb1331 : i ≤ 1345
  · exact cases1331 i (by omega) hb1331
  by_cases hb1346 : i ≤ 1360
  · exact cases1346 i (by omega) hb1346
  by_cases hb1361 : i ≤ 1375
  · exact cases1361 i (by omega) hb1361
  by_cases hb1376 : i ≤ 1390
  · exact cases1376 i (by omega) hb1376
  by_cases hb1391 : i ≤ 1405
  · exact cases1391 i (by omega) hb1391
  by_cases hb1406 : i ≤ 1420
  · exact cases1406 i (by omega) hb1406
  by_cases hb1421 : i ≤ 1435
  · exact cases1421 i (by omega) hb1421
  exact cases1436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a256855_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
