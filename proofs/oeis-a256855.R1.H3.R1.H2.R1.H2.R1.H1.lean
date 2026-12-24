import OMAReductions.R_oeis_a256855_R1_H3_R1_H2_R1_H2_R1

-- The third variable is an integer and may be negative.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, ∃ z : ℤ, (i : ℤ) = (x : ℤ)*(3*x+1)/2 + 3*(y : ℤ)*(3*y+1)/2 + z*(3*z+1)/2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2151 (i : ℕ) (lo : 2151 ≤ i) (hi : i ≤ 2165) : Row i := by
  interval_cases i
  · exact ⟨3, 18, -21, by decide +kernel⟩
  · exact ⟨1, 4, 37, by decide +kernel⟩
  · exact ⟨0, 1, -38, by decide +kernel⟩
  · exact ⟨2, 0, -38, by decide +kernel⟩
  · exact ⟨0, 5, -37, by decide +kernel⟩
  · exact ⟨4, 19, -18, by decide +kernel⟩
  · exact ⟨0, 7, -36, by decide +kernel⟩
  · exact ⟨6, 16, -25, by decide +kernel⟩
  · exact ⟨1, 7, -36, by decide +kernel⟩
  · exact ⟨0, 20, -15, by decide +kernel⟩
  · exact ⟨0, 21, -10, by decide +kernel⟩
  · exact ⟨1, 20, -15, by decide +kernel⟩
  · exact ⟨1, 21, -10, by decide +kernel⟩
  · exact ⟨2, 7, -36, by decide +kernel⟩
  · exact ⟨3, 4, 37, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2166 (i : ℕ) (lo : 2166 ≤ i) (hi : i ≤ 2180) : Row i := by
  interval_cases i
  · exact ⟨5, 16, 25, by decide +kernel⟩
  · exact ⟨2, 20, -15, by decide +kernel⟩
  · exact ⟨0, 2, -38, by decide +kernel⟩
  · exact ⟨5, 9, 34, by decide +kernel⟩
  · exact ⟨1, 2, -38, by decide +kernel⟩
  · exact ⟨0, 21, 10, by decide +kernel⟩
  · exact ⟨3, 7, -36, by decide +kernel⟩
  · exact ⟨1, 21, 10, by decide +kernel⟩
  · exact ⟨4, 19, 18, by decide +kernel⟩
  · exact ⟨0, 20, 15, by decide +kernel⟩
  · exact ⟨3, 21, -10, by decide +kernel⟩
  · exact ⟨0, 16, -26, by decide +kernel⟩
  · exact ⟨0, 11, -33, by decide +kernel⟩
  · exact ⟨0, 14, 29, by decide +kernel⟩
  · exact ⟨1, 11, -33, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2181 (i : ℕ) (lo : 2181 ≤ i) (hi : i ≤ 2195) : Row i := by
  interval_cases i
  · exact ⟨1, 14, 29, by decide +kernel⟩
  · exact ⟨0, 10, -34, by decide +kernel⟩
  · exact ⟨3, 2, -38, by decide +kernel⟩
  · exact ⟨1, 10, -34, by decide +kernel⟩
  · exact ⟨0, 0, 38, by decide +kernel⟩
  · exact ⟨0, 12, -32, by decide +kernel⟩
  · exact ⟨1, 0, 38, by decide +kernel⟩
  · exact ⟨1, 12, -32, by decide +kernel⟩
  · exact ⟨2, 10, -34, by decide +kernel⟩
  · exact ⟨3, 20, 15, by decide +kernel⟩
  · exact ⟨0, 1, 38, by decide +kernel⟩
  · exact ⟨0, 3, -38, by decide +kernel⟩
  · exact ⟨0, 7, 36, by decide +kernel⟩
  · exact ⟨1, 3, -38, by decide +kernel⟩
  · exact ⟨1, 7, 36, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2196 (i : ℕ) (lo : 2196 ≤ i) (hi : i ≤ 2210) : Row i := by
  interval_cases i
  · exact ⟨10, 1, -37, by decide +kernel⟩
  · exact ⟨0, 15, -28, by decide +kernel⟩
  · exact ⟨0, 9, -35, by decide +kernel⟩
  · exact ⟨1, 15, -28, by decide +kernel⟩
  · exact ⟨0, 18, -22, by decide +kernel⟩
  · exact ⟨3, 12, -32, by decide +kernel⟩
  · exact ⟨0, 17, 24, by decide +kernel⟩
  · exact ⟨0, 16, 26, by decide +kernel⟩
  · exact ⟨0, 19, 19, by decide +kernel⟩
  · exact ⟨1, 16, 26, by decide +kernel⟩
  · exact ⟨0, 2, 38, by decide +kernel⟩
  · exact ⟨2, 18, -22, by decide +kernel⟩
  · exact ⟨1, 2, 38, by decide +kernel⟩
  · exact ⟨2, 17, 24, by decide +kernel⟩
  · exact ⟨2, 16, 26, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2211 (i : ℕ) (lo : 2211 ≤ i) (hi : i ≤ 2225) : Row i := by
  interval_cases i
  · exact ⟨0, 11, 33, by decide +kernel⟩
  · exact ⟨0, 22, -1, by decide +kernel⟩
  · exact ⟨0, 22, 1, by decide +kernel⟩
  · exact ⟨1, 22, -1, by decide +kernel⟩
  · exact ⟨1, 22, 1, by decide +kernel⟩
  · exact ⟨0, 10, 34, by decide +kernel⟩
  · exact ⟨3, 17, 24, by decide +kernel⟩
  · exact ⟨0, 12, 32, by decide +kernel⟩
  · exact ⟨2, 22, -1, by decide +kernel⟩
  · exact ⟨1, 12, 32, by decide +kernel⟩
  · exact ⟨3, 2, 38, by decide +kernel⟩
  · exact ⟨0, 18, 22, by decide +kernel⟩
  · exact ⟨0, 22, -3, by decide +kernel⟩
  · exact ⟨1, 18, 22, by decide +kernel⟩
  · exact ⟨0, 4, -38, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2226 (i : ℕ) (lo : 2226 ≤ i) (hi : i ≤ 2240) : Row i := by
  interval_cases i
  · exact ⟨0, 8, -36, by decide +kernel⟩
  · exact ⟨1, 4, -38, by decide +kernel⟩
  · exact ⟨1, 8, -36, by decide +kernel⟩
  · exact ⟨2, 18, 22, by decide +kernel⟩
  · exact ⟨0, 3, 38, by decide +kernel⟩
  · exact ⟨3, 10, 34, by decide +kernel⟩
  · exact ⟨1, 3, 38, by decide +kernel⟩
  · exact ⟨0, 9, 35, by decide +kernel⟩
  · exact ⟨6, 16, -26, by decide +kernel⟩
  · exact ⟨1, 9, 35, by decide +kernel⟩
  · exact ⟨6, 14, 29, by decide +kernel⟩
  · exact ⟨0, 13, 31, by decide +kernel⟩
  · exact ⟨0, 14, -30, by decide +kernel⟩
  · exact ⟨1, 13, 31, by decide +kernel⟩
  · exact ⟨1, 14, -30, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2241 (i : ℕ) (lo : 2241 ≤ i) (hi : i ≤ 2255) : Row i := by
  interval_cases i
  · exact ⟨3, 8, -36, by decide +kernel⟩
  · exact ⟨4, 10, 34, by decide +kernel⟩
  · exact ⟨0, 6, 37, by decide +kernel⟩
  · exact ⟨2, 13, 31, by decide +kernel⟩
  · exact ⟨1, 6, 37, by decide +kernel⟩
  · exact ⟨0, 22, -5, by decide +kernel⟩
  · exact ⟨8, 0, -38, by decide +kernel⟩
  · exact ⟨1, 22, -5, by decide +kernel⟩
  · exact ⟨4, 22, -3, by decide +kernel⟩
  · exact ⟨2, 6, 37, by decide +kernel⟩
  · exact ⟨0, 17, -25, by decide +kernel⟩
  · exact ⟨3, 13, 31, by decide +kernel⟩
  · exact ⟨1, 17, -25, by decide +kernel⟩
  · exact ⟨6, 15, -28, by decide +kernel⟩
  · exact ⟨0, 20, -17, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2256 (i : ℕ) (lo : 2256 ≤ i) (hi : i ≤ 2270) : Row i := by
  interval_cases i
  · exact ⟨0, 16, -27, by decide +kernel⟩
  · exact ⟨1, 20, -17, by decide +kernel⟩
  · exact ⟨1, 16, -27, by decide +kernel⟩
  · exact ⟨4, 9, 35, by decide +kernel⟩
  · exact ⟨6, 16, 26, by decide +kernel⟩
  · exact ⟨3, 22, -5, by decide +kernel⟩
  · exact ⟨0, 0, -39, by decide +kernel⟩
  · exact ⟨0, 4, 38, by decide +kernel⟩
  · exact ⟨1, 0, -39, by decide +kernel⟩
  · exact ⟨1, 4, 38, by decide +kernel⟩
  · exact ⟨0, 7, -37, by decide +kernel⟩
  · exact ⟨0, 5, -38, by decide +kernel⟩
  · exact ⟨0, 1, -39, by decide +kernel⟩
  · exact ⟨1, 5, -38, by decide +kernel⟩
  · exact ⟨1, 1, -39, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2271 (i : ℕ) (lo : 2271 ≤ i) (hi : i ≤ 2285) : Row i := by
  interval_cases i
  · exact ⟨3, 16, -27, by decide +kernel⟩
  · exact ⟨0, 20, 17, by decide +kernel⟩
  · exact ⟨2, 7, -37, by decide +kernel⟩
  · exact ⟨1, 20, 17, by decide +kernel⟩
  · exact ⟨2, 1, -39, by decide +kernel⟩
  · exact ⟨0, 17, 25, by decide +kernel⟩
  · exact ⟨3, 0, -39, by decide +kernel⟩
  · exact ⟨0, 11, -34, by decide +kernel⟩
  · exact ⟨2, 20, 17, by decide +kernel⟩
  · exact ⟨1, 11, -34, by decide +kernel⟩
  · exact ⟨0, 22, -7, by decide +kernel⟩
  · exact ⟨0, 15, -29, by decide +kernel⟩
  · exact ⟨0, 2, -39, by decide +kernel⟩
  · exact ⟨1, 15, -29, by decide +kernel⟩
  · exact ⟨0, 10, -35, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2286 (i : ℕ) (lo : 2286 ≤ i) (hi : i ≤ 2300) : Row i := by
  interval_cases i
  · exact ⟨5, 22, -5, by decide +kernel⟩
  · exact ⟨1, 10, -35, by decide +kernel⟩
  · exact ⟨0, 22, 7, by decide +kernel⟩
  · exact ⟨2, 15, -29, by decide +kernel⟩
  · exact ⟨0, 18, 23, by decide +kernel⟩
  · exact ⟨3, 17, 25, by decide +kernel⟩
  · exact ⟨1, 18, 23, by decide +kernel⟩
  · exact ⟨3, 11, -34, by decide +kernel⟩
  · exact ⟨4, 1, -39, by decide +kernel⟩
  · exact ⟨2, 22, 7, by decide +kernel⟩
  · exact ⟨3, 22, -7, by decide +kernel⟩
  · exact ⟨2, 18, 23, by decide +kernel⟩
  · exact ⟨3, 2, -39, by decide +kernel⟩
  · exact ⟨7, 18, 22, by decide +kernel⟩
  · exact ⟨0, 13, -32, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2301 (i : ℕ) (lo : 2301 ≤ i) (hi : i ≤ 2315) : Row i := by
  interval_cases i
  · exact ⟨0, 0, 39, by decide +kernel⟩
  · exact ⟨1, 13, -32, by decide +kernel⟩
  · exact ⟨0, 7, 37, by decide +kernel⟩
  · exact ⟨0, 9, -36, by decide +kernel⟩
  · exact ⟨0, 5, 38, by decide +kernel⟩
  · exact ⟨1, 9, -36, by decide +kernel⟩
  · exact ⟨0, 1, 39, by decide +kernel⟩
  · exact ⟨2, 0, 39, by decide +kernel⟩
  · exact ⟨1, 1, 39, by decide +kernel⟩
  · exact ⟨2, 7, 37, by decide +kernel⟩
  · exact ⟨0, 15, 29, by decide +kernel⟩
  · exact ⟨0, 11, 34, by decide +kernel⟩
  · exact ⟨1, 15, 29, by decide +kernel⟩
  · exact ⟨1, 11, 34, by decide +kernel⟩
  · exact ⟨3, 13, -32, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2316 (i : ℕ) (lo : 2316 ≤ i) (hi : i ≤ 2330) : Row i := by
  interval_cases i
  · exact ⟨0, 12, 33, by decide +kernel⟩
  · exact ⟨0, 21, 14, by decide +kernel⟩
  · exact ⟨0, 6, -38, by decide +kernel⟩
  · exact ⟨1, 21, 14, by decide +kernel⟩
  · exact ⟨0, 10, 35, by decide +kernel⟩
  · exact ⟨5, 22, -7, by decide +kernel⟩
  · exact ⟨0, 2, 39, by decide +kernel⟩
  · exact ⟨2, 12, 33, by decide +kernel⟩
  · exact ⟨1, 2, 39, by decide +kernel⟩
  · exact ⟨0, 19, 21, by decide +kernel⟩
  · exact ⟨3, 15, 29, by decide +kernel⟩
  · exact ⟨0, 17, -26, by decide +kernel⟩
  · exact ⟨0, 22, -9, by decide +kernel⟩
  · exact ⟨0, 14, -31, by decide +kernel⟩
  · exact ⟨1, 22, -9, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2331 (i : ℕ) (lo : 2331 ≤ i) (hi : i ≤ 2345) : Row i := by
  interval_cases i
  · exact ⟨1, 14, -31, by decide +kernel⟩
  · exact ⟨0, 13, 32, by decide +kernel⟩
  · exact ⟨3, 6, -38, by decide +kernel⟩
  · exact ⟨1, 13, 32, by decide +kernel⟩
  · exact ⟨0, 8, -37, by decide +kernel⟩
  · exact ⟨2, 14, -31, by decide +kernel⟩
  · exact ⟨0, 18, -24, by decide +kernel⟩
  · exact ⟨0, 16, -28, by decide +kernel⟩
  · exact ⟨1, 18, -24, by decide +kernel⟩
  · exact ⟨0, 4, -39, by decide +kernel⟩
  · exact ⟨5, 0, 39, by decide +kernel⟩
  · exact ⟨1, 4, -39, by decide +kernel⟩
  · exact ⟨3, 22, -9, by decide +kernel⟩
  · exact ⟨2, 18, -24, by decide +kernel⟩
  · exact ⟨2, 16, -28, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2346 (i : ℕ) (lo : 2346 ≤ i) (hi : i ≤ 2360) : Row i := by
  interval_cases i
  · exact ⟨0, 3, 39, by decide +kernel⟩
  · exact ⟨2, 4, -39, by decide +kernel⟩
  · exact ⟨1, 3, 39, by decide +kernel⟩
  · exact ⟨7, 20, 17, by decide +kernel⟩
  · exact ⟨3, 8, -37, by decide +kernel⟩
  · exact ⟨4, 19, 21, by decide +kernel⟩
  · exact ⟨3, 18, -24, by decide +kernel⟩
  · exact ⟨0, 17, 26, by decide +kernel⟩
  · exact ⟨4, 22, -9, by decide +kernel⟩
  · exact ⟨1, 17, 26, by decide +kernel⟩
  · exact ⟨0, 6, 38, by decide +kernel⟩
  · exact ⟨5, 21, 14, by decide +kernel⟩
  · exact ⟨1, 6, 38, by decide +kernel⟩
  · exact ⟨7, 15, -29, by decide +kernel⟩
  · exact ⟨0, 14, 31, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2361 (i : ℕ) (lo : 2361 ≤ i) (hi : i ≤ 2375) : Row i := by
  interval_cases i
  · exact ⟨0, 18, 24, by decide +kernel⟩
  · exact ⟨0, 20, -19, by decide +kernel⟩
  · exact ⟨1, 18, 24, by decide +kernel⟩
  · exact ⟨1, 20, -19, by decide +kernel⟩
  · exact ⟨5, 19, 21, by decide +kernel⟩
  · exact ⟨0, 16, 28, by decide +kernel⟩
  · exact ⟨2, 14, 31, by decide +kernel⟩
  · exact ⟨0, 19, -22, by decide +kernel⟩
  · exact ⟨2, 20, -19, by decide +kernel⟩
  · exact ⟨0, 15, -30, by decide +kernel⟩
  · exact ⟨3, 6, 38, by decide +kernel⟩
  · exact ⟨0, 8, 37, by decide +kernel⟩
  · exact ⟨2, 16, 28, by decide +kernel⟩
  · exact ⟨1, 8, 37, by decide +kernel⟩
  · exact ⟨2, 19, -22, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2376 (i : ℕ) (lo : 2376 ≤ i) (hi : i ≤ 2390) : Row i := by
  interval_cases i
  · exact ⟨3, 18, 24, by decide +kernel⟩
  · exact ⟨2, 15, -30, by decide +kernel⟩
  · exact ⟨0, 7, -38, by decide +kernel⟩
  · exact ⟨0, 4, 39, by decide +kernel⟩
  · exact ⟨0, 0, -40, by decide +kernel⟩
  · exact ⟨0, 11, -35, by decide +kernel⟩
  · exact ⟨0, 5, -39, by decide +kernel⟩
  · exact ⟨0, 12, -34, by decide +kernel⟩
  · exact ⟨1, 5, -39, by decide +kernel⟩
  · exact ⟨1, 12, -34, by decide +kernel⟩
  · exact ⟨0, 1, -40, by decide +kernel⟩
  · exact ⟨0, 22, -11, by decide +kernel⟩
  · exact ⟨1, 1, -40, by decide +kernel⟩
  · exact ⟨1, 22, -11, by decide +kernel⟩
  · exact ⟨0, 19, 22, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2391 (i : ℕ) (lo : 2391 ≤ i) (hi : i ≤ 2405) : Row i := by
  interval_cases i
  · exact ⟨0, 10, -36, by decide +kernel⟩
  · exact ⟨0, 21, -16, by decide +kernel⟩
  · exact ⟨1, 10, -36, by decide +kernel⟩
  · exact ⟨1, 21, -16, by decide +kernel⟩
  · exact ⟨3, 0, -40, by decide +kernel⟩
  · exact ⟨3, 11, -35, by decide +kernel⟩
  · exact ⟨0, 13, -33, by decide +kernel⟩
  · exact ⟨0, 22, 11, by decide +kernel⟩
  · exact ⟨1, 13, -33, by decide +kernel⟩
  · exact ⟨0, 15, 30, by decide +kernel⟩
  · exact ⟨0, 2, -40, by decide +kernel⟩
  · exact ⟨1, 15, 30, by decide +kernel⟩
  · exact ⟨1, 2, -40, by decide +kernel⟩
  · exact ⟨2, 13, -33, by decide +kernel⟩
  · exact ⟨2, 22, 11, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2406 (i : ℕ) (lo : 2406 ≤ i) (hi : i ≤ 2420) : Row i := by
  interval_cases i
  · exact ⟨0, 17, -27, by decide +kernel⟩
  · exact ⟨2, 15, 30, by decide +kernel⟩
  · exact ⟨0, 21, 16, by decide +kernel⟩
  · exact ⟨4, 12, -34, by decide +kernel⟩
  · exact ⟨0, 18, -25, by decide +kernel⟩
  · exact ⟨8, 15, 29, by decide +kernel⟩
  · exact ⟨1, 18, -25, by decide +kernel⟩
  · exact ⟨0, 9, -37, by decide +kernel⟩
  · exact ⟨7, 18, -24, by decide +kernel⟩
  · exact ⟨0, 23, 0, by decide +kernel⟩
  · exact ⟨0, 7, 38, by decide +kernel⟩
  · exact ⟨0, 12, 34, by decide +kernel⟩
  · exact ⟨1, 7, 38, by decide +kernel⟩
  · exact ⟨1, 12, 34, by decide +kernel⟩
  · exact ⟨0, 0, 40, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2421 (i : ℕ) (lo : 2421 ≤ i) (hi : i ≤ 2435) : Row i := by
  interval_cases i
  · exact ⟨0, 5, 39, by decide +kernel⟩
  · exact ⟨0, 23, 2, by decide +kernel⟩
  · exact ⟨0, 14, -32, by decide +kernel⟩
  · exact ⟨1, 23, 2, by decide +kernel⟩
  · exact ⟨0, 3, -40, by decide +kernel⟩
  · exact ⟨0, 1, 40, by decide +kernel⟩
  · exact ⟨0, 10, 36, by decide +kernel⟩
  · exact ⟨1, 1, 40, by decide +kernel⟩
  · exact ⟨1, 10, 36, by decide +kernel⟩
  · exact ⟨0, 13, 33, by decide +kernel⟩
  · exact ⟨3, 7, 38, by decide +kernel⟩
  · exact ⟨1, 13, 33, by decide +kernel⟩
  · exact ⟨0, 6, -39, by decide +kernel⟩
  · exact ⟨2, 10, 36, by decide +kernel⟩
  · exact ⟨0, 18, 25, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2436 (i : ℕ) (lo : 2436 ≤ i) (hi : i ≤ 2450) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 39, by decide +kernel⟩
  · exact ⟨0, 23, -4, by decide +kernel⟩
  · exact ⟨3, 14, -32, by decide +kernel⟩
  · exact ⟨1, 23, -4, by decide +kernel⟩
  · exact ⟨0, 20, 20, by decide +kernel⟩
  · exact ⟨0, 2, 40, by decide +kernel⟩
  · exact ⟨1, 20, 20, by decide +kernel⟩
  · exact ⟨1, 2, 40, by decide +kernel⟩
  · exact ⟨2, 23, -4, by decide +kernel⟩
  · exact ⟨3, 13, 33, by decide +kernel⟩
  · exact ⟨4, 0, 40, by decide +kernel⟩
  · exact ⟨0, 8, -38, by decide +kernel⟩
  · exact ⟨2, 2, 40, by decide +kernel⟩
  · exact ⟨1, 8, -38, by decide +kernel⟩
  · exact ⟨0, 9, 37, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2151 ≤ i) (hi : i ≤ 2450) : Row i := by
  by_cases hb2151 : i ≤ 2165
  · exact cases2151 i (by omega) hb2151
  by_cases hb2166 : i ≤ 2180
  · exact cases2166 i (by omega) hb2166
  by_cases hb2181 : i ≤ 2195
  · exact cases2181 i (by omega) hb2181
  by_cases hb2196 : i ≤ 2210
  · exact cases2196 i (by omega) hb2196
  by_cases hb2211 : i ≤ 2225
  · exact cases2211 i (by omega) hb2211
  by_cases hb2226 : i ≤ 2240
  · exact cases2226 i (by omega) hb2226
  by_cases hb2241 : i ≤ 2255
  · exact cases2241 i (by omega) hb2241
  by_cases hb2256 : i ≤ 2270
  · exact cases2256 i (by omega) hb2256
  by_cases hb2271 : i ≤ 2285
  · exact cases2271 i (by omega) hb2271
  by_cases hb2286 : i ≤ 2300
  · exact cases2286 i (by omega) hb2286
  by_cases hb2301 : i ≤ 2315
  · exact cases2301 i (by omega) hb2301
  by_cases hb2316 : i ≤ 2330
  · exact cases2316 i (by omega) hb2316
  by_cases hb2331 : i ≤ 2345
  · exact cases2331 i (by omega) hb2331
  by_cases hb2346 : i ≤ 2360
  · exact cases2346 i (by omega) hb2346
  by_cases hb2361 : i ≤ 2375
  · exact cases2361 i (by omega) hb2361
  by_cases hb2376 : i ≤ 2390
  · exact cases2376 i (by omega) hb2376
  by_cases hb2391 : i ≤ 2405
  · exact cases2391 i (by omega) hb2391
  by_cases hb2406 : i ≤ 2420
  · exact cases2406 i (by omega) hb2406
  by_cases hb2421 : i ≤ 2435
  · exact cases2421 i (by omega) hb2421
  exact cases2436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a256855_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
