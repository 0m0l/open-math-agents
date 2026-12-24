import OMAReductions.R_oeis_a291191_R2_H4_R1_H2_R1

-- A finite list of witnesses.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 172) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 3, 2, 12, by norm_num⟩
  · exact fun _ => ⟨4, 1, 1, 12, by norm_num⟩
  · exact fun _ => ⟨4, 5, 1, 11, by norm_num⟩
  · exact fun _ => ⟨0, 8, 0, 10, by norm_num⟩
  · exact fun _ => ⟨4, 2, 1, 12, by norm_num⟩
  · exact fun _ => ⟨8, 1, 1, 10, by norm_num⟩
  · exact fun _ => ⟨6, 1, 3, 11, by norm_num⟩
  · exact fun _ => ⟨4, 2, 2, 12, by norm_num⟩
  · exact fun _ => ⟨0, 0, 0, 13, by norm_num⟩
  · exact fun _ => ⟨0, 1, 0, 13, by norm_num⟩
  · exact fun _ => ⟨1, 0, 1, 13, by norm_num⟩
  · exact fun _ => ⟨8, 2, 2, 10, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases173 (i : ℕ) (lo : 173 ≤ i) (hi : i ≤ 184) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 2, 0, 13, by norm_num⟩
  · exact fun _ => ⟨1, 0, 2, 13, by norm_num⟩
  · exact fun _ => ⟨2, 1, 1, 13, by norm_num⟩
  · exact fun _ => ⟨6, 6, 2, 10, by norm_num⟩
  · exact fun _ => ⟨4, 4, 1, 12, by norm_num⟩
  · exact fun _ => ⟨2, 2, 1, 13, by norm_num⟩
  · exact fun _ => ⟨3, 0, 1, 13, by norm_num⟩
  · exact fun _ => ⟨4, 4, 2, 12, by norm_num⟩
  · exact fun _ => ⟨2, 2, 2, 13, by norm_num⟩
  · exact fun _ => ⟨6, 1, 1, 12, by norm_num⟩
  · exact fun _ => ⟨2, 1, 3, 13, by norm_num⟩
  · exact fun _ => ⟨8, 4, 2, 10, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases185 (i : ℕ) (lo : 185 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 4, 0, 13, by norm_num⟩
  · exact fun _ => ⟨2, 3, 2, 13, by norm_num⟩
  · exact fun _ => ⟨4, 1, 1, 13, by norm_num⟩
  · exact fun _ => ⟨6, 2, 2, 12, by norm_num⟩
  · exact fun _ => ⟨6, 4, 4, 11, by norm_num⟩
  · exact fun _ => ⟨4, 2, 1, 13, by norm_num⟩
  · exact fun _ => ⟨10, 1, 3, 9, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨4, 2, 2, 13, by norm_num⟩
  · exact fun _ => ⟨6, 6, 1, 11, by norm_num⟩
  · exact fun _ => ⟨5, 0, 1, 13, by norm_num⟩
  · exact fun _ => ⟨0, 0, 0, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 208) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 14, by norm_num⟩
  · exact fun _ => ⟨1, 0, 1, 14, by norm_num⟩
  · exact fun _ => ⟨2, 5, 1, 13, by norm_num⟩
  · exact fun _ => ⟨0, 2, 0, 14, by norm_num⟩
  · exact fun _ => ⟨1, 0, 2, 14, by norm_num⟩
  · exact fun _ => ⟨2, 1, 1, 14, by norm_num⟩
  · exact fun _ => ⟨5, 0, 3, 13, by norm_num⟩
  · exact fun _ => ⟨10, 8, 6, 2, by norm_num⟩
  · exact fun _ => ⟨2, 2, 1, 14, by norm_num⟩
  · exact fun _ => ⟨3, 0, 1, 14, by norm_num⟩
  · exact fun _ => ⟨6, 1, 1, 13, by norm_num⟩
  · exact fun _ => ⟨2, 2, 2, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases209 (i : ℕ) (lo : 209 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact fun _ => ⟨6, 6, 4, 11, by norm_num⟩
  · exact fun _ => ⟨2, 1, 3, 14, by norm_num⟩
  · exact fun _ => ⟨4, 5, 1, 13, by norm_num⟩
  · exact fun _ => ⟨0, 4, 0, 14, by norm_num⟩
  · exact fun _ => ⟨2, 3, 2, 14, by norm_num⟩
  · exact fun _ => ⟨4, 1, 1, 14, by norm_num⟩
  · exact fun _ => ⟨6, 1, 3, 13, by norm_num⟩
  · exact fun _ => ⟨8, 2, 2, 12, by norm_num⟩
  · exact fun _ => ⟨4, 2, 1, 14, by norm_num⟩
  · exact fun _ => ⟨6, 3, 2, 13, by norm_num⟩
  · exact fun _ => ⟨8, 5, 3, 11, by norm_num⟩
  · exact fun _ => ⟨4, 2, 2, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 232) : Row i := by
  interval_cases i
  · exact fun _ => ⟨6, 5, 4, 12, by norm_num⟩
  · exact fun _ => ⟨5, 0, 1, 14, by norm_num⟩
  · exact fun _ => ⟨10, 1, 1, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 0, 0, 15, by norm_num⟩
  · exact fun _ => ⟨0, 1, 0, 15, by norm_num⟩
  · exact fun _ => ⟨1, 0, 1, 15, by norm_num⟩
  · exact fun _ => ⟨8, 4, 2, 12, by norm_num⟩
  · exact fun _ => ⟨0, 2, 0, 15, by norm_num⟩
  · exact fun _ => ⟨1, 0, 2, 15, by norm_num⟩
  · exact fun _ => ⟨2, 1, 1, 15, by norm_num⟩
  · exact fun _ => ⟨4, 4, 2, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases233 (i : ℕ) (lo : 233 ≤ i) (hi : i ≤ 244) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, 4, 3, 12, by norm_num⟩
  · exact fun _ => ⟨2, 2, 1, 15, by norm_num⟩
  · exact fun _ => ⟨3, 0, 1, 15, by norm_num⟩
  · exact fun _ => ⟨8, 6, 6, 10, by norm_num⟩
  · exact fun _ => ⟨2, 2, 2, 15, by norm_num⟩
  · exact fun _ => ⟨4, 5, 1, 14, by norm_num⟩
  · exact fun _ => ⟨2, 1, 3, 15, by norm_num⟩
  · exact fun _ => ⟨6, 2, 2, 14, by norm_num⟩
  · exact fun _ => ⟨0, 4, 0, 15, by norm_num⟩
  · exact fun _ => ⟨2, 3, 2, 15, by norm_num⟩
  · exact fun _ => ⟨4, 1, 1, 15, by norm_num⟩
  · exact fun _ => ⟨4, 4, 4, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases245 (i : ℕ) (lo : 245 ≤ i) (hi : i ≤ 256) : Row i := by
  interval_cases i
  · exact fun _ => ⟨6, 3, 2, 14, by norm_num⟩
  · exact fun _ => ⟨4, 2, 1, 15, by norm_num⟩
  · exact fun _ => ⟨2, 5, 7, 13, by norm_num⟩
  · exact fun _ => ⟨12, 8, 6, 2, by norm_num⟩
  · exact fun _ => ⟨4, 2, 2, 15, by norm_num⟩
  · exact fun _ => ⟨6, 6, 3, 13, by norm_num⟩
  · exact fun _ => ⟨5, 0, 1, 15, by norm_num⟩
  · exact fun _ => ⟨4, 6, 2, 14, by norm_num⟩
  · exact fun _ => ⟨8, 4, 2, 13, by norm_num⟩
  · exact fun _ => ⟨4, 3, 2, 15, by norm_num⟩
  · exact fun _ => ⟨2, 5, 1, 15, by norm_num⟩
  · exact fun h => absurd (by norm_num) h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases257 (i : ℕ) (lo : 257 ≤ i) (hi : i ≤ 268) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 16, by norm_num⟩
  · exact fun _ => ⟨1, 0, 1, 16, by norm_num⟩
  · exact fun _ => ⟨5, 0, 3, 15, by norm_num⟩
  · exact fun _ => ⟨0, 2, 0, 16, by norm_num⟩
  · exact fun _ => ⟨1, 0, 2, 16, by norm_num⟩
  · exact fun _ => ⟨2, 1, 1, 16, by norm_num⟩
  · exact fun _ => ⟨6, 1, 1, 15, by norm_num⟩
  · exact fun _ => ⟨6, 4, 4, 14, by norm_num⟩
  · exact fun _ => ⟨2, 2, 1, 16, by norm_num⟩
  · exact fun _ => ⟨3, 0, 1, 16, by norm_num⟩
  · exact fun _ => ⟨4, 5, 1, 15, by norm_num⟩
  · exact fun _ => ⟨2, 2, 2, 16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases269 (i : ℕ) (lo : 269 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact fun _ => ⟨6, 2, 2, 15, by norm_num⟩
  · exact fun _ => ⟨2, 1, 3, 16, by norm_num⟩
  · exact fun _ => ⟨6, 1, 3, 15, by norm_num⟩
  · exact fun _ => ⟨0, 4, 0, 16, by norm_num⟩
  · exact fun _ => ⟨2, 3, 2, 16, by norm_num⟩
  · exact fun _ => ⟨4, 1, 1, 16, by norm_num⟩
  · exact fun _ => ⟨12, 3, 1, 11, by norm_num⟩
  · exact fun _ => ⟨10, 4, 4, 12, by norm_num⟩
  · exact fun _ => ⟨4, 2, 1, 16, by norm_num⟩
  · exact fun _ => ⟨6, 4, 1, 15, by norm_num⟩
  · exact fun _ => ⟨10, 1, 3, 13, by norm_num⟩
  · exact fun _ => ⟨4, 2, 2, 16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 292) : Row i := by
  interval_cases i
  · exact fun _ => ⟨4, 6, 2, 15, by norm_num⟩
  · exact fun _ => ⟨5, 0, 1, 16, by norm_num⟩
  · exact fun _ => ⟨7, 0, 3, 15, by norm_num⟩
  · exact fun _ => ⟨6, 6, 4, 14, by norm_num⟩
  · exact fun _ => ⟨4, 3, 2, 16, by norm_num⟩
  · exact fun _ => ⟨2, 5, 1, 16, by norm_num⟩
  · exact fun _ => ⟨6, 5, 1, 15, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 0, 0, 17, by norm_num⟩
  · exact fun _ => ⟨0, 1, 0, 17, by norm_num⟩
  · exact fun _ => ⟨1, 0, 1, 17, by norm_num⟩
  · exact fun _ => ⟨4, 4, 2, 16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases293 (i : ℕ) (lo : 293 ≤ i) (hi : i ≤ 304) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 2, 0, 17, by norm_num⟩
  · exact fun _ => ⟨1, 0, 2, 17, by norm_num⟩
  · exact fun _ => ⟨2, 1, 1, 17, by norm_num⟩
  · exact fun _ => ⟨12, 6, 4, 10, by norm_num⟩
  · exact fun _ => ⟨6, 1, 2, 16, by norm_num⟩
  · exact fun _ => ⟨2, 2, 1, 17, by norm_num⟩
  · exact fun _ => ⟨3, 0, 1, 17, by norm_num⟩
  · exact fun _ => ⟨6, 2, 2, 16, by norm_num⟩
  · exact fun _ => ⟨2, 2, 2, 17, by norm_num⟩
  · exact fun _ => ⟨6, 1, 3, 16, by norm_num⟩
  · exact fun _ => ⟨2, 1, 3, 17, by norm_num⟩
  · exact fun _ => ⟨4, 4, 4, 16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases305 (i : ℕ) (lo : 305 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 4, 0, 17, by norm_num⟩
  · exact fun _ => ⟨2, 3, 2, 17, by norm_num⟩
  · exact fun _ => ⟨4, 1, 1, 17, by norm_num⟩
  · exact fun _ => ⟨12, 8, 6, 8, by norm_num⟩
  · exact fun _ => ⟨6, 4, 1, 16, by norm_num⟩
  · exact fun _ => ⟨4, 2, 1, 17, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 310) : Row i := by
  by_cases hb161 : i ≤ 172
  · exact cases161 i (by omega) hb161
  by_cases hb173 : i ≤ 184
  · exact cases173 i (by omega) hb173
  by_cases hb185 : i ≤ 196
  · exact cases185 i (by omega) hb185
  by_cases hb197 : i ≤ 208
  · exact cases197 i (by omega) hb197
  by_cases hb209 : i ≤ 220
  · exact cases209 i (by omega) hb209
  by_cases hb221 : i ≤ 232
  · exact cases221 i (by omega) hb221
  by_cases hb233 : i ≤ 244
  · exact cases233 i (by omega) hb233
  by_cases hb245 : i ≤ 256
  · exact cases245 i (by omega) hb245
  by_cases hb257 : i ≤ 268
  · exact cases257 i (by omega) hb257
  by_cases hb269 : i ≤ 280
  · exact cases269 i (by omega) hb269
  by_cases hb281 : i ≤ 292
  · exact cases281 i (by omega) hb281
  by_cases hb293 : i ≤ 304
  · exact cases293 i (by omega) hb293
  exact cases305 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a291191_R2_H4_R1_H2_R1.H1 := by
  intro n hl hu _
  exact allCases n (by omega) hu
