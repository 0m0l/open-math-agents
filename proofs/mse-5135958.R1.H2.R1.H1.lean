import OMAReductions.R_mse_5135958_R1_H2_R1

-- Only twin-prime centers in the specified residue classes need witnesses.
open OMA.S_mse_5135958

private abbrev Row (i : ℕ) : Prop :=
  let k := i
  (k % 5 = 2 ∨ k % 5 = 3) → (6 * k - 1).Prime → (6 * k + 1).Prime → ∃ n : ℕ, InT n ∧ 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2 (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 16) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨23, by norm_num [InT]⟩
  · exact fun _ _ _ => ⟨52, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨283, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨850, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17 (i : ℕ) (lo : 17 ≤ i) (hi : i ≤ 31) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨1712, by norm_num [InT]⟩
  · exact fun _ _ _ => ⟨1915, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨3152, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases32 (i : ℕ) (lo : 32 ≤ i) (hi : i ≤ 46) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨6088, by norm_num [InT]⟩
  · exact fun _ _ _ => ⟨6487, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨8620, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases47 (i : ℕ) (lo : 47 ≤ i) (hi : i ≤ 61) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨13163, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨16123, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨20115, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases62 (i : ℕ) (lo : 62 ≤ i) (hi : i ≤ 76) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨30970, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases77 (i : ℕ) (lo : 77 ≤ i) (hi : i ≤ 91) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨35445, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨45250, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases92 (i : ℕ) (lo : 92 ≤ i) (hi : i ≤ 106) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨63473, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases107 (i : ℕ) (lo : 107 ≤ i) (hi : i ≤ 121) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨68500, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases122 (i : ℕ) (lo : 122 ≤ i) (hi : i ≤ 136) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases137 (i : ℕ) (lo : 137 ≤ i) (hi : i ≤ 151) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨112343, by norm_num [InT]⟩
  · exact fun _ _ _ => ⟨114020, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨122412, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨129363, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases152 (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 166) : Row i := by
  interval_cases i
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases167 (i : ℕ) (lo : 167 ≤ i) (hi : i ≤ 181) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨177163, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨187652, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases182 (i : ℕ) (lo : 182 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨198415, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨220825, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 211) : Row i := by
  interval_cases i
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases212 (i : ℕ) (lo : 212 ≤ i) (hi : i ≤ 226) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨271807, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨282138, by norm_num [InT]⟩
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases227 (i : ℕ) (lo : 227 ≤ i) (hi : i ≤ 241) : Row i := by
  interval_cases i
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨339390, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases242 (i : ℕ) (lo : 242 ≤ i) (hi : i ≤ 256) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨350903, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨365570, by norm_num [InT]⟩
  · exact fun _ _ _ => ⟨368543, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases257 (i : ℕ) (lo : 257 ≤ i) (hi : i ≤ 271) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨430435, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases272 (i : ℕ) (lo : 272 ≤ i) (hi : i ≤ 286) : Row i := by
  interval_cases i
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨463152, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨479985, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases287 (i : ℕ) (lo : 287 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨493650, by norm_num [InT]⟩
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => fun h => absurd h (by norm_num)
  · exact fun _ _ _ => ⟨532245, by norm_num [InT]⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 300) : Row i := by
  by_cases hb2 : i ≤ 16
  · exact cases2 i (by omega) hb2
  by_cases hb17 : i ≤ 31
  · exact cases17 i (by omega) hb17
  by_cases hb32 : i ≤ 46
  · exact cases32 i (by omega) hb32
  by_cases hb47 : i ≤ 61
  · exact cases47 i (by omega) hb47
  by_cases hb62 : i ≤ 76
  · exact cases62 i (by omega) hb62
  by_cases hb77 : i ≤ 91
  · exact cases77 i (by omega) hb77
  by_cases hb92 : i ≤ 106
  · exact cases92 i (by omega) hb92
  by_cases hb107 : i ≤ 121
  · exact cases107 i (by omega) hb107
  by_cases hb122 : i ≤ 136
  · exact cases122 i (by omega) hb122
  by_cases hb137 : i ≤ 151
  · exact cases137 i (by omega) hb137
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
  by_cases hb242 : i ≤ 256
  · exact cases242 i (by omega) hb242
  by_cases hb257 : i ≤ 271
  · exact cases257 i (by omega) hb257
  by_cases hb272 : i ≤ 286
  · exact cases272 i (by omega) hb272
  exact cases287 i (by omega) hi

theorem OMA.solution : OMA.R_mse_5135958_R1_H2_R1.H1 := by
  intro k hl hu
  exact allCases k hl hu
