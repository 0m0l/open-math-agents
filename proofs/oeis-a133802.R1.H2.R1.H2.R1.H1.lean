import OMAReductions.R_oeis_a133802_R1_H2_R1_H2_R1

-- Both summands come with a prime neighbor at distance four.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ p q : ℕ, (p.Prime ∧ ((p+4).Prime ∨ (4 < p ∧ (p-4).Prime))) ∧ (q.Prime ∧ ((q+4).Prime ∨ (4 < q ∧ (q-4).Prime))) ∧ n = p + q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5201 (i : ℕ) (lo : 5201 ≤ i) (hi : i ≤ 5210) : Row i := by
  interval_cases i
  · exact ⟨131, 10271, by norm_num⟩
  · exact ⟨67, 10337, by norm_num⟩
  · exact ⟨163, 10243, by norm_num⟩
  · exact ⟨71, 10337, by norm_num⟩
  · exact ⟨163, 10247, by norm_num⟩
  · exact ⟨79, 10333, by norm_num⟩
  · exact ⟨167, 10247, by norm_num⟩
  · exact ⟨79, 10337, by norm_num⟩
  · exact ⟨1489, 8929, by norm_num⟩
  · exact ⟨83, 10337, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5211 (i : ℕ) (lo : 5211 ≤ i) (hi : i ≤ 5220) : Row i := by
  interval_cases i
  · exact ⟨1489, 8933, by norm_num⟩
  · exact ⟨877, 9547, by norm_num⟩
  · exact ⟨1493, 8933, by norm_num⟩
  · exact ⟨877, 9551, by norm_num⟩
  · exact ⟨97, 10333, by norm_num⟩
  · exact ⟨3, 10429, by norm_num⟩
  · exact ⟨97, 10337, by norm_num⟩
  · exact ⟨3, 10433, by norm_num⟩
  · exact ⟨101, 10337, by norm_num⟩
  · exact ⟨7, 10433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5221 (i : ℕ) (lo : 5221 ≤ i) (hi : i ≤ 5230) : Row i := by
  interval_cases i
  · exact ⟨13, 10429, by norm_num⟩
  · exact ⟨11, 10433, by norm_num⟩
  · exact ⟨13, 10433, by norm_num⟩
  · exact ⟨19, 10429, by norm_num⟩
  · exact ⟨17, 10433, by norm_num⟩
  · exact ⟨19, 10433, by norm_num⟩
  · exact ⟨277, 10177, by norm_num⟩
  · exact ⟨3, 10453, by norm_num⟩
  · exact ⟨277, 10181, by norm_num⟩
  · exact ⟨3, 10457, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5231 (i : ℕ) (lo : 5231 ≤ i) (hi : i ≤ 5240) : Row i := by
  interval_cases i
  · exact ⟨3, 10459, by norm_num⟩
  · exact ⟨7, 10457, by norm_num⟩
  · exact ⟨3, 10463, by norm_num⟩
  · exact ⟨11, 10457, by norm_num⟩
  · exact ⟨7, 10463, by norm_num⟩
  · exact ⟨13, 10459, by norm_num⟩
  · exact ⟨11, 10463, by norm_num⟩
  · exact ⟨13, 10463, by norm_num⟩
  · exact ⟨19, 10459, by norm_num⟩
  · exact ⟨17, 10463, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5241 (i : ℕ) (lo : 5241 ≤ i) (hi : i ≤ 5250) : Row i := by
  interval_cases i
  · exact ⟨19, 10463, by norm_num⟩
  · exact ⟨307, 10177, by norm_num⟩
  · exact ⟨23, 10463, by norm_num⟩
  · exact ⟨307, 10181, by norm_num⟩
  · exact ⟨37, 10453, by norm_num⟩
  · exact ⟨311, 10181, by norm_num⟩
  · exact ⟨37, 10457, by norm_num⟩
  · exact ⟨37, 10459, by norm_num⟩
  · exact ⟨41, 10457, by norm_num⟩
  · exact ⟨37, 10463, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5251 (i : ℕ) (lo : 5251 ≤ i) (hi : i ≤ 5260) : Row i := by
  interval_cases i
  · exact ⟨43, 10459, by norm_num⟩
  · exact ⟨41, 10463, by norm_num⟩
  · exact ⟨43, 10463, by norm_num⟩
  · exact ⟨79, 10429, by norm_num⟩
  · exact ⟨47, 10463, by norm_num⟩
  · exact ⟨79, 10433, by norm_num⟩
  · exact ⟨967, 9547, by norm_num⟩
  · exact ⟨83, 10433, by norm_num⟩
  · exact ⟨967, 9551, by norm_num⟩
  · exact ⟨67, 10453, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5261 (i : ℕ) (lo : 5261 ≤ i) (hi : i ≤ 5270) : Row i := by
  interval_cases i
  · exact ⟨971, 9551, by norm_num⟩
  · exact ⟨67, 10457, by norm_num⟩
  · exact ⟨67, 10459, by norm_num⟩
  · exact ⟨71, 10457, by norm_num⟩
  · exact ⟨67, 10463, by norm_num⟩
  · exact ⟨79, 10453, by norm_num⟩
  · exact ⟨71, 10463, by norm_num⟩
  · exact ⟨79, 10457, by norm_num⟩
  · exact ⟨79, 10459, by norm_num⟩
  · exact ⟨83, 10457, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5271 (i : ℕ) (lo : 5271 ≤ i) (hi : i ≤ 5280) : Row i := by
  interval_cases i
  · exact ⟨79, 10463, by norm_num⟩
  · exact ⟨277, 10267, by norm_num⟩
  · exact ⟨83, 10463, by norm_num⟩
  · exact ⟨277, 10271, by norm_num⟩
  · exact ⟨97, 10453, by norm_num⟩
  · exact ⟨281, 10271, by norm_num⟩
  · exact ⟨97, 10457, by norm_num⟩
  · exact ⟨97, 10459, by norm_num⟩
  · exact ⟨101, 10457, by norm_num⟩
  · exact ⟨97, 10463, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5281 (i : ℕ) (lo : 5281 ≤ i) (hi : i ≤ 5290) : Row i := by
  interval_cases i
  · exact ⟨103, 10459, by norm_num⟩
  · exact ⟨101, 10463, by norm_num⟩
  · exact ⟨103, 10463, by norm_num⟩
  · exact ⟨109, 10459, by norm_num⟩
  · exact ⟨107, 10463, by norm_num⟩
  · exact ⟨109, 10463, by norm_num⟩
  · exact ⟨307, 10267, by norm_num⟩
  · exact ⟨113, 10463, by norm_num⟩
  · exact ⟨307, 10271, by norm_num⟩
  · exact ⟨127, 10453, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5291 (i : ℕ) (lo : 5291 ≤ i) (hi : i ≤ 5300) : Row i := by
  interval_cases i
  · exact ⟨311, 10271, by norm_num⟩
  · exact ⟨127, 10457, by norm_num⟩
  · exact ⟨127, 10459, by norm_num⟩
  · exact ⟨131, 10457, by norm_num⟩
  · exact ⟨127, 10463, by norm_num⟩
  · exact ⟨163, 10429, by norm_num⟩
  · exact ⟨131, 10463, by norm_num⟩
  · exact ⟨163, 10433, by norm_num⟩
  · exact ⟨439, 10159, by norm_num⟩
  · exact ⟨3, 10597, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5301 (i : ℕ) (lo : 5301 ≤ i) (hi : i ≤ 5310) : Row i := by
  interval_cases i
  · exact ⟨439, 10163, by norm_num⟩
  · exact ⟨3, 10601, by norm_num⟩
  · exact ⟨443, 10163, by norm_num⟩
  · exact ⟨7, 10601, by norm_num⟩
  · exact ⟨13, 10597, by norm_num⟩
  · exact ⟨11, 10601, by norm_num⟩
  · exact ⟨13, 10601, by norm_num⟩
  · exact ⟨19, 10597, by norm_num⟩
  · exact ⟨17, 10601, by norm_num⟩
  · exact ⟨19, 10601, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5311 (i : ℕ) (lo : 5311 ≤ i) (hi : i ≤ 5320) : Row i := by
  interval_cases i
  · exact ⟨163, 10459, by norm_num⟩
  · exact ⟨23, 10601, by norm_num⟩
  · exact ⟨163, 10463, by norm_num⟩
  · exact ⟨1009, 9619, by norm_num⟩
  · exact ⟨3, 10627, by norm_num⟩
  · exact ⟨1009, 9623, by norm_num⟩
  · exact ⟨3, 10631, by norm_num⟩
  · exact ⟨1013, 9623, by norm_num⟩
  · exact ⟨7, 10631, by norm_num⟩
  · exact ⟨13, 10627, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5321 (i : ℕ) (lo : 5321 ≤ i) (hi : i ≤ 5330) : Row i := by
  interval_cases i
  · exact ⟨11, 10631, by norm_num⟩
  · exact ⟨13, 10631, by norm_num⟩
  · exact ⟨19, 10627, by norm_num⟩
  · exact ⟨17, 10631, by norm_num⟩
  · exact ⟨19, 10631, by norm_num⟩
  · exact ⟨193, 10459, by norm_num⟩
  · exact ⟨23, 10631, by norm_num⟩
  · exact ⟨193, 10463, by norm_num⟩
  · exact ⟨229, 10429, by norm_num⟩
  · exact ⟨197, 10463, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5331 (i : ℕ) (lo : 5331 ≤ i) (hi : i ≤ 5340) : Row i := by
  interval_cases i
  · exact ⟨229, 10433, by norm_num⟩
  · exact ⟨37, 10627, by norm_num⟩
  · exact ⟨3, 10663, by norm_num⟩
  · exact ⟨37, 10631, by norm_num⟩
  · exact ⟨3, 10667, by norm_num⟩
  · exact ⟨41, 10631, by norm_num⟩
  · exact ⟨7, 10667, by norm_num⟩
  · exact ⟨13, 10663, by norm_num⟩
  · exact ⟨11, 10667, by norm_num⟩
  · exact ⟨13, 10667, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5341 (i : ℕ) (lo : 5341 ≤ i) (hi : i ≤ 5350) : Row i := by
  interval_cases i
  · exact ⟨19, 10663, by norm_num⟩
  · exact ⟨17, 10667, by norm_num⟩
  · exact ⟨19, 10667, by norm_num⟩
  · exact ⟨229, 10459, by norm_num⟩
  · exact ⟨3, 10687, by norm_num⟩
  · exact ⟨229, 10463, by norm_num⟩
  · exact ⟨3, 10691, by norm_num⟩
  · exact ⟨233, 10463, by norm_num⟩
  · exact ⟨7, 10691, by norm_num⟩
  · exact ⟨13, 10687, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 5201 ≤ i) (hi : i ≤ 5350) : Row i := by
  by_cases hb5201 : i ≤ 5210
  · exact cases5201 i (by omega) hb5201
  by_cases hb5211 : i ≤ 5220
  · exact cases5211 i (by omega) hb5211
  by_cases hb5221 : i ≤ 5230
  · exact cases5221 i (by omega) hb5221
  by_cases hb5231 : i ≤ 5240
  · exact cases5231 i (by omega) hb5231
  by_cases hb5241 : i ≤ 5250
  · exact cases5241 i (by omega) hb5241
  by_cases hb5251 : i ≤ 5260
  · exact cases5251 i (by omega) hb5251
  by_cases hb5261 : i ≤ 5270
  · exact cases5261 i (by omega) hb5261
  by_cases hb5271 : i ≤ 5280
  · exact cases5271 i (by omega) hb5271
  by_cases hb5281 : i ≤ 5290
  · exact cases5281 i (by omega) hb5281
  by_cases hb5291 : i ≤ 5300
  · exact cases5291 i (by omega) hb5291
  by_cases hb5301 : i ≤ 5310
  · exact cases5301 i (by omega) hb5301
  by_cases hb5311 : i ≤ 5320
  · exact cases5311 i (by omega) hb5311
  by_cases hb5321 : i ≤ 5330
  · exact cases5321 i (by omega) hb5321
  by_cases hb5331 : i ≤ 5340
  · exact cases5331 i (by omega) hb5331
  exact cases5341 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a133802_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j,hj⟩ := he
  have he : n = 2 * (n / 2) := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
