import OMAReductions.R_mse_1464339_R1_H2_R1_H2_R1

-- Prime witnesses indexed by odd candidates.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2*i+1
  n.Prime → ∃ q : ℕ, q.Prime ∧ ((n-1)*q-1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25000 (i : ℕ) (lo : 25000 ≤ i) (hi : i ≤ 25009) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25010 (i : ℕ) (lo : 25010 ≤ i) (hi : i ≤ 25019) : Row i := by
  interval_cases i
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25020 (i : ℕ) (lo : 25020 ≤ i) (hi : i ≤ 25029) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25030 (i : ℕ) (lo : 25030 ≤ i) (hi : i ≤ 25039) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25040 (i : ℕ) (lo : 25040 ≤ i) (hi : i ≤ 25049) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨53, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25050 (i : ℕ) (lo : 25050 ≤ i) (hi : i ≤ 25059) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25060 (i : ℕ) (lo : 25060 ≤ i) (hi : i ≤ 25069) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25070 (i : ℕ) (lo : 25070 ≤ i) (hi : i ≤ 25079) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25080 (i : ℕ) (lo : 25080 ≤ i) (hi : i ≤ 25089) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25090 (i : ℕ) (lo : 25090 ≤ i) (hi : i ≤ 25099) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25100 (i : ℕ) (lo : 25100 ≤ i) (hi : i ≤ 25109) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25110 (i : ℕ) (lo : 25110 ≤ i) (hi : i ≤ 25119) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25120 (i : ℕ) (lo : 25120 ≤ i) (hi : i ≤ 25129) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25130 (i : ℕ) (lo : 25130 ≤ i) (hi : i ≤ 25139) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25140 (i : ℕ) (lo : 25140 ≤ i) (hi : i ≤ 25149) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25150 (i : ℕ) (lo : 25150 ≤ i) (hi : i ≤ 25159) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25160 (i : ℕ) (lo : 25160 ≤ i) (hi : i ≤ 25169) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25170 (i : ℕ) (lo : 25170 ≤ i) (hi : i ≤ 25179) : Row i := by
  interval_cases i
  · exact fun _ => ⟨31, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25180 (i : ℕ) (lo : 25180 ≤ i) (hi : i ≤ 25189) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25190 (i : ℕ) (lo : 25190 ≤ i) (hi : i ≤ 25199) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25200 (i : ℕ) (lo : 25200 ≤ i) (hi : i ≤ 25209) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25210 (i : ℕ) (lo : 25210 ≤ i) (hi : i ≤ 25219) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25220 (i : ℕ) (lo : 25220 ≤ i) (hi : i ≤ 25229) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25230 (i : ℕ) (lo : 25230 ≤ i) (hi : i ≤ 25239) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases25240 (i : ℕ) (lo : 25240 ≤ i) (hi : i ≤ 25249) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 25000 ≤ i) (hi : i ≤ 25249) : Row i := by
  by_cases hb25000 : i ≤ 25009
  · exact cases25000 i (by omega) hb25000
  by_cases hb25010 : i ≤ 25019
  · exact cases25010 i (by omega) hb25010
  by_cases hb25020 : i ≤ 25029
  · exact cases25020 i (by omega) hb25020
  by_cases hb25030 : i ≤ 25039
  · exact cases25030 i (by omega) hb25030
  by_cases hb25040 : i ≤ 25049
  · exact cases25040 i (by omega) hb25040
  by_cases hb25050 : i ≤ 25059
  · exact cases25050 i (by omega) hb25050
  by_cases hb25060 : i ≤ 25069
  · exact cases25060 i (by omega) hb25060
  by_cases hb25070 : i ≤ 25079
  · exact cases25070 i (by omega) hb25070
  by_cases hb25080 : i ≤ 25089
  · exact cases25080 i (by omega) hb25080
  by_cases hb25090 : i ≤ 25099
  · exact cases25090 i (by omega) hb25090
  by_cases hb25100 : i ≤ 25109
  · exact cases25100 i (by omega) hb25100
  by_cases hb25110 : i ≤ 25119
  · exact cases25110 i (by omega) hb25110
  by_cases hb25120 : i ≤ 25129
  · exact cases25120 i (by omega) hb25120
  by_cases hb25130 : i ≤ 25139
  · exact cases25130 i (by omega) hb25130
  by_cases hb25140 : i ≤ 25149
  · exact cases25140 i (by omega) hb25140
  by_cases hb25150 : i ≤ 25159
  · exact cases25150 i (by omega) hb25150
  by_cases hb25160 : i ≤ 25169
  · exact cases25160 i (by omega) hb25160
  by_cases hb25170 : i ≤ 25179
  · exact cases25170 i (by omega) hb25170
  by_cases hb25180 : i ≤ 25189
  · exact cases25180 i (by omega) hb25180
  by_cases hb25190 : i ≤ 25199
  · exact cases25190 i (by omega) hb25190
  by_cases hb25200 : i ≤ 25209
  · exact cases25200 i (by omega) hb25200
  by_cases hb25210 : i ≤ 25219
  · exact cases25210 i (by omega) hb25210
  by_cases hb25220 : i ≤ 25229
  · exact cases25220 i (by omega) hb25220
  by_cases hb25230 : i ≤ 25239
  · exact cases25230 i (by omega) hb25230
  exact cases25240 i (by omega) hi

theorem OMA.solution : OMA.R_mse_1464339_R1_H2_R1_H2_R1.H1 := by
  intro n hp hl hh
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [show 2*(n/2)+1 = n by omega] at h
  exact h hp
