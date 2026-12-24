import OMAReductions.R_OeisA237720_conjecture_1_R2_H2_R1_H2_R1

-- Primes strictly between consecutive squares.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ^ 2 < p ∧ p < (i + 1) ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 160) : Row i := by
  interval_cases i
  · exact ⟨22807, by norm_num, by decide, by norm_num⟩
  · exact ⟨23117, by norm_num, by decide, by norm_num⟩
  · exact ⟨23417, by norm_num, by decide, by norm_num⟩
  · exact ⟨23719, by norm_num, by decide, by norm_num⟩
  · exact ⟨24029, by norm_num, by decide, by norm_num⟩
  · exact ⟨24337, by norm_num, by decide, by norm_num⟩
  · exact ⟨24659, by norm_num, by decide, by norm_num⟩
  · exact ⟨24967, by norm_num, by decide, by norm_num⟩
  · exact ⟨25301, by norm_num, by decide, by norm_num⟩
  · exact ⟨25601, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 170) : Row i := by
  interval_cases i
  · exact ⟨25931, by norm_num, by decide, by norm_num⟩
  · exact ⟨26249, by norm_num, by decide, by norm_num⟩
  · exact ⟨26573, by norm_num, by decide, by norm_num⟩
  · exact ⟨26903, by norm_num, by decide, by norm_num⟩
  · exact ⟨27239, by norm_num, by decide, by norm_num⟩
  · exact ⟨27581, by norm_num, by decide, by norm_num⟩
  · exact ⟨27893, by norm_num, by decide, by norm_num⟩
  · exact ⟨28229, by norm_num, by decide, by norm_num⟩
  · exact ⟨28571, by norm_num, by decide, by norm_num⟩
  · exact ⟨28901, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases171 (i : ℕ) (lo : 171 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨29243, by norm_num, by decide, by norm_num⟩
  · exact ⟨29587, by norm_num, by decide, by norm_num⟩
  · exact ⟨29947, by norm_num, by decide, by norm_num⟩
  · exact ⟨30293, by norm_num, by decide, by norm_num⟩
  · exact ⟨30631, by norm_num, by decide, by norm_num⟩
  · exact ⟨30977, by norm_num, by decide, by norm_num⟩
  · exact ⟨31333, by norm_num, by decide, by norm_num⟩
  · exact ⟨31687, by norm_num, by decide, by norm_num⟩
  · exact ⟨32051, by norm_num, by decide, by norm_num⟩
  · exact ⟨32401, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 190) : Row i := by
  interval_cases i
  · exact ⟨32771, by norm_num, by decide, by norm_num⟩
  · exact ⟨33149, by norm_num, by decide, by norm_num⟩
  · exact ⟨33493, by norm_num, by decide, by norm_num⟩
  · exact ⟨33857, by norm_num, by decide, by norm_num⟩
  · exact ⟨34231, by norm_num, by decide, by norm_num⟩
  · exact ⟨34603, by norm_num, by decide, by norm_num⟩
  · exact ⟨34981, by norm_num, by decide, by norm_num⟩
  · exact ⟨35353, by norm_num, by decide, by norm_num⟩
  · exact ⟨35729, by norm_num, by decide, by norm_num⟩
  · exact ⟨36107, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases191 (i : ℕ) (lo : 191 ≤ i) (hi : i ≤ 200) : Row i := by
  interval_cases i
  · exact ⟨36493, by norm_num, by decide, by norm_num⟩
  · exact ⟨36871, by norm_num, by decide, by norm_num⟩
  · exact ⟨37253, by norm_num, by decide, by norm_num⟩
  · exact ⟨37643, by norm_num, by decide, by norm_num⟩
  · exact ⟨38039, by norm_num, by decide, by norm_num⟩
  · exact ⟨38431, by norm_num, by decide, by norm_num⟩
  · exact ⟨38821, by norm_num, by decide, by norm_num⟩
  · exact ⟨39209, by norm_num, by decide, by norm_num⟩
  · exact ⟨39607, by norm_num, by decide, by norm_num⟩
  · exact ⟨40009, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨40423, by norm_num, by decide, by norm_num⟩
  · exact ⟨40813, by norm_num, by decide, by norm_num⟩
  · exact ⟨41213, by norm_num, by decide, by norm_num⟩
  · exact ⟨41617, by norm_num, by decide, by norm_num⟩
  · exact ⟨42043, by norm_num, by decide, by norm_num⟩
  · exact ⟨42437, by norm_num, by decide, by norm_num⟩
  · exact ⟨42853, by norm_num, by decide, by norm_num⟩
  · exact ⟨43271, by norm_num, by decide, by norm_num⟩
  · exact ⟨43691, by norm_num, by decide, by norm_num⟩
  · exact ⟨44101, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact ⟨44531, by norm_num, by decide, by norm_num⟩
  · exact ⟨44953, by norm_num, by decide, by norm_num⟩
  · exact ⟨45377, by norm_num, by decide, by norm_num⟩
  · exact ⟨45817, by norm_num, by decide, by norm_num⟩
  · exact ⟨46229, by norm_num, by decide, by norm_num⟩
  · exact ⟨46663, by norm_num, by decide, by norm_num⟩
  · exact ⟨47093, by norm_num, by decide, by norm_num⟩
  · exact ⟨47527, by norm_num, by decide, by norm_num⟩
  · exact ⟨47963, by norm_num, by decide, by norm_num⟩
  · exact ⟨48407, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨48847, by norm_num, by decide, by norm_num⟩
  · exact ⟨49297, by norm_num, by decide, by norm_num⟩
  · exact ⟨49739, by norm_num, by decide, by norm_num⟩
  · exact ⟨50177, by norm_num, by decide, by norm_num⟩
  · exact ⟨50627, by norm_num, by decide, by norm_num⟩
  · exact ⟨51109, by norm_num, by decide, by norm_num⟩
  · exact ⟨51539, by norm_num, by decide, by norm_num⟩
  · exact ⟨51991, by norm_num, by decide, by norm_num⟩
  · exact ⟨52453, by norm_num, by decide, by norm_num⟩
  · exact ⟨52901, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨53377, by norm_num, by decide, by norm_num⟩
  · exact ⟨53831, by norm_num, by decide, by norm_num⟩
  · exact ⟨54293, by norm_num, by decide, by norm_num⟩
  · exact ⟨54767, by norm_num, by decide, by norm_num⟩
  · exact ⟨55229, by norm_num, by decide, by norm_num⟩
  · exact ⟨55697, by norm_num, by decide, by norm_num⟩
  · exact ⟨56171, by norm_num, by decide, by norm_num⟩
  · exact ⟨56659, by norm_num, by decide, by norm_num⟩
  · exact ⟨57131, by norm_num, by decide, by norm_num⟩
  · exact ⟨57601, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 250) : Row i := by
  interval_cases i
  · exact ⟨58099, by norm_num, by decide, by norm_num⟩
  · exact ⟨58567, by norm_num, by decide, by norm_num⟩
  · exact ⟨59051, by norm_num, by decide, by norm_num⟩
  · exact ⟨59539, by norm_num, by decide, by norm_num⟩
  · exact ⟨60029, by norm_num, by decide, by norm_num⟩
  · exact ⟨60521, by norm_num, by decide, by norm_num⟩
  · exact ⟨61027, by norm_num, by decide, by norm_num⟩
  · exact ⟨61507, by norm_num, by decide, by norm_num⟩
  · exact ⟨62003, by norm_num, by decide, by norm_num⟩
  · exact ⟨62501, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨63029, by norm_num, by decide, by norm_num⟩
  · exact ⟨63521, by norm_num, by decide, by norm_num⟩
  · exact ⟨64013, by norm_num, by decide, by norm_num⟩
  · exact ⟨64553, by norm_num, by decide, by norm_num⟩
  · exact ⟨65027, by norm_num, by decide, by norm_num⟩
  · exact ⟨65537, by norm_num, by decide, by norm_num⟩
  · exact ⟨66067, by norm_num, by decide, by norm_num⟩
  · exact ⟨66569, by norm_num, by decide, by norm_num⟩
  · exact ⟨67103, by norm_num, by decide, by norm_num⟩
  · exact ⟨67601, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨68141, by norm_num, by decide, by norm_num⟩
  · exact ⟨68659, by norm_num, by decide, by norm_num⟩
  · exact ⟨69191, by norm_num, by decide, by norm_num⟩
  · exact ⟨69697, by norm_num, by decide, by norm_num⟩
  · exact ⟨70229, by norm_num, by decide, by norm_num⟩
  · exact ⟨70769, by norm_num, by decide, by norm_num⟩
  · exact ⟨71293, by norm_num, by decide, by norm_num⟩
  · exact ⟨71837, by norm_num, by decide, by norm_num⟩
  · exact ⟨72367, by norm_num, by decide, by norm_num⟩
  · exact ⟨72901, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact ⟨73453, by norm_num, by decide, by norm_num⟩
  · exact ⟨73999, by norm_num, by decide, by norm_num⟩
  · exact ⟨74531, by norm_num, by decide, by norm_num⟩
  · exact ⟨75079, by norm_num, by decide, by norm_num⟩
  · exact ⟨75629, by norm_num, by decide, by norm_num⟩
  · exact ⟨76207, by norm_num, by decide, by norm_num⟩
  · exact ⟨76733, by norm_num, by decide, by norm_num⟩
  · exact ⟨77291, by norm_num, by decide, by norm_num⟩
  · exact ⟨77849, by norm_num, by decide, by norm_num⟩
  · exact ⟨78401, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨78977, by norm_num, by decide, by norm_num⟩
  · exact ⟨79531, by norm_num, by decide, by norm_num⟩
  · exact ⟨80107, by norm_num, by decide, by norm_num⟩
  · exact ⟨80657, by norm_num, by decide, by norm_num⟩
  · exact ⟨81233, by norm_num, by decide, by norm_num⟩
  · exact ⟨81799, by norm_num, by decide, by norm_num⟩
  · exact ⟨82373, by norm_num, by decide, by norm_num⟩
  · exact ⟨82963, by norm_num, by decide, by norm_num⟩
  · exact ⟨83537, by norm_num, by decide, by norm_num⟩
  · exact ⟨84121, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨84691, by norm_num, by decide, by norm_num⟩
  · exact ⟨85297, by norm_num, by decide, by norm_num⟩
  · exact ⟨85853, by norm_num, by decide, by norm_num⟩
  · exact ⟨86441, by norm_num, by decide, by norm_num⟩
  · exact ⟨87037, by norm_num, by decide, by norm_num⟩
  · exact ⟨87623, by norm_num, by decide, by norm_num⟩
  · exact ⟨88211, by norm_num, by decide, by norm_num⟩
  · exact ⟨88807, by norm_num, by decide, by norm_num⟩
  · exact ⟨89413, by norm_num, by decide, by norm_num⟩
  · exact ⟨90001, by norm_num, by decide, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 300) : Row i := by
  by_cases hb151 : i ≤ 160
  · exact cases151 i (by omega) hb151
  by_cases hb161 : i ≤ 170
  · exact cases161 i (by omega) hb161
  by_cases hb171 : i ≤ 180
  · exact cases171 i (by omega) hb171
  by_cases hb181 : i ≤ 190
  · exact cases181 i (by omega) hb181
  by_cases hb191 : i ≤ 200
  · exact cases191 i (by omega) hb191
  by_cases hb201 : i ≤ 210
  · exact cases201 i (by omega) hb201
  by_cases hb211 : i ≤ 220
  · exact cases211 i (by omega) hb211
  by_cases hb221 : i ≤ 230
  · exact cases221 i (by omega) hb221
  by_cases hb231 : i ≤ 240
  · exact cases231 i (by omega) hb231
  by_cases hb241 : i ≤ 250
  · exact cases241 i (by omega) hb241
  by_cases hb251 : i ≤ 260
  · exact cases251 i (by omega) hb251
  by_cases hb261 : i ≤ 270
  · exact cases261 i (by omega) hb261
  by_cases hb271 : i ≤ 280
  · exact cases271 i (by omega) hb271
  by_cases hb281 : i ≤ 290
  · exact cases281 i (by omega) hb281
  exact cases291 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R2_H2_R1_H2_R1.H1 := by
  intro u lo hi _
  exact allCases u lo hi
