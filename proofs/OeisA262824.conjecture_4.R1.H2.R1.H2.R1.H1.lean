import OMAReductions.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1

-- Representations by a square, two weighted cubes and a fourth power.
private abbrev Row (i : ℕ) : Prop :=
  ∃ w x y z : ℕ, i = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5150 (i : ℕ) (lo : 5150 ≤ i) (hi : i ≤ 5169) : Row i := by
  interval_cases i
  · exact ⟨70, 0, 5, 0, rfl⟩
  · exact ⟨70, 1, 5, 0, rfl⟩
  · exact ⟨53, 7, 10, 0, rfl⟩
  · exact ⟨70, 5, 4, 0, rfl⟩
  · exact ⟨15, 17, 2, 0, rfl⟩
  · exact ⟨59, 6, 9, 0, rfl⟩
  · exact ⟨6, 16, 8, 0, rfl⟩
  · exact ⟨44, 13, 8, 0, rfl⟩
  · exact ⟨70, 2, 5, 0, rfl⟩
  · exact ⟨71, 4, 3, 0, rfl⟩
  · exact ⟨56, 10, 8, 0, rfl⟩
  · exact ⟨49, 14, 2, 0, rfl⟩
  · exact ⟨50, 0, 11, 0, rfl⟩
  · exact ⟨50, 1, 11, 0, rfl⟩
  · exact ⟨41, 3, 12, 0, rfl⟩
  · exact ⟨58, 7, 9, 0, rfl⟩
  · exact ⟨71, 5, 0, 0, rfl⟩
  · exact ⟨66, 5, 7, 0, rfl⟩
  · exact ⟨71, 5, 1, 0, rfl⟩
  · exact ⟨71, 0, 4, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5170 (i : ℕ) (lo : 5170 ≤ i) (hi : i ≤ 5189) : Row i := by
  interval_cases i
  · exact ⟨71, 1, 4, 0, rfl⟩
  · exact ⟨16, 17, 1, 0, rfl⟩
  · exact ⟨7, 9, 13, 0, rfl⟩
  · exact ⟨66, 5, 7, 1, rfl⟩
  · exact ⟨28, 12, 11, 0, rfl⟩
  · exact ⟨67, 0, 7, 0, rfl⟩
  · exact ⟨67, 1, 7, 0, rfl⟩
  · exact ⟨71, 2, 4, 0, rfl⟩
  · exact ⟨28, 0, 13, 0, rfl⟩
  · exact ⟨61, 0, 9, 0, rfl⟩
  · exact ⟨61, 1, 9, 0, rfl⟩
  · exact ⟨68, 5, 6, 0, rfl⟩
  · exact ⟨71, 5, 2, 0, rfl⟩
  · exact ⟨67, 2, 7, 0, rfl⟩
  · exact ⟨72, 0, 0, 0, rfl⟩
  · exact ⟨72, 1, 0, 0, rfl⟩
  · exact ⟨72, 0, 1, 0, rfl⟩
  · exact ⟨72, 1, 1, 0, rfl⟩
  · exact ⟨49, 5, 11, 0, rfl⟩
  · exact ⟨50, 3, 11, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5190 (i : ℕ) (lo : 5190 ≤ i) (hi : i ≤ 5209) : Row i := by
  interval_cases i
  · exact ⟨68, 8, 3, 0, rfl⟩
  · exact ⟨62, 11, 2, 0, rfl⟩
  · exact ⟨72, 2, 0, 0, rfl⟩
  · exact ⟨69, 0, 6, 0, rfl⟩
  · exact ⟨69, 1, 6, 0, rfl⟩
  · exact ⟨26, 5, 13, 0, rfl⟩
  · exact ⟨71, 3, 4, 0, rfl⟩
  · exact ⟨62, 11, 2, 1, rfl⟩
  · exact ⟨72, 2, 0, 1, rfl⟩
  · exact ⟨45, 8, 11, 0, rfl⟩
  · exact ⟨72, 0, 2, 0, rfl⟩
  · exact ⟨72, 1, 2, 0, rfl⟩
  · exact ⟨67, 3, 7, 0, rfl⟩
  · exact ⟨47, 14, 5, 0, rfl⟩
  · exact ⟨65, 9, 5, 0, rfl⟩
  · exact ⟨28, 3, 13, 0, rfl⟩
  · exact ⟨61, 3, 9, 0, rfl⟩
  · exact ⟨72, 1, 2, 1, rfl⟩
  · exact ⟨72, 2, 2, 0, rfl⟩
  · exact ⟨63, 6, 8, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5210 (i : ℕ) (lo : 5210 ≤ i) (hi : i ≤ 5229) : Row i := by
  interval_cases i
  · exact ⟨13, 17, 4, 0, rfl⟩
  · exact ⟨72, 3, 0, 0, rfl⟩
  · exact ⟨55, 9, 9, 0, rfl⟩
  · exact ⟨72, 3, 1, 0, rfl⟩
  · exact ⟨70, 4, 5, 0, rfl⟩
  · exact ⟨63, 6, 8, 1, rfl⟩
  · exact ⟨52, 8, 10, 0, rfl⟩
  · exact ⟨68, 7, 5, 0, rfl⟩
  · exact ⟨67, 9, 0, 0, rfl⟩
  · exact ⟨57, 8, 9, 0, rfl⟩
  · exact ⟨42, 0, 12, 0, rfl⟩
  · exact ⟨42, 1, 12, 0, rfl⟩
  · exact ⟨55, 13, 0, 0, rfl⟩
  · exact ⟨10, 9, 13, 0, rfl⟩
  · exact ⟨64, 10, 4, 0, rfl⟩
  · exact ⟨65, 10, 0, 0, rfl⟩
  · exact ⟨50, 4, 11, 0, rfl⟩
  · exact ⟨72, 3, 2, 0, rfl⟩
  · exact ⟨42, 2, 12, 0, rfl⟩
  · exact ⟨50, 9, 10, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5230 (i : ℕ) (lo : 5230 ≤ i) (hi : i ≤ 5249) : Row i := by
  interval_cases i
  · exact ⟨18, 8, 13, 0, rfl⟩
  · exact ⟨29, 12, 11, 0, rfl⟩
  · exact ⟨69, 7, 4, 0, rfl⟩
  · exact ⟨71, 4, 4, 0, rfl⟩
  · exact ⟨67, 9, 2, 0, rfl⟩
  · exact ⟨29, 0, 13, 0, rfl⟩
  · exact ⟨29, 1, 13, 0, rfl⟩
  · exact ⟨18, 17, 0, 0, rfl⟩
  · exact ⟨72, 0, 3, 0, rfl⟩
  · exact ⟨72, 1, 3, 0, rfl⟩
  · exact ⟨43, 9, 11, 0, rfl⟩
  · exact ⟨55, 6, 10, 0, rfl⟩
  · exact ⟨28, 4, 13, 0, rfl⟩
  · exact ⟨29, 2, 13, 0, rfl⟩
  · exact ⟨70, 6, 4, 0, rfl⟩
  · exact ⟨64, 5, 8, 0, rfl⟩
  · exact ⟨72, 2, 3, 0, rfl⟩
  · exact ⟨42, 3, 12, 0, rfl⟩
  · exact ⟨72, 4, 0, 0, rfl⟩
  · exact ⟨65, 0, 8, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5250 (i : ℕ) (lo : 5250 ≤ i) (hi : i ≤ 5269) : Row i := by
  interval_cases i
  · exact ⟨65, 1, 8, 0, rfl⟩
  · exact ⟨67, 8, 5, 0, rfl⟩
  · exact ⟨50, 12, 8, 0, rfl⟩
  · exact ⟨18, 17, 2, 0, rfl⟩
  · exact ⟨65, 7, 7, 0, rfl⟩
  · exact ⟨40, 13, 9, 0, rfl⟩
  · exact ⟨53, 13, 5, 0, rfl⟩
  · exact ⟨65, 2, 8, 0, rfl⟩
  · exact ⟨66, 6, 7, 0, rfl⟩
  · exact ⟨71, 6, 1, 0, rfl⟩
  · exact ⟨50, 14, 2, 0, rfl⟩
  · exact ⟨56, 5, 10, 0, rfl⟩
  · exact ⟨29, 3, 13, 0, rfl⟩
  · exact ⟨51, 0, 11, 0, rfl⟩
  · exact ⟨51, 1, 11, 0, rfl⟩
  · exact ⟨72, 3, 3, 0, rfl⟩
  · exact ⟨23, 7, 13, 0, rfl⟩
  · exact ⟨19, 8, 13, 0, rfl⟩
  · exact ⟨34, 16, 2, 0, rfl⟩
  · exact ⟨51, 0, 11, 1, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5270 (i : ℕ) (lo : 5270 ≤ i) (hi : i ≤ 5289) : Row i := by
  interval_cases i
  · exact ⟨51, 1, 11, 1, rfl⟩
  · exact ⟨51, 2, 11, 0, rfl⟩
  · exact ⟨68, 6, 6, 0, rfl⟩
  · exact ⟨71, 6, 2, 0, rfl⟩
  · exact ⟨60, 6, 9, 0, rfl⟩
  · exact ⟨70, 5, 5, 0, rfl⟩
  · exact ⟨65, 3, 8, 0, rfl⟩
  · exact ⟨51, 2, 11, 1, rfl⟩
  · exact ⟨43, 15, 3, 0, rfl⟩
  · exact ⟨49, 6, 11, 0, rfl⟩
  · exact ⟨60, 6, 9, 1, rfl⟩
  · exact ⟨70, 5, 5, 1, rfl⟩
  · exact ⟨59, 7, 9, 0, rfl⟩
  · exact ⟨72, 1, 1, 2, rfl⟩
  · exact ⟨42, 4, 12, 0, rfl⟩
  · exact ⟨49, 6, 11, 1, rfl⟩
  · exact ⟨26, 6, 13, 0, rfl⟩
  · exact ⟨50, 5, 11, 0, rfl⟩
  · exact ⟨59, 7, 9, 1, rfl⟩
  · exact ⟨69, 8, 2, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5290 (i : ℕ) (lo : 5290 ≤ i) (hi : i ≤ 5309) : Row i := by
  interval_cases i
  · exact ⟨51, 3, 11, 0, rfl⟩
  · exact ⟨71, 0, 5, 0, rfl⟩
  · exact ⟨71, 1, 5, 0, rfl⟩
  · exact ⟨50, 5, 11, 1, rfl⟩
  · exact ⟨30, 0, 13, 0, rfl⟩
  · exact ⟨30, 1, 13, 0, rfl⟩
  · exact ⟨56, 12, 6, 0, rfl⟩
  · exact ⟨70, 7, 3, 0, rfl⟩
  · exact ⟨50, 14, 3, 0, rfl⟩
  · exact ⟨71, 2, 5, 0, rfl⟩
  · exact ⟨67, 5, 7, 0, rfl⟩
  · exact ⟨30, 1, 13, 1, rfl⟩
  · exact ⟨62, 0, 9, 0, rfl⟩
  · exact ⟨62, 1, 9, 0, rfl⟩
  · exact ⟨61, 5, 9, 0, rfl⟩
  · exact ⟨43, 0, 12, 0, rfl⟩
  · exact ⟨43, 1, 12, 0, rfl⟩
  · exact ⟨31, 16, 5, 0, rfl⟩
  · exact ⟨62, 0, 9, 1, rfl⟩
  · exact ⟨72, 5, 0, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5310 (i : ℕ) (lo : 5310 ≤ i) (hi : i ≤ 5329) : Row i := by
  interval_cases i
  · exact ⟨68, 0, 7, 0, rfl⟩
  · exact ⟨68, 1, 7, 0, rfl⟩
  · exact ⟨72, 0, 4, 0, rfl⟩
  · exact ⟨72, 1, 4, 0, rfl⟩
  · exact ⟨67, 9, 0, 2, rfl⟩
  · exact ⟨20, 17, 1, 0, rfl⟩
  · exact ⟨63, 11, 2, 0, rfl⟩
  · exact ⟨22, 15, 9, 0, rfl⟩
  · exact ⟨68, 2, 7, 0, rfl⟩
  · exact ⟨14, 9, 13, 0, rfl⟩
  · exact ⟨72, 2, 4, 0, rfl⟩
  · exact ⟨30, 3, 13, 0, rfl⟩
  · exact ⟨63, 11, 2, 1, rfl⟩
  · exact ⟨56, 9, 9, 0, rfl⟩
  · exact ⟨68, 2, 7, 1, rfl⟩
  · exact ⟨72, 5, 2, 0, rfl⟩
  · exact ⟨72, 2, 4, 1, rfl⟩
  · exact ⟨51, 4, 11, 0, rfl⟩
  · exact ⟨60, 12, 0, 0, rfl⟩
  · exact ⟨73, 0, 0, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5330 (i : ℕ) (lo : 5330 ≤ i) (hi : i ≤ 5349) : Row i := by
  interval_cases i
  · exact ⟨73, 1, 0, 0, rfl⟩
  · exact ⟨73, 0, 1, 0, rfl⟩
  · exact ⟨70, 0, 6, 0, rfl⟩
  · exact ⟨70, 1, 6, 0, rfl⟩
  · exact ⟨58, 8, 9, 0, rfl⟩
  · exact ⟨66, 9, 5, 0, rfl⟩
  · exact ⟨64, 6, 8, 0, rfl⟩
  · exact ⟨73, 2, 0, 0, rfl⟩
  · exact ⟨70, 0, 6, 1, rfl⟩
  · exact ⟨73, 2, 1, 0, rfl⟩
  · exact ⟨70, 2, 6, 0, rfl⟩
  · exact ⟨34, 9, 12, 0, rfl⟩
  · exact ⟨58, 12, 5, 0, rfl⟩
  · exact ⟨41, 10, 11, 0, rfl⟩
  · exact ⟨60, 12, 2, 0, rfl⟩
  · exact ⟨73, 0, 2, 0, rfl⟩
  · exact ⟨73, 1, 2, 0, rfl⟩
  · exact ⟨21, 8, 13, 0, rfl⟩
  · exact ⟨15, 9, 13, 0, rfl⟩
  · exact ⟨56, 13, 2, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5350 (i : ℕ) (lo : 5350 ≤ i) (hi : i ≤ 5369) : Row i := by
  interval_cases i
  · exact ⟨55, 13, 4, 0, rfl⟩
  · exact ⟨31, 12, 11, 0, rfl⟩
  · exact ⟨56, 6, 10, 0, rfl⟩
  · exact ⟨73, 2, 2, 0, rfl⟩
  · exact ⟨69, 7, 5, 0, rfl⟩
  · exact ⟨31, 0, 13, 0, rfl⟩
  · exact ⟨31, 1, 13, 0, rfl⟩
  · exact ⟨36, 15, 7, 0, rfl⟩
  · exact ⟨73, 3, 1, 0, rfl⟩
  · exact ⟨70, 3, 6, 0, rfl⟩
  · exact ⟨29, 5, 13, 0, rfl⟩
  · exact ⟨51, 14, 2, 0, rfl⟩
  · exact ⟨25, 7, 13, 0, rfl⟩
  · exact ⟨31, 2, 13, 0, rfl⟩
  · exact ⟨58, 0, 10, 0, rfl⟩
  · exact ⟨58, 1, 10, 0, rfl⟩
  · exact ⟨52, 0, 11, 0, rfl⟩
  · exact ⟨52, 1, 11, 0, rfl⟩
  · exact ⟨55, 7, 10, 0, rfl⟩
  · exact ⟨43, 4, 12, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5370 (i : ℕ) (lo : 5370 ≤ i) (hi : i ≤ 5389) : Row i := by
  interval_cases i
  · exact ⟨32, 16, 5, 0, rfl⟩
  · exact ⟨70, 7, 4, 0, rfl⟩
  · exact ⟨58, 2, 10, 0, rfl⟩
  · exact ⟨52, 1, 11, 1, rfl⟩
  · exact ⟨52, 2, 11, 0, rfl⟩
  · exact ⟨0, 15, 10, 0, rfl⟩
  · exact ⟨72, 4, 4, 0, rfl⟩
  · exact ⟨70, 7, 4, 1, rfl⟩
  · exact ⟨50, 6, 11, 0, rfl⟩
  · exact ⟨16, 9, 13, 0, rfl⟩
  · exact ⟨66, 0, 8, 0, rfl⟩
  · exact ⟨66, 1, 8, 0, rfl⟩
  · exact ⟨31, 3, 13, 0, rfl⟩
  · exact ⟨73, 0, 3, 0, rfl⟩
  · exact ⟨73, 1, 3, 0, rfl⟩
  · exact ⟨71, 6, 4, 0, rfl⟩
  · exact ⟨71, 7, 1, 0, rfl⟩
  · exact ⟨56, 13, 3, 0, rfl⟩
  · exact ⟨66, 2, 8, 0, rfl⟩
  · exact ⟨42, 15, 5, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5390 (i : ℕ) (lo : 5390 ≤ i) (hi : i ≤ 5409) : Row i := by
  interval_cases i
  · exact ⟨22, 8, 13, 0, rfl⟩
  · exact ⟨73, 2, 3, 0, rfl⟩
  · exact ⟨44, 0, 12, 0, rfl⟩
  · exact ⟨44, 1, 12, 0, rfl⟩
  · exact ⟨28, 6, 13, 0, rfl⟩
  · exact ⟨73, 4, 1, 0, rfl⟩
  · exact ⟨70, 4, 6, 0, rfl⟩
  · exact ⟨22, 17, 0, 0, rfl⟩
  · exact ⟨2, 10, 13, 0, rfl⟩
  · exact ⟨68, 7, 6, 0, rfl⟩
  · exact ⟨44, 2, 12, 0, rfl⟩
  · exact ⟨60, 7, 9, 0, rfl⟩
  · exact ⟨72, 6, 1, 0, rfl⟩
  · exact ⟨3, 10, 13, 0, rfl⟩
  · exact ⟨2, 10, 13, 1, rfl⟩
  · exact ⟨68, 7, 6, 1, rfl⟩
  · exact ⟨49, 7, 11, 0, rfl⟩
  · exact ⟨66, 3, 8, 0, rfl⟩
  · exact ⟨36, 16, 2, 0, rfl⟩
  · exact ⟨73, 4, 2, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5410 (i : ℕ) (lo : 5410 ≤ i) (hi : i ≤ 5429) : Row i := by
  interval_cases i
  · exact ⟨73, 3, 3, 0, rfl⟩
  · exact ⟨6, 15, 10, 0, rfl⟩
  · exact ⟨70, 8, 0, 0, rfl⟩
  · exact ⟨26, 7, 13, 0, rfl⟩
  · exact ⟨70, 8, 1, 0, rfl⟩
  · exact ⟨3, 14, 11, 0, rfl⟩
  · exact ⟨71, 5, 5, 0, rfl⟩
  · exact ⟨31, 10, 12, 0, rfl⟩
  · exact ⟨32, 0, 13, 0, rfl⟩
  · exact ⟨32, 1, 13, 0, rfl⟩
  · exact ⟨26, 14, 10, 0, rfl⟩
  · exact ⟨3, 14, 11, 1, rfl⟩
  · exact ⟨35, 13, 10, 0, rfl⟩
  · exact ⟨65, 8, 7, 0, rfl⟩
  · exact ⟨7, 15, 10, 0, rfl⟩
  · exact ⟨62, 11, 5, 0, rfl⟩
  · exact ⟨32, 2, 13, 0, rfl⟩
  · exact ⟨63, 0, 9, 0, rfl⟩
  · exact ⟨63, 1, 9, 0, rfl⟩
  · exact ⟨64, 11, 1, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases5430 (i : ℕ) (lo : 5430 ≤ i) (hi : i ≤ 5449) : Row i := by
  interval_cases i
  · exact ⟨52, 4, 11, 0, rfl⟩
  · exact ⟨5, 14, 11, 0, rfl⟩
  · exact ⟨32, 2, 13, 1, rfl⟩
  · exact ⟨67, 8, 6, 0, rfl⟩
  · exact ⟨72, 0, 5, 0, rfl⟩
  · exact ⟨72, 1, 5, 0, rfl⟩
  · exact ⟨42, 6, 12, 0, rfl⟩
  · exact ⟨72, 5, 4, 0, rfl⟩
  · exact ⟨71, 7, 3, 0, rfl⟩
  · exact ⟨55, 12, 7, 0, rfl⟩
  · exact ⟨16, 12, 12, 0, rfl⟩
  · exact ⟨20, 17, 4, 0, rfl⟩
  · exact ⟨72, 2, 5, 0, rfl⟩
  · exact ⟨7, 10, 13, 0, rfl⟩
  · exact ⟨66, 4, 8, 0, rfl⟩
  · exact ⟨32, 3, 13, 0, rfl⟩
  · exact ⟨57, 13, 0, 0, rfl⟩
  · exact ⟨69, 0, 7, 0, rfl⟩
  · exact ⟨69, 1, 7, 0, rfl⟩
  · exact ⟨61, 12, 0, 0, rfl⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 5150 ≤ i) (hi : i ≤ 5449) : Row i := by
  by_cases hb5150 : i ≤ 5169
  · exact cases5150 i (by omega) hb5150
  by_cases hb5170 : i ≤ 5189
  · exact cases5170 i (by omega) hb5170
  by_cases hb5190 : i ≤ 5209
  · exact cases5190 i (by omega) hb5190
  by_cases hb5210 : i ≤ 5229
  · exact cases5210 i (by omega) hb5210
  by_cases hb5230 : i ≤ 5249
  · exact cases5230 i (by omega) hb5230
  by_cases hb5250 : i ≤ 5269
  · exact cases5250 i (by omega) hb5250
  by_cases hb5270 : i ≤ 5289
  · exact cases5270 i (by omega) hb5270
  by_cases hb5290 : i ≤ 5309
  · exact cases5290 i (by omega) hb5290
  by_cases hb5310 : i ≤ 5329
  · exact cases5310 i (by omega) hb5310
  by_cases hb5330 : i ≤ 5349
  · exact cases5330 i (by omega) hb5330
  by_cases hb5350 : i ≤ 5369
  · exact cases5350 i (by omega) hb5350
  by_cases hb5370 : i ≤ 5389
  · exact cases5370 i (by omega) hb5370
  by_cases hb5390 : i ≤ 5409
  · exact cases5390 i (by omega) hb5390
  by_cases hb5410 : i ≤ 5429
  · exact cases5410 i (by omega) hb5410
  exact cases5430 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact allCases n lo hi
