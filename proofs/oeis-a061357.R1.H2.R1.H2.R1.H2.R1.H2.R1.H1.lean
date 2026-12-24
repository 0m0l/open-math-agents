import OMAReductions.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Each positive offset gives two primes symmetric about i.
private abbrev Row (i : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < i ∧ (i - k).Prime ∧ (i + k).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6171 (i : ℕ) (lo : 6171 ≤ i) (hi : i ≤ 6185) : Row i := by
  interval_cases i
  · exact ⟨28, by norm_num⟩
  · exact ⟨39, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨99, by norm_num⟩
  · exact ⟨78, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨39, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6186 (i : ℕ) (lo : 6186 ≤ i) (hi : i ≤ 6200) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨58, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨78, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨150, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6201 (i : ℕ) (lo : 6201 ≤ i) (hi : i ≤ 6215) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨69, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨42, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6216 (i : ℕ) (lo : 6216 ≤ i) (hi : i ≤ 6230) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨93, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨27, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6231 (i : ℕ) (lo : 6231 ≤ i) (hi : i ≤ 6245) : Row i := by
  interval_cases i
  · exact ⟨32, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨24, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6246 (i : ℕ) (lo : 6246 ≤ i) (hi : i ≤ 6260) : Row i := by
  interval_cases i
  · exact ⟨17, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨51, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6261 (i : ℕ) (lo : 6261 ≤ i) (hi : i ≤ 6275) : Row i := by
  interval_cases i
  · exact ⟨40, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨69, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨72, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6276 (i : ℕ) (lo : 6276 ≤ i) (hi : i ≤ 6290) : Row i := by
  interval_cases i
  · exact ⟨47, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨21, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6291 (i : ℕ) (lo : 6291 ≤ i) (hi : i ≤ 6305) : Row i := by
  interval_cases i
  · exact ⟨20, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨69, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨72, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6306 (i : ℕ) (lo : 6306 ≤ i) (hi : i ≤ 6320) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨66, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6321 (i : ℕ) (lo : 6321 ≤ i) (hi : i ≤ 6335) : Row i := by
  interval_cases i
  · exact ⟨22, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨51, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6336 (i : ℕ) (lo : 6336 ≤ i) (hi : i ≤ 6350) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨126, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨126, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨39, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6351 (i : ℕ) (lo : 6351 ≤ i) (hi : i ≤ 6365) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨159, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨108, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6366 (i : ℕ) (lo : 6366 ≤ i) (hi : i ≤ 6380) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨81, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨49, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨114, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨69, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6381 (i : ℕ) (lo : 6381 ≤ i) (hi : i ≤ 6395) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨66, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨34, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨81, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨78, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6396 (i : ℕ) (lo : 6396 ≤ i) (hi : i ≤ 6410) : Row i := by
  interval_cases i
  · exact ⟨53, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨70, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨49, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨84, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨81, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6411 (i : ℕ) (lo : 6411 ≤ i) (hi : i ≤ 6425) : Row i := by
  interval_cases i
  · exact ⟨38, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨35, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨57, by norm_num⟩
  · exact ⟨56, by norm_num⟩
  · exact ⟨51, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨69, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨66, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6426 (i : ℕ) (lo : 6426 ≤ i) (hi : i ≤ 6440) : Row i := by
  interval_cases i
  · exact ⟨47, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨141, by norm_num⟩
  · exact ⟨40, by norm_num⟩
  · exact ⟨51, by norm_num⟩
  · exact ⟨42, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨117, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨84, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨51, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6441 (i : ℕ) (lo : 6441 ≤ i) (hi : i ≤ 6455) : Row i := by
  interval_cases i
  · exact ⟨80, by norm_num⟩
  · exact ⟨105, by norm_num⟩
  · exact ⟨120, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨117, by norm_num⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨120, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨99, by norm_num⟩
  · exact ⟨94, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨66, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6456 (i : ℕ) (lo : 6456 ≤ i) (hi : i ≤ 6470) : Row i := by
  interval_cases i
  · exact ⟨35, by norm_num⟩
  · exact ⟨90, by norm_num⟩
  · exact ⟨105, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨66, by norm_num⟩
  · exact ⟨105, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨114, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨102, by norm_num⟩
  · exact ⟨21, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 6171 ≤ i) (hi : i ≤ 6470) : Row i := by
  by_cases hb6171 : i ≤ 6185
  · exact cases6171 i (by omega) hb6171
  by_cases hb6186 : i ≤ 6200
  · exact cases6186 i (by omega) hb6186
  by_cases hb6201 : i ≤ 6215
  · exact cases6201 i (by omega) hb6201
  by_cases hb6216 : i ≤ 6230
  · exact cases6216 i (by omega) hb6216
  by_cases hb6231 : i ≤ 6245
  · exact cases6231 i (by omega) hb6231
  by_cases hb6246 : i ≤ 6260
  · exact cases6246 i (by omega) hb6246
  by_cases hb6261 : i ≤ 6275
  · exact cases6261 i (by omega) hb6261
  by_cases hb6276 : i ≤ 6290
  · exact cases6276 i (by omega) hb6276
  by_cases hb6291 : i ≤ 6305
  · exact cases6291 i (by omega) hb6291
  by_cases hb6306 : i ≤ 6320
  · exact cases6306 i (by omega) hb6306
  by_cases hb6321 : i ≤ 6335
  · exact cases6321 i (by omega) hb6321
  by_cases hb6336 : i ≤ 6350
  · exact cases6336 i (by omega) hb6336
  by_cases hb6351 : i ≤ 6365
  · exact cases6351 i (by omega) hb6351
  by_cases hb6366 : i ≤ 6380
  · exact cases6366 i (by omega) hb6366
  by_cases hb6381 : i ≤ 6395
  · exact cases6381 i (by omega) hb6381
  by_cases hb6396 : i ≤ 6410
  · exact cases6396 i (by omega) hb6396
  by_cases hb6411 : i ≤ 6425
  · exact cases6411 i (by omega) hb6411
  by_cases hb6426 : i ≤ 6440
  · exact cases6426 i (by omega) hb6426
  by_cases hb6441 : i ≤ 6455
  · exact cases6441 i (by omega) hb6441
  exact cases6456 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
