import OMAReductions.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1

-- Representations by a square, two weighted cubes and a fourth power.
private abbrev Row (i : ℕ) : Prop :=
  ∃ w x y z : ℕ, i = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8151 (i : ℕ) (lo : 8151 ≤ i) (hi : i ≤ 8170) : Row i := by
  interval_cases i
  · exact ⟨67, 10, 11, 0, rfl⟩
  · exact ⟨69, 9, 11, 0, rfl⟩
  · exact ⟨51, 4, 14, 0, rfl⟩
  · exact ⟨90, 0, 3, 0, rfl⟩
  · exact ⟨90, 1, 3, 0, rfl⟩
  · exact ⟨82, 10, 6, 0, rfl⟩
  · exact ⟨64, 15, 7, 0, rfl⟩
  · exact ⟨86, 8, 5, 0, rfl⟩
  · exact ⟨82, 10, 6, 1, rfl⟩
  · exact ⟨12, 20, 2, 0, rfl⟩
  · exact ⟨67, 6, 12, 0, rfl⟩
  · exact ⟨90, 2, 3, 0, rfl⟩
  · exact ⟨80, 11, 6, 0, rfl⟩
  · exact ⟨90, 4, 0, 0, rfl⟩
  · exact ⟨74, 3, 11, 0, rfl⟩
  · exact ⟨90, 4, 1, 0, rfl⟩
  · exact ⟨90, 4, 0, 1, rfl⟩
  · exact ⟨74, 3, 11, 1, rfl⟩
  · exact ⟨85, 8, 6, 0, rfl⟩
  · exact ⟨25, 19, 7, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8171 (i : ℕ) (lo : 8171 ≤ i) (hi : i ≤ 8190) : Row i := by
  interval_cases i
  · exact ⟨89, 0, 5, 0, rfl⟩
  · exact ⟨89, 1, 5, 0, rfl⟩
  · exact ⟨25, 19, 7, 1, rfl⟩
  · exact ⟨89, 5, 4, 0, rfl⟩
  · exact ⟨11, 20, 3, 0, rfl⟩
  · exact ⟨88, 0, 6, 0, rfl⟩
  · exact ⟨88, 1, 6, 0, rfl⟩
  · exact ⟨72, 14, 5, 0, rfl⟩
  · exact ⟨89, 2, 5, 0, rfl⟩
  · exact ⟨90, 4, 2, 0, rfl⟩
  · exact ⟨90, 3, 3, 0, rfl⟩
  · exact ⟨82, 0, 9, 0, rfl⟩
  · exact ⟨82, 1, 9, 0, rfl⟩
  · exact ⟨88, 2, 6, 0, rfl⟩
  · exact ⟨13, 20, 2, 0, rfl⟩
  · exact ⟨82, 1, 9, 1, rfl⟩
  · exact ⟨88, 2, 6, 1, rfl⟩
  · exact ⟨37, 11, 14, 0, rfl⟩
  · exact ⟨72, 7, 11, 0, rfl⟩
  · exact ⟨82, 2, 9, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8191 (i : ℕ) (lo : 8191 ≤ i) (hi : i ≤ 8210) : Row i := by
  interval_cases i
  · exact ⟨89, 6, 3, 0, rfl⟩
  · exact ⟨52, 0, 14, 0, rfl⟩
  · exact ⟨1, 0, 16, 0, rfl⟩
  · exact ⟨38, 0, 15, 0, rfl⟩
  · exact ⟨38, 1, 15, 0, rfl⟩
  · exact ⟨2, 0, 16, 0, rfl⟩
  · exact ⟨2, 1, 16, 0, rfl⟩
  · exact ⟨89, 3, 5, 0, rfl⟩
  · exact ⟨41, 18, 7, 0, rfl⟩
  · exact ⟨52, 2, 14, 0, rfl⟩
  · exact ⟨3, 0, 16, 0, rfl⟩
  · exact ⟨3, 1, 16, 0, rfl⟩
  · exact ⟨88, 3, 6, 0, rfl⟩
  · exact ⟨2, 2, 16, 0, rfl⟩
  · exact ⟨84, 5, 8, 0, rfl⟩
  · exact ⟨88, 3, 6, 1, rfl⟩
  · exact ⟨86, 5, 7, 0, rfl⟩
  · exact ⟨4, 0, 16, 0, rfl⟩
  · exact ⟨4, 1, 16, 0, rfl⟩
  · exact ⟨88, 6, 5, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8211 (i : ℕ) (lo : 8211 ≤ i) (hi : i ≤ 8230) : Row i := by
  interval_cases i
  · exact ⟨79, 8, 9, 0, rfl⟩
  · exact ⟨73, 13, 7, 0, rfl⟩
  · exact ⟨88, 6, 5, 1, rfl⟩
  · exact ⟨51, 5, 14, 0, rfl⟩
  · exact ⟨88, 7, 4, 0, rfl⟩
  · exact ⟨4, 2, 16, 0, rfl⟩
  · exact ⟨69, 0, 12, 0, rfl⟩
  · exact ⟨69, 1, 12, 0, rfl⟩
  · exact ⟨52, 3, 14, 0, rfl⟩
  · exact ⟨1, 3, 16, 0, rfl⟩
  · exact ⟨38, 3, 15, 0, rfl⟩
  · exact ⟨83, 11, 1, 0, rfl⟩
  · exact ⟨2, 3, 16, 0, rfl⟩
  · exact ⟨38, 3, 15, 1, rfl⟩
  · exact ⟨69, 2, 12, 0, rfl⟩
  · exact ⟨2, 3, 16, 1, rfl⟩
  · exact ⟨90, 5, 1, 0, rfl⟩
  · exact ⟨90, 0, 4, 0, rfl⟩
  · exact ⟨90, 1, 4, 0, rfl⟩
  · exact ⟨37, 19, 1, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8231 (i : ℕ) (lo : 8231 ≤ i) (hi : i ≤ 8250) : Row i := by
  interval_cases i
  · exact ⟨70, 11, 10, 0, rfl⟩
  · exact ⟨49, 7, 14, 0, rfl⟩
  · exact ⟨1, 14, 14, 0, rfl⟩
  · exact ⟨76, 10, 9, 0, rfl⟩
  · exact ⟨4, 3, 16, 0, rfl⟩
  · exact ⟨90, 2, 4, 0, rfl⟩
  · exact ⟨76, 10, 9, 1, rfl⟩
  · exact ⟨62, 0, 13, 0, rfl⟩
  · exact ⟨62, 1, 13, 0, rfl⟩
  · exact ⟨88, 4, 6, 0, rfl⟩
  · exact ⟨79, 0, 10, 0, rfl⟩
  · exact ⟨79, 1, 10, 0, rfl⟩
  · exact ⟨62, 15, 8, 0, rfl⟩
  · exact ⟨69, 3, 12, 0, rfl⟩
  · exact ⟨79, 1, 10, 1, rfl⟩
  · exact ⟨62, 2, 13, 0, rfl⟩
  · exact ⟨81, 10, 7, 0, rfl⟩
  · exact ⟨4, 14, 14, 0, rfl⟩
  · exact ⟨85, 0, 8, 0, rfl⟩
  · exact ⟨85, 1, 8, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8251 (i : ℕ) (lo : 8251 ≤ i) (hi : i ≤ 8270) : Row i := by
  interval_cases i
  · exact ⟨26, 17, 11, 0, rfl⟩
  · exact ⟨42, 10, 14, 0, rfl⟩
  · exact ⟨86, 9, 4, 0, rfl⟩
  · exact ⟨85, 7, 7, 0, rfl⟩
  · exact ⟨87, 0, 7, 0, rfl⟩
  · exact ⟨8, 0, 16, 0, rfl⟩
  · exact ⟨8, 1, 16, 0, rfl⟩
  · exact ⟨38, 4, 15, 0, rfl⟩
  · exact ⟨56, 9, 13, 0, rfl⟩
  · exact ⟨2, 4, 16, 0, rfl⟩
  · exact ⟨24, 13, 14, 0, rfl⟩
  · exact ⟨36, 6, 15, 0, rfl⟩
  · exact ⟨87, 2, 7, 0, rfl⟩
  · exact ⟨8, 2, 16, 0, rfl⟩
  · exact ⟨62, 3, 13, 0, rfl⟩
  · exact ⟨89, 7, 1, 0, rfl⟩
  · exact ⟨8, 2, 16, 1, rfl⟩
  · exact ⟨79, 3, 10, 0, rfl⟩
  · exact ⟨89, 7, 1, 1, rfl⟩
  · exact ⟨58, 8, 13, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8271 (i : ℕ) (lo : 8271 ≤ i) (hi : i ≤ 8290) : Row i := by
  interval_cases i
  · exact ⟨39, 0, 15, 0, rfl⟩
  · exact ⟨39, 1, 15, 0, rfl⟩
  · exact ⟨9, 0, 16, 0, rfl⟩
  · exact ⟨9, 1, 16, 0, rfl⟩
  · exact ⟨70, 15, 0, 0, rfl⟩
  · exact ⟨85, 3, 8, 0, rfl⟩
  · exact ⟨14, 11, 15, 0, rfl⟩
  · exact ⟨70, 15, 0, 1, rfl⟩
  · exact ⟨39, 2, 15, 0, rfl⟩
  · exact ⟨89, 7, 2, 0, rfl⟩
  · exact ⟨91, 0, 0, 0, rfl⟩
  · exact ⟨91, 1, 0, 0, rfl⟩
  · exact ⟨91, 0, 1, 0, rfl⟩
  · exact ⟨91, 1, 1, 0, rfl⟩
  · exact ⟨91, 1, 0, 1, rfl⟩
  · exact ⟨32, 8, 15, 0, rfl⟩
  · exact ⟨75, 0, 11, 0, rfl⟩
  · exact ⟨75, 1, 11, 0, rfl⟩
  · exact ⟨91, 2, 0, 0, rfl⟩
  · exact ⟨57, 17, 4, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8291 (i : ℕ) (lo : 8291 ≤ i) (hi : i ≤ 8310) : Row i := by
  interval_cases i
  · exact ⟨91, 2, 1, 0, rfl⟩
  · exact ⟨10, 0, 16, 0, rfl⟩
  · exact ⟨10, 1, 16, 0, rfl⟩
  · exact ⟨34, 14, 13, 0, rfl⟩
  · exact ⟨75, 2, 11, 0, rfl⟩
  · exact ⟨89, 5, 5, 0, rfl⟩
  · exact ⟨91, 0, 2, 0, rfl⟩
  · exact ⟨91, 1, 2, 0, rfl⟩
  · exact ⟨56, 17, 5, 0, rfl⟩
  · exact ⟨10, 2, 16, 0, rfl⟩
  · exact ⟨88, 5, 6, 0, rfl⟩
  · exact ⟨62, 4, 13, 0, rfl⟩
  · exact ⟨52, 17, 7, 0, rfl⟩
  · exact ⟨48, 8, 14, 0, rfl⟩
  · exact ⟨91, 2, 2, 0, rfl⟩
  · exact ⟨84, 10, 5, 0, rfl⟩
  · exact ⟨82, 5, 9, 0, rfl⟩
  · exact ⟨91, 3, 0, 0, rfl⟩
  · exact ⟨84, 10, 5, 1, rfl⟩
  · exact ⟨91, 3, 1, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8311 (i : ℕ) (lo : 8311 ≤ i) (hi : i ≤ 8330) : Row i := by
  interval_cases i
  · exact ⟨91, 3, 0, 1, rfl⟩
  · exact ⟨8, 2, 16, 2, rfl⟩
  · exact ⟨11, 0, 16, 0, rfl⟩
  · exact ⟨11, 1, 16, 0, rfl⟩
  · exact ⟨63, 16, 5, 0, rfl⟩
  · exact ⟨90, 6, 0, 0, rfl⟩
  · exact ⟨52, 5, 14, 0, rfl⟩
  · exact ⟨1, 5, 16, 0, rfl⟩
  · exact ⟨10, 3, 16, 0, rfl⟩
  · exact ⟨8, 4, 16, 0, rfl⟩
  · exact ⟨11, 2, 16, 0, rfl⟩
  · exact ⟨54, 14, 11, 0, rfl⟩
  · exact ⟨73, 14, 5, 0, rfl⟩
  · exact ⟨91, 3, 2, 0, rfl⟩
  · exact ⟨54, 14, 11, 1, rfl⟩
  · exact ⟨3, 5, 16, 0, rfl⟩
  · exact ⟨91, 3, 2, 1, rfl⟩
  · exact ⟨89, 7, 2, 2, rfl⟩
  · exact ⟨73, 10, 10, 0, rfl⟩
  · exact ⟨70, 14, 7, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8331 (i : ℕ) (lo : 8331 ≤ i) (hi : i ≤ 8350) : Row i := by
  interval_cases i
  · exact ⟨61, 6, 13, 0, rfl⟩
  · exact ⟨90, 6, 2, 0, rfl⟩
  · exact ⟨4, 5, 16, 0, rfl⟩
  · exact ⟨73, 7, 11, 0, rfl⟩
  · exact ⟨91, 0, 3, 0, rfl⟩
  · exact ⟨12, 0, 16, 0, rfl⟩
  · exact ⟨12, 1, 16, 0, rfl⟩
  · exact ⟨49, 17, 8, 0, rfl⟩
  · exact ⟨12, 0, 16, 1, rfl⟩
  · exact ⟨11, 3, 16, 0, rfl⟩
  · exact ⟨48, 15, 11, 0, rfl⟩
  · exact ⟨69, 5, 12, 0, rfl⟩
  · exact ⟨91, 2, 3, 0, rfl⟩
  · exact ⟨12, 2, 16, 0, rfl⟩
  · exact ⟨91, 4, 0, 0, rfl⟩
  · exact ⟨91, 2, 3, 1, rfl⟩
  · exact ⟨83, 0, 9, 0, rfl⟩
  · exact ⟨83, 1, 9, 0, rfl⟩
  · exact ⟨66, 11, 11, 0, rfl⟩
  · exact ⟨90, 0, 5, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8351 (i : ℕ) (lo : 8351 ≤ i) (hi : i ≤ 8370) : Row i := by
  interval_cases i
  · exact ⟨90, 1, 5, 0, rfl⟩
  · exact ⟨87, 9, 3, 0, rfl⟩
  · exact ⟨89, 0, 6, 0, rfl⟩
  · exact ⟨89, 1, 6, 0, rfl⟩
  · exact ⟨83, 2, 9, 0, rfl⟩
  · exact ⟨70, 0, 12, 0, rfl⟩
  · exact ⟨70, 1, 12, 0, rfl⟩
  · exact ⟨90, 2, 5, 0, rfl⟩
  · exact ⟨63, 12, 11, 0, rfl⟩
  · exact ⟨72, 14, 6, 0, rfl⟩
  · exact ⟨13, 0, 16, 0, rfl⟩
  · exact ⟨13, 1, 16, 0, rfl⟩
  · exact ⟨63, 0, 13, 0, rfl⟩
  · exact ⟨63, 1, 13, 0, rfl⟩
  · exact ⟨13, 1, 16, 1, rfl⟩
  · exact ⟨79, 5, 10, 0, rfl⟩
  · exact ⟨43, 18, 7, 0, rfl⟩
  · exact ⟨63, 15, 8, 0, rfl⟩
  · exact ⟨13, 2, 16, 0, rfl⟩
  · exact ⟨90, 6, 3, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8371 (i : ℕ) (lo : 8371 ≤ i) (hi : i ≤ 8390) : Row i := by
  interval_cases i
  · exact ⟨63, 2, 13, 0, rfl⟩
  · exact ⟨57, 9, 13, 0, rfl⟩
  · exact ⟨2, 17, 12, 0, rfl⟩
  · exact ⟨83, 3, 9, 0, rfl⟩
  · exact ⟨86, 9, 5, 0, rfl⟩
  · exact ⟨77, 13, 5, 0, rfl⟩
  · exact ⟨90, 3, 5, 0, rfl⟩
  · exact ⟨80, 12, 5, 0, rfl⟩
  · exact ⟨30, 9, 15, 0, rfl⟩
  · exact ⟨89, 3, 6, 0, rfl⟩
  · exact ⟨8, 5, 16, 0, rfl⟩
  · exact ⟨60, 16, 7, 0, rfl⟩
  · exact ⟨70, 3, 12, 0, rfl⟩
  · exact ⟨88, 8, 4, 0, rfl⟩
  · exact ⟨75, 14, 2, 0, rfl⟩
  · exact ⟨85, 9, 6, 0, rfl⟩
  · exact ⟨89, 6, 5, 0, rfl⟩
  · exact ⟨14, 0, 16, 0, rfl⟩
  · exact ⟨14, 1, 16, 0, rfl⟩
  · exact ⟨63, 3, 13, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8391 (i : ℕ) (lo : 8391 ≤ i) (hi : i ≤ 8410) : Row i := by
  interval_cases i
  · exact ⟨14, 0, 16, 1, rfl⟩
  · exact ⟨88, 6, 6, 0, rfl⟩
  · exact ⟨29, 16, 12, 0, rfl⟩
  · exact ⟨25, 15, 13, 0, rfl⟩
  · exact ⟨88, 6, 6, 1, rfl⟩
  · exact ⟨14, 2, 16, 0, rfl⟩
  · exact ⟨25, 15, 13, 1, rfl⟩
  · exact ⟨9, 5, 16, 0, rfl⟩
  · exact ⟨91, 4, 3, 0, rfl⟩
  · exact ⟨80, 0, 10, 0, rfl⟩
  · exact ⟨80, 1, 10, 0, rfl⟩
  · exact ⟨20, 20, 1, 0, rfl⟩
  · exact ⟨84, 11, 2, 0, rfl⟩
  · exact ⟨54, 0, 14, 0, rfl⟩
  · exact ⟨54, 1, 14, 0, rfl⟩
  · exact ⟨91, 5, 0, 0, rfl⟩
  · exact ⟨54, 0, 14, 1, rfl⟩
  · exact ⟨80, 2, 10, 0, rfl⟩
  · exact ⟨91, 0, 4, 0, rfl⟩
  · exact ⟨91, 1, 4, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8411 (i : ℕ) (lo : 8411 ≤ i) (hi : i ≤ 8430) : Row i := by
  interval_cases i
  · exact ⟨83, 4, 9, 0, rfl⟩
  · exact ⟨54, 2, 14, 0, rfl⟩
  · exact ⟨91, 1, 4, 1, rfl⟩
  · exact ⟨90, 4, 5, 0, rfl⟩
  · exact ⟨14, 3, 16, 0, rfl⟩
  · exact ⟨69, 13, 9, 0, rfl⟩
  · exact ⟨15, 0, 16, 0, rfl⟩
  · exact ⟨15, 1, 16, 0, rfl⟩
  · exact ⟨55, 10, 13, 0, rfl⟩
  · exact ⟨86, 0, 8, 0, rfl⟩
  · exact ⟨86, 1, 8, 0, rfl⟩
  · exact ⟨91, 5, 2, 0, rfl⟩
  · exact ⟨84, 7, 8, 0, rfl⟩
  · exact ⟨4, 6, 16, 0, rfl⟩
  · exact ⟨15, 2, 16, 0, rfl⟩
  · exact ⟨87, 9, 4, 0, rfl⟩
  · exact ⟨80, 3, 10, 0, rfl⟩
  · exact ⟨86, 2, 8, 0, rfl⟩
  · exact ⟨52, 11, 13, 0, rfl⟩
  · exact ⟨88, 0, 7, 0, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases8431 (i : ℕ) (lo : 8431 ≤ i) (hi : i ≤ 8450) : Row i := by
  interval_cases i
  · exact ⟨41, 0, 15, 0, rfl⟩
  · exact ⟨41, 1, 15, 0, rfl⟩
  · exact ⟨69, 6, 12, 0, rfl⟩
  · exact ⟨36, 14, 13, 0, rfl⟩
  · exact ⟨89, 8, 1, 0, rfl⟩
  · exact ⟨91, 3, 4, 0, rfl⟩
  · exact ⟨50, 17, 8, 0, rfl⟩
  · exact ⟨76, 0, 11, 0, rfl⟩
  · exact ⟨76, 1, 11, 0, rfl⟩
  · exact ⟨31, 9, 15, 0, rfl⟩
  · exact ⟨77, 8, 10, 0, rfl⟩
  · exact ⟨19, 11, 15, 0, rfl⟩
  · exact ⟨90, 7, 0, 0, rfl⟩
  · exact ⟨15, 3, 16, 0, rfl⟩
  · exact ⟨90, 7, 1, 0, rfl⟩
  · exact ⟨76, 2, 11, 0, rfl⟩
  · exact ⟨86, 3, 8, 0, rfl⟩
  · exact ⟨16, 0, 16, 0, rfl⟩
  · exact ⟨16, 1, 16, 0, rfl⟩
  · exact ⟨86, 10, 3, 0, rfl⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 8151 ≤ i) (hi : i ≤ 8450) : Row i := by
  by_cases hb8151 : i ≤ 8170
  · exact cases8151 i (by omega) hb8151
  by_cases hb8171 : i ≤ 8190
  · exact cases8171 i (by omega) hb8171
  by_cases hb8191 : i ≤ 8210
  · exact cases8191 i (by omega) hb8191
  by_cases hb8211 : i ≤ 8230
  · exact cases8211 i (by omega) hb8211
  by_cases hb8231 : i ≤ 8250
  · exact cases8231 i (by omega) hb8231
  by_cases hb8251 : i ≤ 8270
  · exact cases8251 i (by omega) hb8251
  by_cases hb8271 : i ≤ 8290
  · exact cases8271 i (by omega) hb8271
  by_cases hb8291 : i ≤ 8310
  · exact cases8291 i (by omega) hb8291
  by_cases hb8311 : i ≤ 8330
  · exact cases8311 i (by omega) hb8311
  by_cases hb8331 : i ≤ 8350
  · exact cases8331 i (by omega) hb8331
  by_cases hb8351 : i ≤ 8370
  · exact cases8351 i (by omega) hb8351
  by_cases hb8371 : i ≤ 8390
  · exact cases8371 i (by omega) hb8371
  by_cases hb8391 : i ≤ 8410
  · exact cases8391 i (by omega) hb8391
  by_cases hb8411 : i ≤ 8430
  · exact cases8411 i (by omega) hb8411
  exact cases8431 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  exact allCases n lo hi
