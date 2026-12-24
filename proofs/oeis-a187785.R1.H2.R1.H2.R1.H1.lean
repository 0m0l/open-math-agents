import OMAReductions.R_oeis_a187785_R1_H2_R1_H2_R1

-- Subtract a triangular number to get the index of a twin-prime pair.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x t : ℕ, (6*x-1).Prime ∧ (6*x+1).Prime ∧ x + t*(t+1)/2 = i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100151 (i : ℕ) (lo : 100151 ≤ i) (hi : i ≤ 100162) : Row i := by
  interval_cases i
  · exact ⟨100060, 13, by norm_num⟩
  · exact ⟨99522, 35, by norm_num⟩
  · exact ⟨100147, 3, by norm_num⟩
  · exact ⟨99748, 28, by norm_num⟩
  · exact ⟨99027, 47, by norm_num⟩
  · exact ⟨99628, 32, by norm_num⟩
  · exact ⟨100147, 4, by norm_num⟩
  · exact ⟨100158, 0, by norm_num⟩
  · exact ⟨100158, 1, by norm_num⟩
  · exact ⟨100160, 0, by norm_num⟩
  · exact ⟨100160, 1, by norm_num⟩
  · exact ⟨100147, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100163 (i : ℕ) (lo : 100163 ≤ i) (hi : i ≤ 100174) : Row i := by
  interval_cases i
  · exact ⟨100160, 2, by norm_num⟩
  · exact ⟨100158, 3, by norm_num⟩
  · exact ⟨100060, 14, by norm_num⟩
  · exact ⟨100160, 3, by norm_num⟩
  · exact ⟨99347, 40, by norm_num⟩
  · exact ⟨100158, 4, by norm_num⟩
  · exact ⟨97958, 66, by norm_num⟩
  · exact ⟨100160, 4, by norm_num⟩
  · exact ⟨99675, 31, by norm_num⟩
  · exact ⟨100117, 10, by norm_num⟩
  · exact ⟨100173, 0, by norm_num⟩
  · exact ⟨100173, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100175 (i : ℕ) (lo : 100175 ≤ i) (hi : i ≤ 100186) : Row i := by
  interval_cases i
  · exact ⟨100160, 5, by norm_num⟩
  · exact ⟨100173, 2, by norm_num⟩
  · exact ⟨96607, 84, by norm_num⟩
  · exact ⟨99650, 32, by norm_num⟩
  · exact ⟨100173, 3, by norm_num⟩
  · exact ⟨100075, 14, by norm_num⟩
  · exact ⟨100160, 6, by norm_num⟩
  · exact ⟨99587, 34, by norm_num⟩
  · exact ⟨100173, 4, by norm_num⟩
  · exact ⟨92803, 121, by norm_num⟩
  · exact ⟨98355, 60, by norm_num⟩
  · exact ⟨100158, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100187 (i : ℕ) (lo : 100187 ≤ i) (hi : i ≤ 100198) : Row i := by
  interval_cases i
  · exact ⟨100067, 15, by norm_num⟩
  · exact ⟨100173, 5, by norm_num⟩
  · exact ⟨100053, 16, by norm_num⟩
  · exact ⟨99155, 45, by norm_num⟩
  · exact ⟨99488, 37, by norm_num⟩
  · exact ⟨100147, 9, by norm_num⟩
  · exact ⟨100040, 17, by norm_num⟩
  · exact ⟨100173, 6, by norm_num⟩
  · exact ⟨100117, 12, by norm_num⟩
  · exact ⟨100160, 8, by norm_num⟩
  · exact ⟨97037, 79, by norm_num⟩
  · exact ⟨100198, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100199 (i : ℕ) (lo : 100199 ≤ i) (hi : i ≤ 100210) : Row i := by
  interval_cases i
  · exact ⟨100198, 1, by norm_num⟩
  · exact ⟨99990, 20, by norm_num⟩
  · exact ⟨100198, 2, by norm_num⟩
  · exact ⟨100147, 10, by norm_num⟩
  · exact ⟨100158, 9, by norm_num⟩
  · exact ⟨100198, 3, by norm_num⟩
  · exact ⟨100160, 9, by norm_num⟩
  · exact ⟨100053, 17, by norm_num⟩
  · exact ⟨99612, 34, by norm_num⟩
  · exact ⟨100198, 4, by norm_num⟩
  · exact ⟨100173, 8, by norm_num⟩
  · exact ⟨99775, 29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100211 (i : ℕ) (lo : 100211 ≤ i) (hi : i ≤ 100222) : Row i := by
  interval_cases i
  · exact ⟨100075, 16, by norm_num⟩
  · exact ⟨97727, 70, by norm_num⟩
  · exact ⟨100198, 5, by norm_num⟩
  · exact ⟨99353, 41, by norm_num⟩
  · exact ⟨100160, 10, by norm_num⟩
  · exact ⟨96730, 83, by norm_num⟩
  · exact ⟨99587, 35, by norm_num⟩
  · exact ⟨100173, 9, by norm_num⟩
  · exact ⟨100198, 6, by norm_num⟩
  · exact ⟨100067, 17, by norm_num⟩
  · exact ⟨99990, 21, by norm_num⟩
  · exact ⟨100117, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100223 (i : ℕ) (lo : 100223 ≤ i) (hi : i ≤ 100234) : Row i := by
  interval_cases i
  · exact ⟨99788, 29, by norm_num⟩
  · exact ⟨100158, 11, by norm_num⟩
  · exact ⟨100147, 12, by norm_num⟩
  · exact ⟨100198, 7, by norm_num⟩
  · exact ⟨98742, 54, by norm_num⟩
  · exact ⟨100173, 10, by norm_num⟩
  · exact ⟨99488, 38, by norm_num⟩
  · exact ⟨100040, 19, by norm_num⟩
  · exact ⟨100060, 18, by norm_num⟩
  · exact ⟨99242, 44, by norm_num⟩
  · exact ⟨95480, 97, by norm_num⟩
  · exact ⟨100198, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100235 (i : ℕ) (lo : 100235 ≤ i) (hi : i ≤ 100246) : Row i := by
  interval_cases i
  · exact ⟨98857, 52, by norm_num⟩
  · exact ⟨100158, 12, by norm_num⟩
  · exact ⟨100117, 15, by norm_num⟩
  · exact ⟨100160, 12, by norm_num⟩
  · exact ⟨100173, 11, by norm_num⟩
  · exact ⟨99775, 30, by norm_num⟩
  · exact ⟨99160, 46, by norm_num⟩
  · exact ⟨99612, 35, by norm_num⟩
  · exact ⟨100198, 9, by norm_num⟩
  · exact ⟨99748, 31, by norm_num⟩
  · exact ⟨99650, 34, by norm_num⟩
  · exact ⟨100075, 18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100247 (i : ℕ) (lo : 100247 ≤ i) (hi : i ≤ 100258) : Row i := by
  interval_cases i
  · exact ⟨90377, 140, by norm_num⟩
  · exact ⟨99545, 37, by norm_num⟩
  · exact ⟨100158, 13, by norm_num⟩
  · exact ⟨100060, 19, by norm_num⟩
  · exact ⟨100173, 12, by norm_num⟩
  · exact ⟨100147, 14, by norm_num⟩
  · exact ⟨100198, 10, by norm_num⟩
  · exact ⟨99173, 46, by norm_num⟩
  · exact ⟨95205, 100, by norm_num⟩
  · exact ⟨99353, 42, by norm_num⟩
  · exact ⟨100257, 0, by norm_num⟩
  · exact ⟨100257, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100259 (i : ℕ) (lo : 100259 ≤ i) (hi : i ≤ 100270) : Row i := by
  interval_cases i
  · exact ⟨100028, 21, by norm_num⟩
  · exact ⟨100257, 2, by norm_num⟩
  · exact ⟨95008, 102, by norm_num⟩
  · exact ⟨98777, 54, by norm_num⟩
  · exact ⟨100257, 3, by norm_num⟩
  · exact ⟨100198, 11, by norm_num⟩
  · exact ⟨100265, 0, by norm_num⟩
  · exact ⟨100265, 1, by norm_num⟩
  · exact ⟨100257, 4, by norm_num⟩
  · exact ⟨100265, 2, by norm_num⟩
  · exact ⟨98378, 61, by norm_num⟩
  · exact ⟨100117, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100271 (i : ℕ) (lo : 100271 ≤ i) (hi : i ≤ 100282) : Row i := by
  interval_cases i
  · exact ⟨100265, 3, by norm_num⟩
  · exact ⟨100257, 5, by norm_num⟩
  · exact ⟨99327, 43, by norm_num⟩
  · exact ⟨99193, 46, by norm_num⟩
  · exact ⟨100265, 4, by norm_num⟩
  · exact ⟨100198, 12, by norm_num⟩
  · exact ⟨100067, 20, by norm_num⟩
  · exact ⟨100257, 6, by norm_num⟩
  · exact ⟨99613, 36, by norm_num⟩
  · exact ⟨100265, 5, by norm_num⟩
  · exact ⟨100028, 22, by norm_num⟩
  · exact ⟨98742, 55, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100283 (i : ℕ) (lo : 100283 ≤ i) (hi : i ≤ 100294) : Row i := by
  interval_cases i
  · exact ⟨100147, 16, by norm_num⟩
  · exact ⟨100053, 21, by norm_num⟩
  · exact ⟨100257, 7, by norm_num⟩
  · exact ⟨100265, 6, by norm_num⟩
  · exact ⟨99822, 30, by norm_num⟩
  · exact ⟨100117, 18, by norm_num⟩
  · exact ⟨100198, 13, by norm_num⟩
  · exact ⟨99990, 24, by norm_num⟩
  · exact ⟨100060, 21, by norm_num⟩
  · exact ⟨99067, 49, by norm_num⟩
  · exact ⟨100265, 7, by norm_num⟩
  · exact ⟨100158, 16, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100295 (i : ℕ) (lo : 100295 ≤ i) (hi : i ≤ 100306) : Row i := by
  interval_cases i
  · exact ⟨98215, 64, by norm_num⟩
  · exact ⟨100160, 16, by norm_num⟩
  · exact ⟨99477, 40, by norm_num⟩
  · exact ⟨100067, 21, by norm_num⟩
  · exact ⟨99353, 43, by norm_num⟩
  · exact ⟨100147, 17, by norm_num⟩
  · exact ⟨100265, 8, by norm_num⟩
  · exact ⟨100257, 9, by norm_num⟩
  · exact ⟨100198, 14, by norm_num⟩
  · exact ⟨100028, 23, by norm_num⟩
  · exact ⟨99675, 35, by norm_num⟩
  · exact ⟨100075, 21, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100307 (i : ℕ) (lo : 100307 ≤ i) (hi : i ≤ 100318) : Row i := by
  interval_cases i
  · exact ⟨100117, 19, by norm_num⟩
  · exact ⟨99488, 40, by norm_num⟩
  · exact ⟨100173, 16, by norm_num⟩
  · exact ⟨100265, 9, by norm_num⟩
  · exact ⟨100158, 17, by norm_num⟩
  · exact ⟨100257, 10, by norm_num⟩
  · exact ⟨100160, 17, by norm_num⟩
  · exact ⟨99138, 48, by norm_num⟩
  · exact ⟨99990, 25, by norm_num⟩
  · exact ⟨100040, 23, by norm_num⟩
  · exact ⟨99327, 44, by norm_num⟩
  · exact ⟨100198, 15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100319 (i : ℕ) (lo : 100319 ≤ i) (hi : i ≤ 100330) : Row i := by
  interval_cases i
  · exact ⟨99913, 28, by norm_num⟩
  · exact ⟨100265, 10, by norm_num⟩
  · exact ⟨99193, 47, by norm_num⟩
  · exact ⟨99047, 50, by norm_num⟩
  · exact ⟨100257, 11, by norm_num⟩
  · exact ⟨98728, 56, by norm_num⟩
  · exact ⟨99545, 39, by norm_num⟩
  · exact ⟨100173, 17, by norm_num⟩
  · exact ⟨100117, 20, by norm_num⟩
  · exact ⟨100075, 22, by norm_num⟩
  · exact ⟨100158, 18, by norm_num⟩
  · exact ⟨98185, 65, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100331 (i : ℕ) (lo : 100331 ≤ i) (hi : i ≤ 100342) : Row i := by
  interval_cases i
  · exact ⟨100265, 11, by norm_num⟩
  · exact ⟨98847, 54, by norm_num⟩
  · exact ⟨99837, 31, by norm_num⟩
  · exact ⟨100198, 16, by norm_num⟩
  · exact ⟨100257, 12, by norm_num⟩
  · exact ⟨100060, 23, by norm_num⟩
  · exact ⟨100147, 19, by norm_num⟩
  · exact ⟨99477, 41, by norm_num⟩
  · exact ⟨99258, 46, by norm_num⟩
  · exact ⟨100040, 24, by norm_num⟩
  · exact ⟨99990, 26, by norm_num⟩
  · exact ⟨99522, 40, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100343 (i : ℕ) (lo : 100343 ≤ i) (hi : i ≤ 100354) : Row i := by
  interval_cases i
  · exact ⟨100265, 12, by norm_num⟩
  · exact ⟨100173, 18, by norm_num⟩
  · exact ⟨98515, 60, by norm_num⟩
  · exact ⟨92843, 122, by norm_num⟩
  · exact ⟨100347, 0, by norm_num⟩
  · exact ⟨100347, 1, by norm_num⟩
  · exact ⟨99788, 33, by norm_num⟩
  · exact ⟨100347, 2, by norm_num⟩
  · exact ⟨100198, 17, by norm_num⟩
  · exact ⟨98207, 65, by norm_num⟩
  · exact ⟨100347, 3, by norm_num⟩
  · exact ⟨99858, 31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100355 (i : ℕ) (lo : 100355 ≤ i) (hi : i ≤ 100366) : Row i := by
  interval_cases i
  · exact ⟨97727, 72, by norm_num⟩
  · exact ⟨100265, 13, by norm_num⟩
  · exact ⟨100357, 0, by norm_num⟩
  · exact ⟨100357, 1, by norm_num⟩
  · exact ⟨96873, 83, by norm_num⟩
  · exact ⟨100357, 2, by norm_num⟩
  · exact ⟨96533, 87, by norm_num⟩
  · exact ⟨100347, 5, by norm_num⟩
  · exact ⟨100357, 3, by norm_num⟩
  · exact ⟨99698, 36, by norm_num⟩
  · exact ⟨100040, 25, by norm_num⟩
  · exact ⟨99285, 46, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100367 (i : ℕ) (lo : 100367 ≤ i) (hi : i ≤ 100378) : Row i := by
  interval_cases i
  · exact ⟨100357, 4, by norm_num⟩
  · exact ⟨100347, 6, by norm_num⟩
  · exact ⟨100198, 18, by norm_num⟩
  · exact ⟨100265, 14, by norm_num⟩
  · exact ⟨98718, 57, by norm_num⟩
  · exact ⟨100357, 5, by norm_num⟩
  · exact ⟨99197, 48, by norm_num⟩
  · exact ⟨98028, 68, by norm_num⟩
  · exact ⟨100347, 7, by norm_num⟩
  · exact ⟨97820, 71, by norm_num⟩
  · exact ⟨100257, 15, by norm_num⟩
  · exact ⟨100378, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100379 (i : ℕ) (lo : 100379 ≤ i) (hi : i ≤ 100390) : Row i := by
  interval_cases i
  · exact ⟨100378, 1, by norm_num⟩
  · exact ⟨99477, 42, by norm_num⟩
  · exact ⟨100378, 2, by norm_num⟩
  · exact ⟨99347, 45, by norm_num⟩
  · exact ⟨100347, 8, by norm_num⟩
  · exact ⟨100378, 3, by norm_num⟩
  · exact ⟨100385, 0, by norm_num⟩
  · exact ⟨100385, 1, by norm_num⟩
  · exact ⟨98847, 55, by norm_num⟩
  · exact ⟨100385, 2, by norm_num⟩
  · exact ⟨100158, 21, by norm_num⟩
  · exact ⟨100012, 27, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100391 (i : ℕ) (lo : 100391 ≤ i) (hi : i ≤ 100402) : Row i := by
  interval_cases i
  · exact ⟨100385, 3, by norm_num⟩
  · exact ⟨100347, 9, by norm_num⟩
  · exact ⟨100378, 5, by norm_num⟩
  · exact ⟨98378, 63, by norm_num⟩
  · exact ⟨100385, 4, by norm_num⟩
  · exact ⟨99990, 28, by norm_num⟩
  · exact ⟨98857, 55, by norm_num⟩
  · exact ⟨99837, 33, by norm_num⟩
  · exact ⟨100378, 6, by norm_num⟩
  · exact ⟨100385, 5, by norm_num⟩
  · exact ⟨100265, 16, by norm_num⟩
  · exact ⟨100357, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100403 (i : ℕ) (lo : 100403 ≤ i) (hi : i ≤ 100414) : Row i := by
  interval_cases i
  · exact ⟨98387, 63, by norm_num⟩
  · exact ⟨100173, 21, by norm_num⟩
  · exact ⟨99775, 35, by norm_num⟩
  · exact ⟨100385, 6, by norm_num⟩
  · exact ⟨99587, 40, by norm_num⟩
  · exact ⟨100198, 20, by norm_num⟩
  · exact ⟨99913, 31, by norm_num⟩
  · exact ⟨100257, 17, by norm_num⟩
  · exact ⟨100158, 22, by norm_num⟩
  · exact ⟨100357, 10, by norm_num⟩
  · exact ⟨100413, 0, by norm_num⟩
  · exact ⟨100413, 1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100415 (i : ℕ) (lo : 100415 ≤ i) (hi : i ≤ 100426) : Row i := by
  interval_cases i
  · exact ⟨99950, 30, by norm_num⟩
  · exact ⟨100413, 2, by norm_num⟩
  · exact ⟨100117, 24, by norm_num⟩
  · exact ⟨100265, 17, by norm_num⟩
  · exact ⟨100413, 3, by norm_num⟩
  · exact ⟨96850, 84, by norm_num⟩
  · exact ⟨100385, 8, by norm_num⟩
  · exact ⟨99197, 49, by norm_num⟩
  · exact ⟨100413, 4, by norm_num⟩
  · exact ⟨89693, 146, by norm_num⟩
  · exact ⟨100347, 12, by norm_num⟩
  · exact ⟨100173, 22, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100427 (i : ℕ) (lo : 100427 ≤ i) (hi : i ≤ 100438) : Row i := by
  interval_cases i
  · exact ⟨98887, 55, by norm_num⟩
  · exact ⟨100413, 5, by norm_num⟩
  · exact ⟨100198, 21, by norm_num⟩
  · exact ⟨100385, 9, by norm_num⟩
  · exact ⟨100053, 27, by norm_num⟩
  · exact ⟨99837, 34, by norm_num⟩
  · exact ⟨100378, 10, by norm_num⟩
  · exact ⟨100413, 6, by norm_num⟩
  · exact ⟨100357, 12, by norm_num⟩
  · exact ⟨100265, 18, by norm_num⟩
  · exact ⟨98292, 65, by norm_num⟩
  · exact ⟨100347, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100439 (i : ℕ) (lo : 100439 ≤ i) (hi : i ≤ 100450) : Row i := by
  interval_cases i
  · exact ⟨99698, 38, by norm_num⟩
  · exact ⟨100385, 10, by norm_num⟩
  · exact ⟨100413, 7, by norm_num⟩
  · exact ⟨100117, 25, by norm_num⟩
  · exact ⟨98847, 56, by norm_num⟩
  · exact ⟨100378, 11, by norm_num⟩
  · exact ⟨100067, 27, by norm_num⟩
  · exact ⟨100040, 28, by norm_num⟩
  · exact ⟨100257, 19, by norm_num⟩
  · exact ⟨100448, 0, by norm_num⟩
  · exact ⟨100448, 1, by norm_num⟩
  · exact ⟨95697, 97, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 100151 ≤ i) (hi : i ≤ 100450) : Row i := by
  by_cases hb100151 : i ≤ 100162
  · exact cases100151 i (by omega) hb100151
  by_cases hb100163 : i ≤ 100174
  · exact cases100163 i (by omega) hb100163
  by_cases hb100175 : i ≤ 100186
  · exact cases100175 i (by omega) hb100175
  by_cases hb100187 : i ≤ 100198
  · exact cases100187 i (by omega) hb100187
  by_cases hb100199 : i ≤ 100210
  · exact cases100199 i (by omega) hb100199
  by_cases hb100211 : i ≤ 100222
  · exact cases100211 i (by omega) hb100211
  by_cases hb100223 : i ≤ 100234
  · exact cases100223 i (by omega) hb100223
  by_cases hb100235 : i ≤ 100246
  · exact cases100235 i (by omega) hb100235
  by_cases hb100247 : i ≤ 100258
  · exact cases100247 i (by omega) hb100247
  by_cases hb100259 : i ≤ 100270
  · exact cases100259 i (by omega) hb100259
  by_cases hb100271 : i ≤ 100282
  · exact cases100271 i (by omega) hb100271
  by_cases hb100283 : i ≤ 100294
  · exact cases100283 i (by omega) hb100283
  by_cases hb100295 : i ≤ 100306
  · exact cases100295 i (by omega) hb100295
  by_cases hb100307 : i ≤ 100318
  · exact cases100307 i (by omega) hb100307
  by_cases hb100319 : i ≤ 100330
  · exact cases100319 i (by omega) hb100319
  by_cases hb100331 : i ≤ 100342
  · exact cases100331 i (by omega) hb100331
  by_cases hb100343 : i ≤ 100354
  · exact cases100343 i (by omega) hb100343
  by_cases hb100355 : i ≤ 100366
  · exact cases100355 i (by omega) hb100355
  by_cases hb100367 : i ≤ 100378
  · exact cases100367 i (by omega) hb100367
  by_cases hb100379 : i ≤ 100390
  · exact cases100379 i (by omega) hb100379
  by_cases hb100391 : i ≤ 100402
  · exact cases100391 i (by omega) hb100391
  by_cases hb100403 : i ≤ 100414
  · exact cases100403 i (by omega) hb100403
  by_cases hb100415 : i ≤ 100426
  · exact cases100415 i (by omega) hb100415
  by_cases hb100427 : i ≤ 100438
  · exact cases100427 i (by omega) hb100427
  exact cases100439 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a187785_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
