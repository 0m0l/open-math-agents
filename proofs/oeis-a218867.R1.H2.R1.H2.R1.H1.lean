import OMAReductions.R_oeis_a218867_R1_H2_R1_H2_R1

-- The difference and weighted-sum branches are checked in the original predicate.
open OMA.S_oeis_a218867
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, Counted i p q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50301 (i : ℕ) (lo : 50301 ≤ i) (hi : i ≤ 50310) : Row i := by
  interval_cases i
  · exact ⟨45953, 1087, by norm_num [Counted]⟩
  · exact ⟨50651, 349, by norm_num [Counted]⟩
  · exact ⟨44501, 967, by norm_num [Counted]⟩
  · exact ⟨50291, 13, by norm_num [Counted]⟩
  · exact ⟨50291, 7, by norm_num [Counted]⟩
  · exact ⟨49367, 313, by norm_num [Counted]⟩
  · exact ⟨50231, 19, by norm_num [Counted]⟩
  · exact ⟨50387, 79, by norm_num [Counted]⟩
  · exact ⟨50291, 3, by norm_num [Counted]⟩
  · exact ⟨50291, 19, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50311 (i : ℕ) (lo : 50311 ≤ i) (hi : i ≤ 50320) : Row i := by
  interval_cases i
  · exact ⟨49433, 439, by norm_num [Counted]⟩
  · exact ⟨50291, 7, by norm_num [Counted]⟩
  · exact ⟨47741, 643, by norm_num [Counted]⟩
  · exact ⟨50333, 19, by norm_num [Counted]⟩
  · exact ⟨43793, 1087, by norm_num [Counted]⟩
  · exact ⟨50123, 193, by norm_num [Counted]⟩
  · exact ⟨50291, 13, by norm_num [Counted]⟩
  · exact ⟨48821, 499, by norm_num [Counted]⟩
  · exact ⟨50291, 7, by norm_num [Counted]⟩
  · exact ⟨50333, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50321 (i : ℕ) (lo : 50321 ≤ i) (hi : i ≤ 50330) : Row i := by
  interval_cases i
  · exact ⟨49667, 109, by norm_num [Counted]⟩
  · exact ⟨49943, 379, by norm_num [Counted]⟩
  · exact ⟨49037, 643, by norm_num [Counted]⟩
  · exact ⟨50123, 67, by norm_num [Counted]⟩
  · exact ⟨49433, 223, by norm_num [Counted]⟩
  · exact ⟨50333, 7, by norm_num [Counted]⟩
  · exact ⟨44273, 1009, by norm_num [Counted]⟩
  · exact ⟨50291, 37, by norm_num [Counted]⟩
  · exact ⟨50291, 19, by norm_num [Counted]⟩
  · exact ⟨50291, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50331 (i : ℕ) (lo : 50331 ≤ i) (hi : i ≤ 50340) : Row i := by
  interval_cases i
  · exact ⟨49943, 97, by norm_num [Counted]⟩
  · exact ⟨52571, 2239, by norm_num [Counted]⟩
  · exact ⟨50291, 7, by norm_num [Counted]⟩
  · exact ⟨50291, 43, by norm_num [Counted]⟩
  · exact ⟨48821, 757, by norm_num [Counted]⟩
  · exact ⟨49667, 223, by norm_num [Counted]⟩
  · exact ⟨48821, 379, by norm_num [Counted]⟩
  · exact ⟨50651, 313, by norm_num [Counted]⟩
  · exact ⟨48677, 277, by norm_num [Counted]⟩
  · exact ⟨50333, 7, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50341 (i : ℕ) (lo : 50341 ≤ i) (hi : i ≤ 50350) : Row i := by
  interval_cases i
  · exact ⟨50123, 109, by norm_num [Counted]⟩
  · exact ⟨50333, 3, by norm_num [Counted]⟩
  · exact ⟨50291, 13, by norm_num [Counted]⟩
  · exact ⟨50363, 19, by norm_num [Counted]⟩
  · exact ⟨50231, 19, by norm_num [Counted]⟩
  · exact ⟨50333, 13, by norm_num [Counted]⟩
  · exact ⟨50333, 7, by norm_num [Counted]⟩
  · exact ⟨50291, 19, by norm_num [Counted]⟩
  · exact ⟨49433, 229, by norm_num [Counted]⟩
  · exact ⟨50363, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50351 (i : ℕ) (lo : 50351 ≤ i) (hi : i ≤ 50360) : Row i := by
  interval_cases i
  · exact ⟨50333, 3, by norm_num [Counted]⟩
  · exact ⟨50333, 19, by norm_num [Counted]⟩
  · exact ⟨46187, 2083, by norm_num [Counted]⟩
  · exact ⟨50333, 7, by norm_num [Counted]⟩
  · exact ⟨49943, 103, by norm_num [Counted]⟩
  · exact ⟨50363, 7, by norm_num [Counted]⟩
  · exact ⟨40883, 1579, by norm_num [Counted]⟩
  · exact ⟨50291, 67, by norm_num [Counted]⟩
  · exact ⟨50333, 13, by norm_num [Counted]⟩
  · exact ⟨50231, 43, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50361 (i : ℕ) (lo : 50361 ≤ i) (hi : i ≤ 50370) : Row i := by
  interval_cases i
  · exact ⟨50333, 7, by norm_num [Counted]⟩
  · exact ⟨50591, 229, by norm_num [Counted]⟩
  · exact ⟨47981, 397, by norm_num [Counted]⟩
  · exact ⟨50051, 313, by norm_num [Counted]⟩
  · exact ⟨50291, 37, by norm_num [Counted]⟩
  · exact ⟨49787, 193, by norm_num [Counted]⟩
  · exact ⟨50291, 19, by norm_num [Counted]⟩
  · exact ⟨50387, 19, by norm_num [Counted]⟩
  · exact ⟨50291, 13, by norm_num [Counted]⟩
  · exact ⟨50363, 7, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50371 (i : ℕ) (lo : 50371 ≤ i) (hi : i ≤ 50380) : Row i := by
  interval_cases i
  · exact ⟨50333, 19, by norm_num [Counted]⟩
  · exact ⟨50363, 3, by norm_num [Counted]⟩
  · exact ⟨49481, 223, by norm_num [Counted]⟩
  · exact ⟨50387, 13, by norm_num [Counted]⟩
  · exact ⟨50333, 7, by norm_num [Counted]⟩
  · exact ⟨50363, 13, by norm_num [Counted]⟩
  · exact ⟨50363, 7, by norm_num [Counted]⟩
  · exact ⟨50051, 109, by norm_num [Counted]⟩
  · exact ⟨50231, 37, by norm_num [Counted]⟩
  · exact ⟨50387, 7, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50381 (i : ℕ) (lo : 50381 ≤ i) (hi : i ≤ 50390) : Row i := by
  interval_cases i
  · exact ⟨50363, 3, by norm_num [Counted]⟩
  · exact ⟨50363, 19, by norm_num [Counted]⟩
  · exact ⟨49037, 673, by norm_num [Counted]⟩
  · exact ⟨50363, 7, by norm_num [Counted]⟩
  · exact ⟨50333, 13, by norm_num [Counted]⟩
  · exact ⟨51683, 1297, by norm_num [Counted]⟩
  · exact ⟨45953, 739, by norm_num [Counted]⟩
  · exact ⟨50291, 97, by norm_num [Counted]⟩
  · exact ⟨50363, 13, by norm_num [Counted]⟩
  · exact ⟨50333, 19, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50391 (i : ℕ) (lo : 50391 ≤ i) (hi : i ≤ 50400) : Row i := by
  interval_cases i
  · exact ⟨50363, 7, by norm_num [Counted]⟩
  · exact ⟨52391, 1999, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨50387, 7, by norm_num [Counted]⟩
  · exact ⟨49481, 457, by norm_num [Counted]⟩
  · exact ⟨50387, 3, by norm_num [Counted]⟩
  · exact ⟨49481, 229, by norm_num [Counted]⟩
  · exact ⟨50591, 193, by norm_num [Counted]⟩
  · exact ⟨47657, 457, by norm_num [Counted]⟩
  · exact ⟨50387, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50401 (i : ℕ) (lo : 50401 ≤ i) (hi : i ≤ 50410) : Row i := by
  interval_cases i
  · exact ⟨50387, 7, by norm_num [Counted]⟩
  · exact ⟨50363, 13, by norm_num [Counted]⟩
  · exact ⟨50231, 43, by norm_num [Counted]⟩
  · exact ⟨51047, 643, by norm_num [Counted]⟩
  · exact ⟨50387, 3, by norm_num [Counted]⟩
  · exact ⟨50387, 19, by norm_num [Counted]⟩
  · exact ⟨50333, 37, by norm_num [Counted]⟩
  · exact ⟨50387, 7, by norm_num [Counted]⟩
  · exact ⟨50333, 19, by norm_num [Counted]⟩
  · exact ⟨51287, 877, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50411 (i : ℕ) (lo : 50411 ≤ i) (hi : i ≤ 50420) : Row i := by
  interval_cases i
  · exact ⟨50333, 13, by norm_num [Counted]⟩
  · exact ⟨50333, 79, by norm_num [Counted]⟩
  · exact ⟨50387, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 97, by norm_num [Counted]⟩
  · exact ⟨50387, 7, by norm_num [Counted]⟩
  · exact ⟨50543, 127, by norm_num [Counted]⟩
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨50291, 127, by norm_num [Counted]⟩
  · exact ⟨50333, 43, by norm_num [Counted]⟩
  · exact ⟨50363, 19, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50421 (i : ℕ) (lo : 50421 ≤ i) (hi : i ≤ 50430) : Row i := by
  interval_cases i
  · exact ⟨48593, 457, by norm_num [Counted]⟩
  · exact ⟨50651, 229, by norm_num [Counted]⟩
  · exact ⟨48761, 277, by norm_num [Counted]⟩
  · exact ⟨50387, 37, by norm_num [Counted]⟩
  · exact ⟨50387, 19, by norm_num [Counted]⟩
  · exact ⟨50387, 13, by norm_num [Counted]⟩
  · exact ⟨43991, 1609, by norm_num [Counted]⟩
  · exact ⟨50591, 163, by norm_num [Counted]⟩
  · exact ⟨50387, 7, by norm_num [Counted]⟩
  · exact ⟨50387, 43, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50431 (i : ℕ) (lo : 50431 ≤ i) (hi : i ≤ 50440) : Row i := by
  interval_cases i
  · exact ⟨49433, 499, by norm_num [Counted]⟩
  · exact ⟨50231, 67, by norm_num [Counted]⟩
  · exact ⟨49037, 349, by norm_num [Counted]⟩
  · exact ⟨50543, 109, by norm_num [Counted]⟩
  · exact ⟨48593, 307, by norm_num [Counted]⟩
  · exact ⟨50333, 103, by norm_num [Counted]⟩
  · exact ⟨50363, 37, by norm_num [Counted]⟩
  · exact ⟨49121, 439, by norm_num [Counted]⟩
  · exact ⟨50387, 13, by norm_num [Counted]⟩
  · exact ⟨50543, 103, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50441 (i : ℕ) (lo : 50441 ≤ i) (hi : i ≤ 50450) : Row i := by
  interval_cases i
  · exact ⟨50363, 13, by norm_num [Counted]⟩
  · exact ⟨50363, 79, by norm_num [Counted]⟩
  · exact ⟨48677, 883, by norm_num [Counted]⟩
  · exact ⟨50387, 19, by norm_num [Counted]⟩
  · exact ⟨48593, 463, by norm_num [Counted]⟩
  · exact ⟨50543, 97, by norm_num [Counted]⟩
  · exact ⟨50333, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 397, by norm_num [Counted]⟩
  · exact ⟨50363, 43, by norm_num [Counted]⟩
  · exact ⟨50123, 109, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50451 (i : ℕ) (lo : 50451 ≤ i) (hi : i ≤ 50460) : Row i := by
  interval_cases i
  · exact ⟨49943, 127, by norm_num [Counted]⟩
  · exact ⟨53201, 2749, by norm_num [Counted]⟩
  · exact ⟨50231, 37, by norm_num [Counted]⟩
  · exact ⟨50387, 67, by norm_num [Counted]⟩
  · exact ⟨49481, 487, by norm_num [Counted]⟩
  · exact ⟨49787, 223, by norm_num [Counted]⟩
  · exact ⟨47501, 739, by norm_num [Counted]⟩
  · exact ⟨50651, 193, by norm_num [Counted]⟩
  · exact ⟨49481, 163, by norm_num [Counted]⟩
  · exact ⟨50363, 97, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50461 (i : ℕ) (lo : 50461 ≤ i) (hi : i ≤ 50470) : Row i := by
  interval_cases i
  · exact ⟨50387, 37, by norm_num [Counted]⟩
  · exact ⟨50333, 43, by norm_num [Counted]⟩
  · exact ⟨50387, 19, by norm_num [Counted]⟩
  · exact ⟨50543, 79, by norm_num [Counted]⟩
  · exact ⟨50387, 13, by norm_num [Counted]⟩
  · exact ⟨50387, 79, by norm_num [Counted]⟩
  · exact ⟨50333, 67, by norm_num [Counted]⟩
  · exact ⟨50231, 79, by norm_num [Counted]⟩
  · exact ⟨44777, 1423, by norm_num [Counted]⟩
  · exact ⟨50777, 307, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50471 (i : ℕ) (lo : 50471 ≤ i) (hi : i ≤ 50480) : Row i := by
  interval_cases i
  · exact ⟨48593, 313, by norm_num [Counted]⟩
  · exact ⟨50363, 109, by norm_num [Counted]⟩
  · exact ⟨50387, 43, by norm_num [Counted]⟩
  · exact ⟨50363, 37, by norm_num [Counted]⟩
  · exact ⟨49367, 277, by norm_num [Counted]⟩
  · exact ⟨50543, 67, by norm_num [Counted]⟩
  · exact ⟨50363, 19, by norm_num [Counted]⟩
  · exact ⟨48341, 2137, by norm_num [Counted]⟩
  · exact ⟨49481, 499, by norm_num [Counted]⟩
  · exact ⟨49811, 223, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50481 (i : ℕ) (lo : 50481 ≤ i) (hi : i ≤ 50490) : Row i := by
  interval_cases i
  · exact ⟨50333, 37, by norm_num [Counted]⟩
  · exact ⟨50591, 109, by norm_num [Counted]⟩
  · exact ⟨48821, 277, by norm_num [Counted]⟩
  · exact ⟨50387, 97, by norm_num [Counted]⟩
  · exact ⟨50291, 97, by norm_num [Counted]⟩
  · exact ⟨43067, 2473, by norm_num [Counted]⟩
  · exact ⟨50051, 109, by norm_num [Counted]⟩
  · exact ⟨50591, 103, by norm_num [Counted]⟩
  · exact ⟨50231, 43, by norm_num [Counted]⟩
  · exact ⟨50387, 103, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50491 (i : ℕ) (lo : 50491 ≤ i) (hi : i ≤ 50500) : Row i := by
  interval_cases i
  · exact ⟨50333, 79, by norm_num [Counted]⟩
  · exact ⟨50363, 43, by norm_num [Counted]⟩
  · exact ⟨44777, 1429, by norm_num [Counted]⟩
  · exact ⟨50591, 97, by norm_num [Counted]⟩
  · exact ⟨49121, 229, by norm_num [Counted]⟩
  · exact ⟨50387, 109, by norm_num [Counted]⟩
  · exact ⟨50363, 67, by norm_num [Counted]⟩
  · exact ⟨50387, 37, by norm_num [Counted]⟩
  · exact ⟨50231, 67, by norm_num [Counted]⟩
  · exact ⟨50543, 43, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50501 (i : ℕ) (lo : 50501 ≤ i) (hi : i ≤ 50510) : Row i := by
  interval_cases i
  · exact ⟨50387, 19, by norm_num [Counted]⟩
  · exact ⟨50123, 379, by norm_num [Counted]⟩
  · exact ⟨47657, 1423, by norm_num [Counted]⟩
  · exact ⟨50123, 127, by norm_num [Counted]⟩
  · exact ⟨50333, 43, by norm_num [Counted]⟩
  · exact ⟨50543, 37, by norm_num [Counted]⟩
  · exact ⟨48413, 349, by norm_num [Counted]⟩
  · exact ⟨50231, 277, by norm_num [Counted]⟩
  · exact ⟨50291, 109, by norm_num [Counted]⟩
  · exact ⟨49463, 349, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50511 (i : ℕ) (lo : 50511 ≤ i) (hi : i ≤ 50520) : Row i := by
  interval_cases i
  · exact ⟨50363, 37, by norm_num [Counted]⟩
  · exact ⟨50591, 79, by norm_num [Counted]⟩
  · exact ⟨50291, 37, by norm_num [Counted]⟩
  · exact ⟨50387, 127, by norm_num [Counted]⟩
  · exact ⟨49037, 739, by norm_num [Counted]⟩
  · exact ⟨50387, 43, by norm_num [Counted]⟩
  · exact ⟨49121, 349, by norm_num [Counted]⟩
  · exact ⟨51287, 769, by norm_num [Counted]⟩
  · exact ⟨48677, 307, by norm_num [Counted]⟩
  · exact ⟨50291, 229, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50521 (i : ℕ) (lo : 50521 ≤ i) (hi : i ≤ 50530) : Row i := by
  interval_cases i
  · exact ⟨50387, 67, by norm_num [Counted]⟩
  · exact ⟨50231, 97, by norm_num [Counted]⟩
  · exact ⟨48527, 499, by norm_num [Counted]⟩
  · exact ⟨50543, 19, by norm_num [Counted]⟩
  · exact ⟨50123, 67, by norm_num [Counted]⟩
  · exact ⟨50363, 163, by norm_num [Counted]⟩
  · exact ⟨50333, 97, by norm_num [Counted]⟩
  · exact ⟨50291, 79, by norm_num [Counted]⟩
  · exact ⟨48677, 463, by norm_num [Counted]⟩
  · exact ⟨50543, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50531 (i : ℕ) (lo : 50531 ≤ i) (hi : i ≤ 50540) : Row i := by
  interval_cases i
  · exact ⟨43973, 1093, by norm_num [Counted]⟩
  · exact ⟨44963, 5569, by norm_num [Counted]⟩
  · exact ⟨47147, 1693, by norm_num [Counted]⟩
  · exact ⟨50333, 67, by norm_num [Counted]⟩
  · exact ⟨50387, 37, by norm_num [Counted]⟩
  · exact ⟨50543, 7, by norm_num [Counted]⟩
  · exact ⟨46103, 739, by norm_num [Counted]⟩
  · exact ⟨50231, 307, by norm_num [Counted]⟩
  · exact ⟨50333, 103, by norm_num [Counted]⟩
  · exact ⟨50231, 103, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50541 (i : ℕ) (lo : 50541 ≤ i) (hi : i ≤ 50550) : Row i := by
  interval_cases i
  · exact ⟨49433, 277, by norm_num [Counted]⟩
  · exact ⟨50651, 109, by norm_num [Counted]⟩
  · exact ⟨44021, 1087, by norm_num [Counted]⟩
  · exact ⟨50231, 313, by norm_num [Counted]⟩
  · exact ⟨50387, 79, by norm_num [Counted]⟩
  · exact ⟨48527, 673, by norm_num [Counted]⟩
  · exact ⟨50231, 79, by norm_num [Counted]⟩
  · exact ⟨50591, 43, by norm_num [Counted]⟩
  · exact ⟨50291, 43, by norm_num [Counted]⟩
  · exact ⟨50543, 7, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50551 (i : ℕ) (lo : 50551 ≤ i) (hi : i ≤ 50560) : Row i := by
  interval_cases i
  · exact ⟨50333, 109, by norm_num [Counted]⟩
  · exact ⟨50543, 3, by norm_num [Counted]⟩
  · exact ⟨49037, 379, by norm_num [Counted]⟩
  · exact ⟨50591, 37, by norm_num [Counted]⟩
  · exact ⟨50333, 37, by norm_num [Counted]⟩
  · exact ⟨50543, 13, by norm_num [Counted]⟩
  · exact ⟨50543, 7, by norm_num [Counted]⟩
  · exact ⟨50231, 109, by norm_num [Counted]⟩
  · exact ⟨50387, 43, by norm_num [Counted]⟩
  · exact ⟨51047, 487, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50561 (i : ℕ) (lo : 50561 ≤ i) (hi : i ≤ 50570) : Row i := by
  interval_cases i
  · exact ⟨50543, 3, by norm_num [Counted]⟩
  · exact ⟨50543, 19, by norm_num [Counted]⟩
  · exact ⟨47717, 1423, by norm_num [Counted]⟩
  · exact ⟨50543, 7, by norm_num [Counted]⟩
  · exact ⟨44777, 1447, by norm_num [Counted]⟩
  · exact ⟨53003, 2437, by norm_num [Counted]⟩
  · exact ⟨45953, 769, by norm_num [Counted]⟩
  · exact ⟨50291, 277, by norm_num [Counted]⟩
  · exact ⟨50543, 13, by norm_num [Counted]⟩
  · exact ⟨50333, 79, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50571 (i : ℕ) (lo : 50571 ≤ i) (hi : i ≤ 50580) : Row i := by
  interval_cases i
  · exact ⟨50543, 7, by norm_num [Counted]⟩
  · exact ⟨50591, 19, by norm_num [Counted]⟩
  · exact ⟨49811, 127, by norm_num [Counted]⟩
  · exact ⟨49667, 907, by norm_num [Counted]⟩
  · exact ⟨49037, 769, by norm_num [Counted]⟩
  · exact ⟨47297, 1093, by norm_num [Counted]⟩
  · exact ⟨48821, 439, by norm_num [Counted]⟩
  · exact ⟨50591, 13, by norm_num [Counted]⟩
  · exact ⟨48197, 397, by norm_num [Counted]⟩
  · exact ⟨50543, 37, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50581 (i : ℕ) (lo : 50581 ≤ i) (hi : i ≤ 50590) : Row i := by
  interval_cases i
  · exact ⟨50543, 19, by norm_num [Counted]⟩
  · exact ⟨50543, 13, by norm_num [Counted]⟩
  · exact ⟨49811, 193, by norm_num [Counted]⟩
  · exact ⟨50591, 7, by norm_num [Counted]⟩
  · exact ⟨50543, 7, by norm_num [Counted]⟩
  · exact ⟨50543, 43, by norm_num [Counted]⟩
  · exact ⟨50333, 127, by norm_num [Counted]⟩
  · exact ⟨50387, 67, by norm_num [Counted]⟩
  · exact ⟨49481, 277, by norm_num [Counted]⟩
  · exact ⟨51047, 457, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50591 (i : ℕ) (lo : 50591 ≤ i) (hi : i ≤ 50600) : Row i := by
  interval_cases i
  · exact ⟨50333, 43, by norm_num [Counted]⟩
  · exact ⟨50363, 229, by norm_num [Counted]⟩
  · exact ⟨50387, 103, by norm_num [Counted]⟩
  · exact ⟨45767, 1609, by norm_num [Counted]⟩
  · exact ⟨50543, 13, by norm_num [Counted]⟩
  · exact ⟨50993, 397, by norm_num [Counted]⟩
  · exact ⟨50123, 79, by norm_num [Counted]⟩
  · exact ⟨50591, 7, by norm_num [Counted]⟩
  · exact ⟨49121, 739, by norm_num [Counted]⟩
  · exact ⟨50591, 3, by norm_num [Counted]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 50301 ≤ i) (hi : i ≤ 50600) : Row i := by
  by_cases hb50301 : i ≤ 50310
  · exact cases50301 i (by omega) hb50301
  by_cases hb50311 : i ≤ 50320
  · exact cases50311 i (by omega) hb50311
  by_cases hb50321 : i ≤ 50330
  · exact cases50321 i (by omega) hb50321
  by_cases hb50331 : i ≤ 50340
  · exact cases50331 i (by omega) hb50331
  by_cases hb50341 : i ≤ 50350
  · exact cases50341 i (by omega) hb50341
  by_cases hb50351 : i ≤ 50360
  · exact cases50351 i (by omega) hb50351
  by_cases hb50361 : i ≤ 50370
  · exact cases50361 i (by omega) hb50361
  by_cases hb50371 : i ≤ 50380
  · exact cases50371 i (by omega) hb50371
  by_cases hb50381 : i ≤ 50390
  · exact cases50381 i (by omega) hb50381
  by_cases hb50391 : i ≤ 50400
  · exact cases50391 i (by omega) hb50391
  by_cases hb50401 : i ≤ 50410
  · exact cases50401 i (by omega) hb50401
  by_cases hb50411 : i ≤ 50420
  · exact cases50411 i (by omega) hb50411
  by_cases hb50421 : i ≤ 50430
  · exact cases50421 i (by omega) hb50421
  by_cases hb50431 : i ≤ 50440
  · exact cases50431 i (by omega) hb50431
  by_cases hb50441 : i ≤ 50450
  · exact cases50441 i (by omega) hb50441
  by_cases hb50451 : i ≤ 50460
  · exact cases50451 i (by omega) hb50451
  by_cases hb50461 : i ≤ 50470
  · exact cases50461 i (by omega) hb50461
  by_cases hb50471 : i ≤ 50480
  · exact cases50471 i (by omega) hb50471
  by_cases hb50481 : i ≤ 50490
  · exact cases50481 i (by omega) hb50481
  by_cases hb50491 : i ≤ 50500
  · exact cases50491 i (by omega) hb50491
  by_cases hb50501 : i ≤ 50510
  · exact cases50501 i (by omega) hb50501
  by_cases hb50511 : i ≤ 50520
  · exact cases50511 i (by omega) hb50511
  by_cases hb50521 : i ≤ 50530
  · exact cases50521 i (by omega) hb50521
  by_cases hb50531 : i ≤ 50540
  · exact cases50531 i (by omega) hb50531
  by_cases hb50541 : i ≤ 50550
  · exact cases50541 i (by omega) hb50541
  by_cases hb50551 : i ≤ 50560
  · exact cases50551 i (by omega) hb50551
  by_cases hb50561 : i ≤ 50570
  · exact cases50561 i (by omega) hb50561
  by_cases hb50571 : i ≤ 50580
  · exact cases50571 i (by omega) hb50571
  by_cases hb50581 : i ≤ 50590
  · exact cases50581 i (by omega) hb50581
  exact cases50591 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a218867_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  exact allCases n (by omega) hhi
