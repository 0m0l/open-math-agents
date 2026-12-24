import OMAReductions.R_oeis_a232398_R1_H2_R1_H2_R1

-- Choose the exponents in increasing order, allowing equality.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ i = p + (2^k - k) + (2^m - m)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50151 (i : ℕ) (lo : 50151 ≤ i) (hi : i ≤ 50165) : Row i := by
  interval_cases i
  · exact ⟨50147, 2, 2, by norm_num⟩
  · exact ⟨50123, 2, 5, by norm_num⟩
  · exact ⟨50147, 1, 3, by norm_num⟩
  · exact ⟨50147, 2, 3, by norm_num⟩
  · exact ⟨50153, 1, 1, by norm_num⟩
  · exact ⟨50153, 1, 2, by norm_num⟩
  · exact ⟨50153, 2, 2, by norm_num⟩
  · exact ⟨50129, 2, 5, by norm_num⟩
  · exact ⟨50153, 1, 3, by norm_num⟩
  · exact ⟨50153, 2, 3, by norm_num⟩
  · exact ⟨50159, 1, 1, by norm_num⟩
  · exact ⟨50159, 1, 2, by norm_num⟩
  · exact ⟨50159, 2, 2, by norm_num⟩
  · exact ⟨50147, 3, 4, by norm_num⟩
  · exact ⟨50159, 1, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50166 (i : ℕ) (lo : 50166 ≤ i) (hi : i ≤ 50180) : Row i := by
  interval_cases i
  · exact ⟨50159, 2, 3, by norm_num⟩
  · exact ⟨50153, 2, 4, by norm_num⟩
  · exact ⟨50129, 4, 5, by norm_num⟩
  · exact ⟨50159, 3, 3, by norm_num⟩
  · exact ⟨50153, 3, 4, by norm_num⟩
  · exact ⟨50147, 4, 4, by norm_num⟩
  · exact ⟨50159, 1, 4, by norm_num⟩
  · exact ⟨50159, 2, 4, by norm_num⟩
  · exact ⟨50111, 3, 6, by norm_num⟩
  · exact ⟨50147, 1, 5, by norm_num⟩
  · exact ⟨50159, 3, 4, by norm_num⟩
  · exact ⟨50153, 4, 4, by norm_num⟩
  · exact ⟨50119, 1, 6, by norm_num⟩
  · exact ⟨50177, 1, 1, by norm_num⟩
  · exact ⟨50177, 1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50181 (i : ℕ) (lo : 50181 ≤ i) (hi : i ≤ 50195) : Row i := by
  interval_cases i
  · exact ⟨50177, 2, 2, by norm_num⟩
  · exact ⟨50153, 2, 5, by norm_num⟩
  · exact ⟨50177, 1, 3, by norm_num⟩
  · exact ⟨50177, 2, 3, by norm_num⟩
  · exact ⟨50153, 3, 5, by norm_num⟩
  · exact ⟨50147, 4, 5, by norm_num⟩
  · exact ⟨50177, 3, 3, by norm_num⟩
  · exact ⟨50159, 2, 5, by norm_num⟩
  · exact ⟨50129, 2, 6, by norm_num⟩
  · exact ⟨50177, 1, 4, by norm_num⟩
  · exact ⟨50177, 2, 4, by norm_num⟩
  · exact ⟨50153, 4, 5, by norm_num⟩
  · exact ⟨50123, 4, 6, by norm_num⟩
  · exact ⟨50177, 3, 4, by norm_num⟩
  · exact ⟨50069, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50196 (i : ℕ) (lo : 50196 ≤ i) (hi : i ≤ 50210) : Row i := by
  interval_cases i
  · exact ⟨50111, 5, 6, by norm_num⟩
  · exact ⟨49937, 4, 8, by norm_num⟩
  · exact ⟨50159, 4, 5, by norm_num⟩
  · exact ⟨50129, 4, 6, by norm_num⟩
  · exact ⟨50077, 2, 7, by norm_num⟩
  · exact ⟨50177, 4, 4, by norm_num⟩
  · exact ⟨50069, 4, 7, by norm_num⟩
  · exact ⟨50087, 6, 6, by norm_num⟩
  · exact ⟨50119, 5, 6, by norm_num⟩
  · exact ⟨50177, 1, 5, by norm_num⟩
  · exact ⟨50177, 2, 5, by norm_num⟩
  · exact ⟨50153, 5, 5, by norm_num⟩
  · exact ⟨50123, 5, 6, by norm_num⟩
  · exact ⟨50207, 1, 1, by norm_num⟩
  · exact ⟨50207, 1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50211 (i : ℕ) (lo : 50211 ≤ i) (hi : i ≤ 50225) : Row i := by
  interval_cases i
  · exact ⟨50207, 2, 2, by norm_num⟩
  · exact ⟨50153, 1, 6, by norm_num⟩
  · exact ⟨50207, 1, 3, by norm_num⟩
  · exact ⟨50207, 2, 3, by norm_num⟩
  · exact ⟨50093, 1, 7, by norm_num⟩
  · exact ⟨50177, 4, 5, by norm_num⟩
  · exact ⟨50207, 3, 3, by norm_num⟩
  · exact ⟨50159, 1, 6, by norm_num⟩
  · exact ⟨50159, 2, 6, by norm_num⟩
  · exact ⟨50207, 1, 4, by norm_num⟩
  · exact ⟨50207, 2, 4, by norm_num⟩
  · exact ⟨50159, 3, 6, by norm_num⟩
  · exact ⟨50221, 1, 1, by norm_num⟩
  · exact ⟨50221, 1, 2, by norm_num⟩
  · exact ⟨50221, 2, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50226 (i : ℕ) (lo : 50226 ≤ i) (hi : i ≤ 50240) : Row i := by
  interval_cases i
  · exact ⟨50093, 4, 7, by norm_num⟩
  · exact ⟨50221, 1, 3, by norm_num⟩
  · exact ⟨50221, 2, 3, by norm_num⟩
  · exact ⟨50227, 1, 1, by norm_num⟩
  · exact ⟨50227, 1, 2, by norm_num⟩
  · exact ⟨50227, 2, 2, by norm_num⟩
  · exact ⟨50147, 5, 6, by norm_num⟩
  · exact ⟨50231, 1, 1, by norm_num⟩
  · exact ⟨50231, 1, 2, by norm_num⟩
  · exact ⟨50231, 2, 2, by norm_num⟩
  · exact ⟨50207, 2, 5, by norm_num⟩
  · exact ⟨50231, 1, 3, by norm_num⟩
  · exact ⟨50231, 2, 3, by norm_num⟩
  · exact ⟨50207, 3, 5, by norm_num⟩
  · exact ⟨50227, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50241 (i : ℕ) (lo : 50241 ≤ i) (hi : i ≤ 50255) : Row i := by
  interval_cases i
  · exact ⟨50231, 3, 3, by norm_num⟩
  · exact ⟨50119, 2, 7, by norm_num⟩
  · exact ⟨49993, 2, 8, by norm_num⟩
  · exact ⟨50231, 1, 4, by norm_num⟩
  · exact ⟨50231, 2, 4, by norm_num⟩
  · exact ⟨50207, 4, 5, by norm_num⟩
  · exact ⟨50177, 4, 6, by norm_num⟩
  · exact ⟨50231, 3, 4, by norm_num⟩
  · exact ⟨50221, 1, 5, by norm_num⟩
  · exact ⟨50221, 2, 5, by norm_num⟩
  · exact ⟨50227, 4, 4, by norm_num⟩
  · exact ⟨50129, 2, 7, by norm_num⟩
  · exact ⟨50221, 3, 5, by norm_num⟩
  · exact ⟨50131, 2, 7, by norm_num⟩
  · exact ⟨50231, 4, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50256 (i : ℕ) (lo : 50256 ≤ i) (hi : i ≤ 50270) : Row i := by
  interval_cases i
  · exact ⟨50227, 2, 5, by norm_num⟩
  · exact ⟨50131, 3, 7, by norm_num⟩
  · exact ⟨49697, 6, 9, by norm_num⟩
  · exact ⟨50231, 1, 5, by norm_num⟩
  · exact ⟨50231, 2, 5, by norm_num⟩
  · exact ⟨50207, 5, 5, by norm_num⟩
  · exact ⟨50177, 5, 6, by norm_num⟩
  · exact ⟨50261, 1, 1, by norm_num⟩
  · exact ⟨50261, 1, 2, by norm_num⟩
  · exact ⟨50263, 1, 1, by norm_num⟩
  · exact ⟨50263, 1, 2, by norm_num⟩
  · exact ⟨50263, 2, 2, by norm_num⟩
  · exact ⟨50261, 2, 3, by norm_num⟩
  · exact ⟨50263, 1, 3, by norm_num⟩
  · exact ⟨50263, 2, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50271 (i : ℕ) (lo : 50271 ≤ i) (hi : i ≤ 50285) : Row i := by
  interval_cases i
  · exact ⟨50261, 3, 3, by norm_num⟩
  · exact ⟨50093, 6, 7, by norm_num⟩
  · exact ⟨50263, 3, 3, by norm_num⟩
  · exact ⟨50261, 1, 4, by norm_num⟩
  · exact ⟨50273, 1, 1, by norm_num⟩
  · exact ⟨50273, 1, 2, by norm_num⟩
  · exact ⟨50273, 2, 2, by norm_num⟩
  · exact ⟨50261, 3, 4, by norm_num⟩
  · exact ⟨50273, 1, 3, by norm_num⟩
  · exact ⟨50273, 2, 3, by norm_num⟩
  · exact ⟨50227, 5, 5, by norm_num⟩
  · exact ⟨50159, 2, 7, by norm_num⟩
  · exact ⟨50273, 3, 3, by norm_num⟩
  · exact ⟨50221, 3, 6, by norm_num⟩
  · exact ⟨50261, 4, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50286 (i : ℕ) (lo : 50286 ≤ i) (hi : i ≤ 50300) : Row i := by
  interval_cases i
  · exact ⟨50273, 1, 4, by norm_num⟩
  · exact ⟨50273, 2, 4, by norm_num⟩
  · exact ⟨49919, 7, 8, by norm_num⟩
  · exact ⟨50287, 1, 1, by norm_num⟩
  · exact ⟨50287, 1, 2, by norm_num⟩
  · exact ⟨50287, 2, 2, by norm_num⟩
  · exact ⟨50263, 2, 5, by norm_num⟩
  · exact ⟨50291, 1, 1, by norm_num⟩
  · exact ⟨50291, 1, 2, by norm_num⟩
  · exact ⟨50291, 2, 2, by norm_num⟩
  · exact ⟨50047, 1, 8, by norm_num⟩
  · exact ⟨50291, 1, 3, by norm_num⟩
  · exact ⟨50291, 2, 3, by norm_num⟩
  · exact ⟨50177, 1, 7, by norm_num⟩
  · exact ⟨50287, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50301 (i : ℕ) (lo : 50301 ≤ i) (hi : i ≤ 50315) : Row i := by
  interval_cases i
  · exact ⟨50291, 3, 3, by norm_num⟩
  · exact ⟨50273, 2, 5, by norm_num⟩
  · exact ⟨50177, 3, 7, by norm_num⟩
  · exact ⟨50291, 1, 4, by norm_num⟩
  · exact ⟨50291, 2, 4, by norm_num⟩
  · exact ⟨50221, 5, 6, by norm_num⟩
  · exact ⟨50159, 5, 7, by norm_num⟩
  · exact ⟨50291, 3, 4, by norm_num⟩
  · exact ⟨49801, 3, 9, by norm_num⟩
  · exact ⟨50177, 4, 7, by norm_num⟩
  · exact ⟨50287, 4, 4, by norm_num⟩
  · exact ⟨50273, 4, 5, by norm_num⟩
  · exact ⟨50311, 1, 1, by norm_num⟩
  · exact ⟨50311, 1, 2, by norm_num⟩
  · exact ⟨50311, 2, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50316 (i : ℕ) (lo : 50316 ≤ i) (hi : i ≤ 50330) : Row i := by
  interval_cases i
  · exact ⟨50287, 2, 5, by norm_num⟩
  · exact ⟨50311, 1, 3, by norm_num⟩
  · exact ⟨50311, 2, 3, by norm_num⟩
  · exact ⟨50291, 1, 5, by norm_num⟩
  · exact ⟨50291, 2, 5, by norm_num⟩
  · exact ⟨50311, 3, 3, by norm_num⟩
  · exact ⟨50263, 1, 6, by norm_num⟩
  · exact ⟨50321, 1, 1, by norm_num⟩
  · exact ⟨50321, 1, 2, by norm_num⟩
  · exact ⟨50321, 2, 2, by norm_num⟩
  · exact ⟨50287, 4, 5, by norm_num⟩
  · exact ⟨50321, 1, 3, by norm_num⟩
  · exact ⟨50321, 2, 3, by norm_num⟩
  · exact ⟨50207, 1, 7, by norm_num⟩
  · exact ⟨50291, 4, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50331 (i : ℕ) (lo : 50331 ≤ i) (hi : i ≤ 50345) : Row i := by
  interval_cases i
  · exact ⟨50329, 1, 1, by norm_num⟩
  · exact ⟨50329, 1, 2, by norm_num⟩
  · exact ⟨50329, 2, 2, by norm_num⟩
  · exact ⟨50321, 1, 4, by norm_num⟩
  · exact ⟨50333, 1, 1, by norm_num⟩
  · exact ⟨50333, 1, 2, by norm_num⟩
  · exact ⟨50333, 2, 2, by norm_num⟩
  · exact ⟨50321, 3, 4, by norm_num⟩
  · exact ⟨50333, 1, 3, by norm_num⟩
  · exact ⟨50333, 2, 3, by norm_num⟩
  · exact ⟨50287, 5, 5, by norm_num⟩
  · exact ⟨50329, 1, 4, by norm_num⟩
  · exact ⟨50341, 1, 1, by norm_num⟩
  · exact ⟨50341, 1, 2, by norm_num⟩
  · exact ⟨50341, 2, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50346 (i : ℕ) (lo : 50346 ≤ i) (hi : i ≤ 50360) : Row i := by
  interval_cases i
  · exact ⟨50333, 1, 4, by norm_num⟩
  · exact ⟨50341, 1, 3, by norm_num⟩
  · exact ⟨50341, 2, 3, by norm_num⟩
  · exact ⟨50321, 1, 5, by norm_num⟩
  · exact ⟨50333, 3, 4, by norm_num⟩
  · exact ⟨50341, 3, 3, by norm_num⟩
  · exact ⟨50077, 5, 8, by norm_num⟩
  · exact ⟨50329, 4, 4, by norm_num⟩
  · exact ⟨50341, 1, 4, by norm_num⟩
  · exact ⟨50341, 2, 4, by norm_num⟩
  · exact ⟨50177, 6, 7, by norm_num⟩
  · exact ⟨50333, 4, 4, by norm_num⟩
  · exact ⟨50341, 3, 4, by norm_num⟩
  · exact ⟨50053, 6, 8, by norm_num⟩
  · exact ⟨50321, 4, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50361 (i : ℕ) (lo : 50361 ≤ i) (hi : i ≤ 50375) : Row i := by
  interval_cases i
  · exact ⟨50359, 1, 1, by norm_num⟩
  · exact ⟨50359, 1, 2, by norm_num⟩
  · exact ⟨50359, 2, 2, by norm_num⟩
  · exact ⟨50231, 4, 7, by norm_num⟩
  · exact ⟨50363, 1, 1, by norm_num⟩
  · exact ⟨50363, 1, 2, by norm_num⟩
  · exact ⟨50363, 2, 2, by norm_num⟩
  · exact ⟨50329, 4, 5, by norm_num⟩
  · exact ⟨50363, 1, 3, by norm_num⟩
  · exact ⟨50363, 2, 3, by norm_num⟩
  · exact ⟨50311, 2, 6, by norm_num⟩
  · exact ⟨50359, 1, 4, by norm_num⟩
  · exact ⟨50363, 3, 3, by norm_num⟩
  · exact ⟨50311, 3, 6, by norm_num⟩
  · exact ⟨50321, 5, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50376 (i : ℕ) (lo : 50376 ≤ i) (hi : i ≤ 50390) : Row i := by
  interval_cases i
  · exact ⟨50363, 1, 4, by norm_num⟩
  · exact ⟨50363, 2, 4, by norm_num⟩
  · exact ⟨50129, 1, 8, by norm_num⟩
  · exact ⟨50377, 1, 1, by norm_num⟩
  · exact ⟨50377, 1, 2, by norm_num⟩
  · exact ⟨50377, 2, 2, by norm_num⟩
  · exact ⟨50129, 3, 8, by norm_num⟩
  · exact ⟨50377, 1, 3, by norm_num⟩
  · exact ⟨50377, 2, 3, by norm_num⟩
  · exact ⟨50383, 1, 1, by norm_num⟩
  · exact ⟨50383, 1, 2, by norm_num⟩
  · exact ⟨50383, 2, 2, by norm_num⟩
  · exact ⟨50359, 2, 5, by norm_num⟩
  · exact ⟨50387, 1, 1, by norm_num⟩
  · exact ⟨50387, 1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50391 (i : ℕ) (lo : 50391 ≤ i) (hi : i ≤ 50405) : Row i := by
  interval_cases i
  · exact ⟨50387, 2, 2, by norm_num⟩
  · exact ⟨50363, 2, 5, by norm_num⟩
  · exact ⟨50387, 1, 3, by norm_num⟩
  · exact ⟨50387, 2, 3, by norm_num⟩
  · exact ⟨50363, 3, 5, by norm_num⟩
  · exact ⟨50383, 1, 4, by norm_num⟩
  · exact ⟨50387, 3, 3, by norm_num⟩
  · exact ⟨50359, 4, 5, by norm_num⟩
  · exact ⟨50329, 4, 6, by norm_num⟩
  · exact ⟨50387, 1, 4, by norm_num⟩
  · exact ⟨50387, 2, 4, by norm_num⟩
  · exact ⟨50363, 4, 5, by norm_num⟩
  · exact ⟨50333, 4, 6, by norm_num⟩
  · exact ⟨50387, 3, 4, by norm_num⟩
  · exact ⟨50377, 1, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50406 (i : ℕ) (lo : 50406 ≤ i) (hi : i ≤ 50420) : Row i := by
  interval_cases i
  · exact ⟨50377, 2, 5, by norm_num⟩
  · exact ⟨50383, 4, 4, by norm_num⟩
  · exact ⟨50159, 1, 8, by norm_num⟩
  · exact ⟨50377, 3, 5, by norm_num⟩
  · exact ⟨50287, 2, 7, by norm_num⟩
  · exact ⟨50387, 4, 4, by norm_num⟩
  · exact ⟨50383, 2, 5, by norm_num⟩
  · exact ⟨50411, 1, 1, by norm_num⟩
  · exact ⟨50411, 1, 2, by norm_num⟩
  · exact ⟨50411, 2, 2, by norm_num⟩
  · exact ⟨50387, 2, 5, by norm_num⟩
  · exact ⟨50411, 1, 3, by norm_num⟩
  · exact ⟨50411, 2, 3, by norm_num⟩
  · exact ⟨50417, 1, 1, by norm_num⟩
  · exact ⟨50417, 1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50421 (i : ℕ) (lo : 50421 ≤ i) (hi : i ≤ 50435) : Row i := by
  interval_cases i
  · exact ⟨50417, 2, 2, by norm_num⟩
  · exact ⟨50383, 4, 5, by norm_num⟩
  · exact ⟨50417, 1, 3, by norm_num⟩
  · exact ⟨50417, 2, 3, by norm_num⟩
  · exact ⟨50423, 1, 1, by norm_num⟩
  · exact ⟨50423, 1, 2, by norm_num⟩
  · exact ⟨50423, 2, 2, by norm_num⟩
  · exact ⟨50411, 3, 4, by norm_num⟩
  · exact ⟨50423, 1, 3, by norm_num⟩
  · exact ⟨50423, 2, 3, by norm_num⟩
  · exact ⟨50417, 2, 4, by norm_num⟩
  · exact ⟨49927, 2, 9, by norm_num⟩
  · exact ⟨50423, 3, 3, by norm_num⟩
  · exact ⟨50417, 3, 4, by norm_num⟩
  · exact ⟨50411, 4, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50436 (i : ℕ) (lo : 50436 ≤ i) (hi : i ≤ 50450) : Row i := by
  interval_cases i
  · exact ⟨50423, 1, 4, by norm_num⟩
  · exact ⟨50423, 2, 4, by norm_num⟩
  · exact ⟨50069, 7, 8, by norm_num⟩
  · exact ⟨50411, 1, 5, by norm_num⟩
  · exact ⟨50423, 3, 4, by norm_num⟩
  · exact ⟨50417, 4, 4, by norm_num⟩
  · exact ⟨50383, 1, 6, by norm_num⟩
  · exact ⟨50441, 1, 1, by norm_num⟩
  · exact ⟨50441, 1, 2, by norm_num⟩
  · exact ⟨50441, 2, 2, by norm_num⟩
  · exact ⟨50417, 2, 5, by norm_num⟩
  · exact ⟨50441, 1, 3, by norm_num⟩
  · exact ⟨50441, 2, 3, by norm_num⟩
  · exact ⟨50417, 3, 5, by norm_num⟩
  · exact ⟨50411, 4, 5, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 50151 ≤ i) (hi : i ≤ 50450) : Row i := by
  by_cases hb50151 : i ≤ 50165
  · exact cases50151 i (by omega) hb50151
  by_cases hb50166 : i ≤ 50180
  · exact cases50166 i (by omega) hb50166
  by_cases hb50181 : i ≤ 50195
  · exact cases50181 i (by omega) hb50181
  by_cases hb50196 : i ≤ 50210
  · exact cases50196 i (by omega) hb50196
  by_cases hb50211 : i ≤ 50225
  · exact cases50211 i (by omega) hb50211
  by_cases hb50226 : i ≤ 50240
  · exact cases50226 i (by omega) hb50226
  by_cases hb50241 : i ≤ 50255
  · exact cases50241 i (by omega) hb50241
  by_cases hb50256 : i ≤ 50270
  · exact cases50256 i (by omega) hb50256
  by_cases hb50271 : i ≤ 50285
  · exact cases50271 i (by omega) hb50271
  by_cases hb50286 : i ≤ 50300
  · exact cases50286 i (by omega) hb50286
  by_cases hb50301 : i ≤ 50315
  · exact cases50301 i (by omega) hb50301
  by_cases hb50316 : i ≤ 50330
  · exact cases50316 i (by omega) hb50316
  by_cases hb50331 : i ≤ 50345
  · exact cases50331 i (by omega) hb50331
  by_cases hb50346 : i ≤ 50360
  · exact cases50346 i (by omega) hb50346
  by_cases hb50361 : i ≤ 50375
  · exact cases50361 i (by omega) hb50361
  by_cases hb50376 : i ≤ 50390
  · exact cases50376 i (by omega) hb50376
  by_cases hb50391 : i ≤ 50405
  · exact cases50391 i (by omega) hb50391
  by_cases hb50406 : i ≤ 50420
  · exact cases50406 i (by omega) hb50406
  by_cases hb50421 : i ≤ 50435
  · exact cases50421 i (by omega) hb50421
  exact cases50436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a232398_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
