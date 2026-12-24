import OMAReductions.R_oeis_a232398_R1_H2_R1_H2_R1_H2_R1

-- Choose the exponents in increasing order, allowing equality.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ i = p + (2^k - k) + (2^m - m)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50451 (i : ℕ) (lo : 50451 ≤ i) (hi : i ≤ 50465) : Row i := by
  interval_cases i
  · exact ⟨50423, 1, 5, by norm_num⟩
  · exact ⟨50423, 2, 5, by norm_num⟩
  · exact ⟨50383, 4, 6, by norm_num⟩
  · exact ⟨50441, 1, 4, by norm_num⟩
  · exact ⟨50333, 1, 7, by norm_num⟩
  · exact ⟨50207, 1, 8, by norm_num⟩
  · exact ⟨50207, 2, 8, by norm_num⟩
  · exact ⟨50441, 3, 4, by norm_num⟩
  · exact ⟨50333, 3, 7, by norm_num⟩
  · exact ⟨50207, 3, 8, by norm_num⟩
  · exact ⟨50459, 1, 1, by norm_num⟩
  · exact ⟨50459, 1, 2, by norm_num⟩
  · exact ⟨50461, 1, 1, by norm_num⟩
  · exact ⟨50461, 1, 2, by norm_num⟩
  · exact ⟨50459, 1, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50466 (i : ℕ) (lo : 50466 ≤ i) (hi : i ≤ 50480) : Row i := by
  interval_cases i
  · exact ⟨49451, 1, 10, by norm_num⟩
  · exact ⟨50461, 1, 3, by norm_num⟩
  · exact ⟨50461, 2, 3, by norm_num⟩
  · exact ⟨50441, 1, 5, by norm_num⟩
  · exact ⟨50411, 1, 6, by norm_num⟩
  · exact ⟨50411, 2, 6, by norm_num⟩
  · exact ⟨50459, 1, 4, by norm_num⟩
  · exact ⟨42293, 1, 13, by norm_num⟩
  · exact ⟨50461, 1, 4, by norm_num⟩
  · exact ⟨48437, 1, 11, by norm_num⟩
  · exact ⟨50417, 1, 6, by norm_num⟩
  · exact ⟨50417, 2, 6, by norm_num⟩
  · exact ⟨49463, 1, 10, by norm_num⟩
  · exact ⟨42299, 1, 13, by norm_num⟩
  · exact ⟨50231, 1, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50481 (i : ℕ) (lo : 50481 ≤ i) (hi : i ≤ 50495) : Row i := by
  interval_cases i
  · exact ⟨50359, 1, 7, by norm_num⟩
  · exact ⟨50423, 1, 6, by norm_num⟩
  · exact ⟨17729, 1, 15, by norm_num⟩
  · exact ⟨46399, 1, 12, by norm_num⟩
  · exact ⟨50363, 1, 7, by norm_num⟩
  · exact ⟨50363, 2, 7, by norm_num⟩
  · exact ⟨50459, 1, 5, by norm_num⟩
  · exact ⟨50459, 2, 5, by norm_num⟩
  · exact ⟨50461, 1, 5, by norm_num⟩
  · exact ⟨50461, 2, 5, by norm_num⟩
  · exact ⟨17737, 1, 15, by norm_num⟩
  · exact ⟨49477, 1, 10, by norm_num⟩
  · exact ⟨49477, 2, 10, by norm_num⟩
  · exact ⟨34123, 1, 14, by norm_num⟩
  · exact ⟨49991, 1, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50496 (i : ℕ) (lo : 50496 ≤ i) (hi : i ≤ 50510) : Row i := by
  interval_cases i
  · exact ⟨49481, 1, 10, by norm_num⟩
  · exact ⟨49993, 1, 9, by norm_num⟩
  · exact ⟨34127, 1, 14, by norm_num⟩
  · exact ⟨50497, 1, 1, by norm_num⟩
  · exact ⟨50497, 1, 2, by norm_num⟩
  · exact ⟨48463, 1, 11, by norm_num⟩
  · exact ⟨48463, 2, 11, by norm_num⟩
  · exact ⟨50497, 1, 3, by norm_num⟩
  · exact ⟨50497, 2, 3, by norm_num⟩
  · exact ⟨50503, 1, 1, by norm_num⟩
  · exact ⟨50503, 1, 2, by norm_num⟩
  · exact ⟨50503, 2, 2, by norm_num⟩
  · exact ⟨49993, 4, 9, by norm_num⟩
  · exact ⟨50503, 1, 3, by norm_num⟩
  · exact ⟨50497, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50511 (i : ℕ) (lo : 50511 ≤ i) (hi : i ≤ 50525) : Row i := by
  interval_cases i
  · exact ⟨48473, 1, 11, by norm_num⟩
  · exact ⟨50263, 1, 8, by norm_num⟩
  · exact ⟨50263, 2, 8, by norm_num⟩
  · exact ⟨49499, 1, 10, by norm_num⟩
  · exact ⟨50513, 1, 1, by norm_num⟩
  · exact ⟨50513, 1, 2, by norm_num⟩
  · exact ⟨48479, 1, 11, by norm_num⟩
  · exact ⟨50459, 1, 6, by norm_num⟩
  · exact ⟨50513, 1, 3, by norm_num⟩
  · exact ⟨50461, 1, 6, by norm_num⟩
  · exact ⟨50461, 2, 6, by norm_num⟩
  · exact ⟨50273, 1, 8, by norm_num⟩
  · exact ⟨50273, 2, 8, by norm_num⟩
  · exact ⟨46439, 1, 12, by norm_num⟩
  · exact ⟨50497, 1, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50526 (i : ℕ) (lo : 50526 ≤ i) (hi : i ≤ 50540) : Row i := by
  interval_cases i
  · exact ⟨50513, 1, 4, by norm_num⟩
  · exact ⟨50023, 1, 9, by norm_num⟩
  · exact ⟨34157, 1, 14, by norm_num⟩
  · exact ⟨50527, 1, 1, by norm_num⟩
  · exact ⟨50527, 1, 2, by norm_num⟩
  · exact ⟨50503, 1, 5, by norm_num⟩
  · exact ⟨46447, 1, 12, by norm_num⟩
  · exact ⟨50527, 1, 3, by norm_num⟩
  · exact ⟨50527, 2, 3, by norm_num⟩
  · exact ⟨48497, 1, 11, by norm_num⟩
  · exact ⟨50287, 1, 8, by norm_num⟩
  · exact ⟨50033, 1, 9, by norm_num⟩
  · exact ⟨49523, 1, 10, by norm_num⟩
  · exact ⟨50417, 1, 7, by norm_num⟩
  · exact ⟨50527, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50541 (i : ℕ) (lo : 50541 ≤ i) (hi : i ≤ 50555) : Row i := by
  interval_cases i
  · exact ⟨50539, 1, 1, by norm_num⟩
  · exact ⟨50539, 1, 2, by norm_num⟩
  · exact ⟨17789, 1, 15, by norm_num⟩
  · exact ⟨49529, 1, 10, by norm_num⟩
  · exact ⟨50543, 1, 1, by norm_num⟩
  · exact ⟨50543, 1, 2, by norm_num⟩
  · exact ⟨50543, 2, 2, by norm_num⟩
  · exact ⟨49529, 3, 10, by norm_num⟩
  · exact ⟨50543, 1, 3, by norm_num⟩
  · exact ⟨50543, 2, 3, by norm_num⟩
  · exact ⟨50549, 1, 1, by norm_num⟩
  · exact ⟨50549, 1, 2, by norm_num⟩
  · exact ⟨50551, 1, 1, by norm_num⟩
  · exact ⟨50551, 1, 2, by norm_num⟩
  · exact ⟨50549, 1, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50556 (i : ℕ) (lo : 50556 ≤ i) (hi : i ≤ 50570) : Row i := by
  interval_cases i
  · exact ⟨50543, 1, 4, by norm_num⟩
  · exact ⟨50551, 1, 3, by norm_num⟩
  · exact ⟨50551, 2, 3, by norm_num⟩
  · exact ⟨42379, 1, 13, by norm_num⟩
  · exact ⟨50311, 1, 8, by norm_num⟩
  · exact ⟨48523, 1, 11, by norm_num⟩
  · exact ⟨50549, 1, 4, by norm_num⟩
  · exact ⟨50441, 1, 7, by norm_num⟩
  · exact ⟨50551, 1, 4, by norm_num⟩
  · exact ⟨48527, 1, 11, by norm_num⟩
  · exact ⟨48527, 2, 11, by norm_num⟩
  · exact ⟨50539, 1, 5, by norm_num⟩
  · exact ⟨50539, 2, 5, by norm_num⟩
  · exact ⟨48527, 3, 11, by norm_num⟩
  · exact ⟨50321, 1, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50571 (i : ℕ) (lo : 50571 ≤ i) (hi : i ≤ 50585) : Row i := by
  interval_cases i
  · exact ⟨50543, 1, 5, by norm_num⟩
  · exact ⟨50513, 1, 6, by norm_num⟩
  · exact ⟨50069, 1, 9, by norm_num⟩
  · exact ⟨49559, 1, 10, by norm_num⟩
  · exact ⟨49559, 2, 10, by norm_num⟩
  · exact ⟨50513, 3, 6, by norm_num⟩
  · exact ⟨50549, 1, 5, by norm_num⟩
  · exact ⟨50329, 1, 8, by norm_num⟩
  · exact ⟨50551, 1, 5, by norm_num⟩
  · exact ⟨50551, 2, 5, by norm_num⟩
  · exact ⟨50459, 1, 7, by norm_num⟩
  · exact ⟨50333, 1, 8, by norm_num⟩
  · exact ⟨50581, 1, 1, by norm_num⟩
  · exact ⟨50581, 1, 2, by norm_num⟩
  · exact ⟨50581, 2, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50586 (i : ℕ) (lo : 50586 ≤ i) (hi : i ≤ 50600) : Row i := by
  interval_cases i
  · exact ⟨50527, 1, 6, by norm_num⟩
  · exact ⟨50581, 1, 3, by norm_num⟩
  · exact ⟨34217, 1, 14, by norm_num⟩
  · exact ⟨50587, 1, 1, by norm_num⟩
  · exact ⟨50587, 1, 2, by norm_num⟩
  · exact ⟨50087, 1, 9, by norm_num⟩
  · exact ⟨46507, 1, 12, by norm_num⟩
  · exact ⟨50591, 1, 1, by norm_num⟩
  · exact ⟨50591, 1, 2, by norm_num⟩
  · exact ⟨50593, 1, 1, by norm_num⟩
  · exact ⟨50593, 1, 2, by norm_num⟩
  · exact ⟨50591, 1, 3, by norm_num⟩
  · exact ⟨50539, 1, 6, by norm_num⟩
  · exact ⟨50593, 1, 3, by norm_num⟩
  · exact ⟨50587, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50601 (i : ℕ) (lo : 50601 ≤ i) (hi : i ≤ 50615) : Row i := by
  interval_cases i
  · exact ⟨50599, 1, 1, by norm_num⟩
  · exact ⟨50599, 1, 2, by norm_num⟩
  · exact ⟨50599, 2, 2, by norm_num⟩
  · exact ⟨50591, 1, 4, by norm_num⟩
  · exact ⟨50599, 1, 3, by norm_num⟩
  · exact ⟨50593, 1, 4, by norm_num⟩
  · exact ⟨50593, 2, 4, by norm_num⟩
  · exact ⟨50549, 1, 6, by norm_num⟩
  · exact ⟨50581, 1, 5, by norm_num⟩
  · exact ⟨50551, 1, 6, by norm_num⟩
  · exact ⟨50551, 2, 6, by norm_num⟩
  · exact ⟨50599, 1, 4, by norm_num⟩
  · exact ⟨42433, 1, 13, by norm_num⟩
  · exact ⟨42433, 2, 13, by norm_num⟩
  · exact ⟨50587, 1, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50616 (i : ℕ) (lo : 50616 ≤ i) (hi : i ≤ 50630) : Row i := by
  interval_cases i
  · exact ⟨50587, 2, 5, by norm_num⟩
  · exact ⟨42437, 1, 13, by norm_num⟩
  · exact ⟨49603, 1, 10, by norm_num⟩
  · exact ⟨50591, 1, 5, by norm_num⟩
  · exact ⟨50591, 2, 5, by norm_num⟩
  · exact ⟨50593, 1, 5, by norm_num⟩
  · exact ⟨50593, 2, 5, by norm_num⟩
  · exact ⟨50119, 1, 9, by norm_num⟩
  · exact ⟨34253, 1, 14, by norm_num⟩
  · exact ⟨50503, 1, 7, by norm_num⟩
  · exact ⟨50377, 1, 8, by norm_num⟩
  · exact ⟨50599, 1, 5, by norm_num⟩
  · exact ⟨49613, 1, 10, by norm_num⟩
  · exact ⟨50627, 1, 1, by norm_num⟩
  · exact ⟨50627, 1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50631 (i : ℕ) (lo : 50631 ≤ i) (hi : i ≤ 50645) : Row i := by
  interval_cases i
  · exact ⟨48593, 1, 11, by norm_num⟩
  · exact ⟨50383, 1, 8, by norm_num⟩
  · exact ⟨50627, 1, 3, by norm_num⟩
  · exact ⟨46549, 1, 12, by norm_num⟩
  · exact ⟨50513, 1, 7, by norm_num⟩
  · exact ⟨50387, 1, 8, by norm_num⟩
  · exact ⟨42457, 1, 13, by norm_num⟩
  · exact ⟨34267, 1, 14, by norm_num⟩
  · exact ⟨34267, 2, 14, by norm_num⟩
  · exact ⟨50627, 1, 4, by norm_num⟩
  · exact ⟨42461, 1, 13, by norm_num⟩
  · exact ⟨49627, 1, 10, by norm_num⟩
  · exact ⟨42463, 1, 13, by norm_num⟩
  · exact ⟨46559, 1, 12, by norm_num⟩
  · exact ⟨17891, 1, 15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50646 (i : ℕ) (lo : 50646 ≤ i) (hi : i ≤ 50660) : Row i := by
  interval_cases i
  · exact ⟨50587, 1, 6, by norm_num⟩
  · exact ⟨42467, 1, 13, by norm_num⟩
  · exact ⟨49633, 1, 10, by norm_num⟩
  · exact ⟨50647, 1, 1, by norm_num⟩
  · exact ⟨50647, 1, 2, by norm_num⟩
  · exact ⟨50147, 1, 9, by norm_num⟩
  · exact ⟨50593, 1, 6, by norm_num⟩
  · exact ⟨50651, 1, 1, by norm_num⟩
  · exact ⟨50651, 1, 2, by norm_num⟩
  · exact ⟨50627, 1, 5, by norm_num⟩
  · exact ⟨50627, 2, 5, by norm_num⟩
  · exact ⟨50651, 1, 3, by norm_num⟩
  · exact ⟨50599, 1, 6, by norm_num⟩
  · exact ⟨50599, 2, 6, by norm_num⟩
  · exact ⟨50647, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50661 (i : ℕ) (lo : 50661 ≤ i) (hi : i ≤ 50675) : Row i := by
  interval_cases i
  · exact ⟨50539, 1, 7, by norm_num⟩
  · exact ⟨50539, 2, 7, by norm_num⟩
  · exact ⟨50159, 1, 9, by norm_num⟩
  · exact ⟨50651, 1, 4, by norm_num⟩
  · exact ⟨50543, 1, 7, by norm_num⟩
  · exact ⟨50417, 1, 8, by norm_num⟩
  · exact ⟨42487, 1, 13, by norm_num⟩
  · exact ⟨34297, 1, 14, by norm_num⟩
  · exact ⟨34297, 2, 14, by norm_num⟩
  · exact ⟨50417, 3, 8, by norm_num⟩
  · exact ⟨50549, 1, 7, by norm_num⟩
  · exact ⟨50423, 1, 8, by norm_num⟩
  · exact ⟨50671, 1, 1, by norm_num⟩
  · exact ⟨50671, 1, 2, by norm_num⟩
  · exact ⟨50647, 1, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50676 (i : ℕ) (lo : 50676 ≤ i) (hi : i ≤ 50690) : Row i := by
  interval_cases i
  · exact ⟨46591, 1, 12, by norm_num⟩
  · exact ⟨50671, 1, 3, by norm_num⟩
  · exact ⟨49663, 1, 10, by norm_num⟩
  · exact ⟨50651, 1, 5, by norm_num⟩
  · exact ⟨50651, 2, 5, by norm_num⟩
  · exact ⟨50177, 1, 9, by norm_num⟩
  · exact ⟨49667, 1, 10, by norm_num⟩
  · exact ⟨17929, 1, 15, by norm_num⟩
  · exact ⟨50671, 1, 4, by norm_num⟩
  · exact ⟨50683, 1, 1, by norm_num⟩
  · exact ⟨50683, 1, 2, by norm_num⟩
  · exact ⟨48649, 1, 11, by norm_num⟩
  · exact ⟨48649, 2, 11, by norm_num⟩
  · exact ⟨50683, 1, 3, by norm_num⟩
  · exact ⟨50441, 1, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50691 (i : ℕ) (lo : 50691 ≤ i) (hi : i ≤ 50705) : Row i := by
  interval_cases i
  · exact ⟨50441, 2, 8, by norm_num⟩
  · exact ⟨50177, 4, 9, by norm_num⟩
  · exact ⟨17939, 1, 15, by norm_num⟩
  · exact ⟨17939, 2, 15, by norm_num⟩
  · exact ⟨50671, 4, 4, by norm_num⟩
  · exact ⟨50683, 1, 4, by norm_num⟩
  · exact ⟨50683, 2, 4, by norm_num⟩
  · exact ⟨34327, 1, 14, by norm_num⟩
  · exact ⟨50671, 1, 5, by norm_num⟩
  · exact ⟨50671, 2, 5, by norm_num⟩
  · exact ⟨50441, 4, 8, by norm_num⟩
  · exact ⟨34327, 3, 14, by norm_num⟩
  · exact ⟨50581, 1, 7, by norm_num⟩
  · exact ⟨46619, 1, 12, by norm_num⟩
  · exact ⟨46619, 2, 12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50706 (i : ℕ) (lo : 50706 ≤ i) (hi : i ≤ 50720) : Row i := by
  interval_cases i
  · exact ⟨50647, 1, 6, by norm_num⟩
  · exact ⟨50647, 2, 6, by norm_num⟩
  · exact ⟨50459, 1, 8, by norm_num⟩
  · exact ⟨50707, 1, 1, by norm_num⟩
  · exact ⟨50707, 1, 2, by norm_num⟩
  · exact ⟨50683, 1, 5, by norm_num⟩
  · exact ⟨49697, 1, 10, by norm_num⟩
  · exact ⟨50707, 1, 3, by norm_num⟩
  · exact ⟨50707, 2, 3, by norm_num⟩
  · exact ⟨50593, 1, 7, by norm_num⟩
  · exact ⟨50593, 2, 7, by norm_num⟩
  · exact ⟨48679, 1, 11, by norm_num⟩
  · exact ⟨46633, 1, 12, by norm_num⟩
  · exact ⟨46633, 2, 12, by norm_num⟩
  · exact ⟨50707, 1, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50721 (i : ℕ) (lo : 50721 ≤ i) (hi : i ≤ 50735) : Row i := by
  interval_cases i
  · exact ⟨50599, 1, 7, by norm_num⟩
  · exact ⟨34351, 1, 14, by norm_num⟩
  · exact ⟨34351, 2, 14, by norm_num⟩
  · exact ⟨46639, 1, 12, by norm_num⟩
  · exact ⟨50723, 1, 1, by norm_num⟩
  · exact ⟨50723, 1, 2, by norm_num⟩
  · exact ⟨50723, 2, 2, by norm_num⟩
  · exact ⟨46643, 1, 12, by norm_num⟩
  · exact ⟨50723, 1, 3, by norm_num⟩
  · exact ⟨50671, 1, 6, by norm_num⟩
  · exact ⟨50227, 1, 9, by norm_num⟩
  · exact ⟨34361, 1, 14, by norm_num⟩
  · exact ⟨34361, 2, 14, by norm_num⟩
  · exact ⟨46649, 1, 12, by norm_num⟩
  · exact ⟨50707, 1, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50736 (i : ℕ) (lo : 50736 ≤ i) (hi : i ≤ 50750) : Row i := by
  interval_cases i
  · exact ⟨50723, 1, 4, by norm_num⟩
  · exact ⟨42557, 1, 13, by norm_num⟩
  · exact ⟨34367, 1, 14, by norm_num⟩
  · exact ⟨34367, 2, 14, by norm_num⟩
  · exact ⟨34369, 1, 14, by norm_num⟩
  · exact ⟨17987, 1, 15, by norm_num⟩
  · exact ⟨50683, 1, 6, by norm_num⟩
  · exact ⟨50741, 1, 1, by norm_num⟩
  · exact ⟨50741, 1, 2, by norm_num⟩
  · exact ⟨50741, 2, 2, by norm_num⟩
  · exact ⟨50497, 1, 8, by norm_num⟩
  · exact ⟨50741, 1, 3, by norm_num⟩
  · exact ⟨46663, 1, 12, by norm_num⟩
  · exact ⟨50627, 1, 7, by norm_num⟩
  · exact ⟨50627, 2, 7, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 50451 ≤ i) (hi : i ≤ 50750) : Row i := by
  by_cases hb50451 : i ≤ 50465
  · exact cases50451 i (by omega) hb50451
  by_cases hb50466 : i ≤ 50480
  · exact cases50466 i (by omega) hb50466
  by_cases hb50481 : i ≤ 50495
  · exact cases50481 i (by omega) hb50481
  by_cases hb50496 : i ≤ 50510
  · exact cases50496 i (by omega) hb50496
  by_cases hb50511 : i ≤ 50525
  · exact cases50511 i (by omega) hb50511
  by_cases hb50526 : i ≤ 50540
  · exact cases50526 i (by omega) hb50526
  by_cases hb50541 : i ≤ 50555
  · exact cases50541 i (by omega) hb50541
  by_cases hb50556 : i ≤ 50570
  · exact cases50556 i (by omega) hb50556
  by_cases hb50571 : i ≤ 50585
  · exact cases50571 i (by omega) hb50571
  by_cases hb50586 : i ≤ 50600
  · exact cases50586 i (by omega) hb50586
  by_cases hb50601 : i ≤ 50615
  · exact cases50601 i (by omega) hb50601
  by_cases hb50616 : i ≤ 50630
  · exact cases50616 i (by omega) hb50616
  by_cases hb50631 : i ≤ 50645
  · exact cases50631 i (by omega) hb50631
  by_cases hb50646 : i ≤ 50660
  · exact cases50646 i (by omega) hb50646
  by_cases hb50661 : i ≤ 50675
  · exact cases50661 i (by omega) hb50661
  by_cases hb50676 : i ≤ 50690
  · exact cases50676 i (by omega) hb50676
  by_cases hb50691 : i ≤ 50705
  · exact cases50691 i (by omega) hb50691
  by_cases hb50706 : i ≤ 50720
  · exact cases50706 i (by omega) hb50706
  by_cases hb50721 : i ≤ 50735
  · exact cases50721 i (by omega) hb50721
  exact cases50736 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a232398_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
