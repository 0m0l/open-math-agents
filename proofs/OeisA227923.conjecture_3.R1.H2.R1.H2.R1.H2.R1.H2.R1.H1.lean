import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA227923.conjecture_3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4451 (i : ℕ) (lo : 4451 ≤ i) (hi : i ≤ 4465) : Row i := by
  interval_cases i
  · exact ⟨4, 4447, by norm_num⟩
  · exact ⟨5, 4447, by norm_num⟩
  · exact ⟨120, 4333, by norm_num⟩
  · exact ⟨2, 4452, by norm_num⟩
  · exact ⟨29, 4426, by norm_num⟩
  · exact ⟨4, 4452, by norm_num⟩
  · exact ⟨5, 4452, by norm_num⟩
  · exact ⟨32, 4426, by norm_num⟩
  · exact ⟨7, 4452, by norm_num⟩
  · exact ⟨74, 4386, by norm_num⟩
  · exact ⟨9, 4452, by norm_num⟩
  · exact ⟨15, 4447, by norm_num⟩
  · exact ⟨47, 4416, by norm_num⟩
  · exact ⟨82, 4382, by norm_num⟩
  · exact ⟨39, 4426, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4466 (i : ℕ) (lo : 4466 ≤ i) (hi : i ≤ 4480) : Row i := by
  interval_cases i
  · exact ⟨14, 4452, by norm_num⟩
  · exact ⟨15, 4452, by norm_num⟩
  · exact ⟨42, 4426, by norm_num⟩
  · exact ⟨22, 4447, by norm_num⟩
  · exact ⟨247, 4223, by norm_num⟩
  · exact ⟨19, 4452, by norm_num⟩
  · exact ⟨345, 4127, by norm_num⟩
  · exact ⟨47, 4426, by norm_num⟩
  · exact ⟨22, 4452, by norm_num⟩
  · exact ⟨49, 4426, by norm_num⟩
  · exact ⟨29, 4447, by norm_num⟩
  · exact ⟨30, 4447, by norm_num⟩
  · exact ⟨127, 4351, by norm_num⟩
  · exact ⟨32, 4447, by norm_num⟩
  · exact ⟨484, 3996, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4481 (i : ℕ) (lo : 4481 ≤ i) (hi : i ≤ 4495) : Row i := by
  interval_cases i
  · exact ⟨29, 4452, by norm_num⟩
  · exact ⟨30, 4452, by norm_num⟩
  · exact ⟨260, 4223, by norm_num⟩
  · exact ⟨32, 4452, by norm_num⟩
  · exact ⟨99, 4386, by norm_num⟩
  · exact ⟨39, 4447, by norm_num⟩
  · exact ⟨40, 4447, by norm_num⟩
  · exact ⟨72, 4416, by norm_num⟩
  · exact ⟨42, 4447, by norm_num⟩
  · exact ⟨74, 4416, by norm_num⟩
  · exact ⟨39, 4452, by norm_num⟩
  · exact ⟨40, 4452, by norm_num⟩
  · exact ⟨2, 4491, by norm_num⟩
  · exact ⟨42, 4452, by norm_num⟩
  · exact ⟨4, 4491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4496 (i : ℕ) (lo : 4496 ≤ i) (hi : i ≤ 4510) : Row i := by
  interval_cases i
  · exact ⟨5, 4491, by norm_num⟩
  · exact ⟨120, 4377, by norm_num⟩
  · exact ⟨7, 4491, by norm_num⟩
  · exact ⟨47, 4452, by norm_num⟩
  · exact ⟨9, 4491, by norm_num⟩
  · exact ⟨49, 4452, by norm_num⟩
  · exact ⟨120, 4382, by norm_num⟩
  · exact ⟨152, 4351, by norm_num⟩
  · exact ⟨127, 4377, by norm_num⟩
  · exact ⟨14, 4491, by norm_num⟩
  · exact ⟨15, 4491, by norm_num⟩
  · exact ⟨60, 4447, by norm_num⟩
  · exact ⟨82, 4426, by norm_num⟩
  · exact ⟨127, 4382, by norm_num⟩
  · exact ⟨19, 4491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4511 (i : ℕ) (lo : 4511 ≤ i) (hi : i ≤ 4525) : Row i := by
  interval_cases i
  · exact ⟨85, 4426, by norm_num⟩
  · exact ⟨60, 4452, by norm_num⟩
  · exact ⟨22, 4491, by norm_num⟩
  · exact ⟨2, 4512, by norm_num⟩
  · exact ⟨99, 4416, by norm_num⟩
  · exact ⟨4, 4512, by norm_num⟩
  · exact ⟨5, 4512, by norm_num⟩
  · exact ⟨357, 4161, by norm_num⟩
  · exact ⟨2, 4517, by norm_num⟩
  · exact ⟨29, 4491, by norm_num⟩
  · exact ⟨4, 4517, by norm_num⟩
  · exact ⟨5, 4517, by norm_num⟩
  · exact ⟨32, 4491, by norm_num⟩
  · exact ⟨7, 4517, by norm_num⟩
  · exact ⟨99, 4426, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4526 (i : ℕ) (lo : 4526 ≤ i) (hi : i ≤ 4540) : Row i := by
  interval_cases i
  · exact ⟨9, 4517, by norm_num⟩
  · exact ⟨15, 4512, by norm_num⟩
  · exact ⟨205, 4323, by norm_num⟩
  · exact ⟨82, 4447, by norm_num⟩
  · exact ⟨39, 4491, by norm_num⟩
  · exact ⟨14, 4517, by norm_num⟩
  · exact ⟨15, 4517, by norm_num⟩
  · exact ⟨42, 4491, by norm_num⟩
  · exact ⟨22, 4512, by norm_num⟩
  · exact ⟨109, 4426, by norm_num⟩
  · exact ⟨19, 4517, by norm_num⟩
  · exact ⟨85, 4452, by norm_num⟩
  · exact ⟨47, 4491, by norm_num⟩
  · exact ⟨22, 4517, by norm_num⟩
  · exact ⟨49, 4491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4541 (i : ℕ) (lo : 4541 ≤ i) (hi : i ≤ 4555) : Row i := by
  interval_cases i
  · exact ⟨29, 4512, by norm_num⟩
  · exact ⟨30, 4512, by norm_num⟩
  · exact ⟨127, 4416, by norm_num⟩
  · exact ⟨32, 4512, by norm_num⟩
  · exact ⟨159, 4386, by norm_num⟩
  · exact ⟨29, 4517, by norm_num⟩
  · exact ⟨30, 4517, by norm_num⟩
  · exact ⟨2, 4546, by norm_num⟩
  · exact ⟨32, 4517, by norm_num⟩
  · exact ⟨4, 4546, by norm_num⟩
  · exact ⟨5, 4546, by norm_num⟩
  · exact ⟨40, 4512, by norm_num⟩
  · exact ⟨7, 4546, by norm_num⟩
  · exact ⟨42, 4512, by norm_num⟩
  · exact ⟨9, 4546, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4556 (i : ℕ) (lo : 4556 ≤ i) (hi : i ≤ 4570) : Row i := by
  interval_cases i
  · exact ⟨39, 4517, by norm_num⟩
  · exact ⟨40, 4517, by norm_num⟩
  · exact ⟨172, 4386, by norm_num⟩
  · exact ⟨42, 4517, by norm_num⟩
  · exact ⟨14, 4546, by norm_num⟩
  · exact ⟨15, 4546, by norm_num⟩
  · exact ⟨110, 4452, by norm_num⟩
  · exact ⟨72, 4491, by norm_num⟩
  · exact ⟨47, 4517, by norm_num⟩
  · exact ⟨19, 4546, by norm_num⟩
  · exact ⟨49, 4517, by norm_num⟩
  · exact ⟨120, 4447, by norm_num⟩
  · exact ⟨22, 4546, by norm_num⟩
  · exact ⟨642, 3927, by norm_num⟩
  · exact ⟨184, 4386, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4571 (i : ℕ) (lo : 4571 ≤ i) (hi : i ≤ 4585) : Row i := by
  interval_cases i
  · exact ⟨124, 4447, by norm_num⟩
  · exact ⟨60, 4512, by norm_num⟩
  · exact ⟨2, 4571, by norm_num⟩
  · exact ⟨127, 4447, by norm_num⟩
  · exact ⟨4, 4571, by norm_num⟩
  · exact ⟨5, 4571, by norm_num⟩
  · exact ⟨60, 4517, by norm_num⟩
  · exact ⟨7, 4571, by norm_num⟩
  · exact ⟨127, 4452, by norm_num⟩
  · exact ⟨9, 4571, by norm_num⟩
  · exact ⟨204, 4377, by norm_num⟩
  · exact ⟨70, 4512, by norm_num⟩
  · exact ⟨247, 4336, by norm_num⟩
  · exact ⟨72, 4512, by norm_num⟩
  · exact ⟨14, 4571, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4586 (i : ℕ) (lo : 4586 ≤ i) (hi : i ≤ 4600) : Row i := by
  interval_cases i
  · exact ⟨15, 4571, by norm_num⟩
  · exact ⟨70, 4517, by norm_num⟩
  · exact ⟨42, 4546, by norm_num⟩
  · exact ⟨72, 4517, by norm_num⟩
  · exact ⟨19, 4571, by norm_num⟩
  · exact ⟨74, 4517, by norm_num⟩
  · exact ⟨215, 4377, by norm_num⟩
  · exact ⟨22, 4571, by norm_num⟩
  · exact ⟨82, 4512, by norm_num⟩
  · exact ⟨49, 4546, by norm_num⟩
  · exact ⟨170, 4426, by norm_num⟩
  · exact ⟨85, 4512, by norm_num⟩
  · exact ⟨107, 4491, by norm_num⟩
  · exact ⟨82, 4517, by norm_num⟩
  · exact ⟨29, 4571, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4601 (i : ℕ) (lo : 4601 ≤ i) (hi : i ≤ 4615) : Row i := by
  interval_cases i
  · exact ⟨30, 4571, by norm_num⟩
  · exact ⟨85, 4517, by norm_num⟩
  · exact ⟨32, 4571, by norm_num⟩
  · exact ⟨152, 4452, by norm_num⟩
  · exact ⟨114, 4491, by norm_num⟩
  · exact ⟨60, 4546, by norm_num⟩
  · exact ⟨334, 4273, by norm_num⟩
  · exact ⟨315, 4293, by norm_num⟩
  · exact ⟨392, 4217, by norm_num⟩
  · exact ⟨39, 4571, by norm_num⟩
  · exact ⟨40, 4571, by norm_num⟩
  · exact ⟨235, 4377, by norm_num⟩
  · exact ⟨42, 4571, by norm_num⟩
  · exact ⟨732, 3882, by norm_num⟩
  · exact ⟨124, 4491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4616 (i : ℕ) (lo : 4616 ≤ i) (hi : i ≤ 4630) : Row i := by
  interval_cases i
  · exact ⟨70, 4546, by norm_num⟩
  · exact ⟨170, 4447, by norm_num⟩
  · exact ⟨2, 4616, by norm_num⟩
  · exact ⟨107, 4512, by norm_num⟩
  · exact ⟨4, 4616, by norm_num⟩
  · exact ⟨5, 4616, by norm_num⟩
  · exact ⟨110, 4512, by norm_num⟩
  · exact ⟨7, 4616, by norm_num⟩
  · exact ⟨2, 4622, by norm_num⟩
  · exact ⟨2, 4623, by norm_num⟩
  · exact ⟨4, 4622, by norm_num⟩
  · exact ⟨4, 4623, by norm_num⟩
  · exact ⟨5, 4623, by norm_num⟩
  · exact ⟨2, 4627, by norm_num⟩
  · exact ⟨7, 4623, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4631 (i : ℕ) (lo : 4631 ≤ i) (hi : i ≤ 4645) : Row i := by
  interval_cases i
  · exact ⟨4, 4627, by norm_num⟩
  · exact ⟨5, 4627, by norm_num⟩
  · exact ⟨247, 4386, by norm_num⟩
  · exact ⟨7, 4627, by norm_num⟩
  · exact ⟨2, 4633, by norm_num⟩
  · exact ⟨9, 4627, by norm_num⟩
  · exact ⟨4, 4633, by norm_num⟩
  · exact ⟨5, 4633, by norm_num⟩
  · exact ⟨2, 4637, by norm_num⟩
  · exact ⟨7, 4633, by norm_num⟩
  · exact ⟨4, 4637, by norm_num⟩
  · exact ⟨5, 4637, by norm_num⟩
  · exact ⟨2, 4641, by norm_num⟩
  · exact ⟨7, 4637, by norm_num⟩
  · exact ⟨4, 4641, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4646 (i : ℕ) (lo : 4646 ≤ i) (hi : i ≤ 4660) : Row i := by
  interval_cases i
  · exact ⟨5, 4641, by norm_num⟩
  · exact ⟨14, 4633, by norm_num⟩
  · exact ⟨7, 4641, by norm_num⟩
  · exact ⟨22, 4627, by norm_num⟩
  · exact ⟨9, 4641, by norm_num⟩
  · exact ⟨14, 4637, by norm_num⟩
  · exact ⟨15, 4637, by norm_num⟩
  · exact ⟨30, 4623, by norm_num⟩
  · exact ⟨32, 4622, by norm_num⟩
  · exact ⟨14, 4641, by norm_num⟩
  · exact ⟨15, 4641, by norm_num⟩
  · exact ⟨30, 4627, by norm_num⟩
  · exact ⟨42, 4616, by norm_num⟩
  · exact ⟨2, 4657, by norm_num⟩
  · exact ⟨19, 4641, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4661 (i : ℕ) (lo : 4661 ≤ i) (hi : i ≤ 4675) : Row i := by
  interval_cases i
  · exact ⟨4, 4657, by norm_num⟩
  · exact ⟨5, 4657, by norm_num⟩
  · exact ⟨22, 4641, by norm_num⟩
  · exact ⟨7, 4657, by norm_num⟩
  · exact ⟨32, 4633, by norm_num⟩
  · exact ⟨9, 4657, by norm_num⟩
  · exact ⟨30, 4637, by norm_num⟩
  · exact ⟨2, 4666, by norm_num⟩
  · exact ⟨32, 4637, by norm_num⟩
  · exact ⟨4, 4666, by norm_num⟩
  · exact ⟨5, 4666, by norm_num⟩
  · exact ⟨15, 4657, by norm_num⟩
  · exact ⟨2, 4671, by norm_num⟩
  · exact ⟨47, 4627, by norm_num⟩
  · exact ⟨4, 4671, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4676 (i : ℕ) (lo : 4676 ≤ i) (hi : i ≤ 4690) : Row i := by
  interval_cases i
  · exact ⟨5, 4671, by norm_num⟩
  · exact ⟨40, 4637, by norm_num⟩
  · exact ⟨7, 4671, by norm_num⟩
  · exact ⟨22, 4657, by norm_num⟩
  · exact ⟨9, 4671, by norm_num⟩
  · exact ⟨15, 4666, by norm_num⟩
  · exact ⟨49, 4633, by norm_num⟩
  · exact ⟨42, 4641, by norm_num⟩
  · exact ⟨47, 4637, by norm_num⟩
  · exact ⟨14, 4671, by norm_num⟩
  · exact ⟨15, 4671, by norm_num⟩
  · exact ⟨30, 4657, by norm_num⟩
  · exact ⟨22, 4666, by norm_num⟩
  · exact ⟨32, 4657, by norm_num⟩
  · exact ⟨19, 4671, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4691 (i : ℕ) (lo : 4691 ≤ i) (hi : i ≤ 4705) : Row i := by
  interval_cases i
  · exact ⟨120, 4571, by norm_num⟩
  · exact ⟨70, 4622, by norm_num⟩
  · exact ⟨22, 4671, by norm_num⟩
  · exact ⟨72, 4622, by norm_num⟩
  · exact ⟨29, 4666, by norm_num⟩
  · exact ⟨30, 4666, by norm_num⟩
  · exact ⟨40, 4657, by norm_num⟩
  · exact ⟨32, 4666, by norm_num⟩
  · exact ⟨42, 4657, by norm_num⟩
  · exact ⟨29, 4671, by norm_num⟩
  · exact ⟨30, 4671, by norm_num⟩
  · exact ⟨250, 4452, by norm_num⟩
  · exact ⟨32, 4671, by norm_num⟩
  · exact ⟨47, 4657, by norm_num⟩
  · exact ⟨39, 4666, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4706 (i : ℕ) (lo : 4706 ≤ i) (hi : i ≤ 4720) : Row i := by
  interval_cases i
  · exact ⟨40, 4666, by norm_num⟩
  · exact ⟨70, 4637, by norm_num⟩
  · exact ⟨42, 4666, by norm_num⟩
  · exact ⟨72, 4637, by norm_num⟩
  · exact ⟨39, 4671, by norm_num⟩
  · exact ⟨40, 4671, by norm_num⟩
  · exact ⟨85, 4627, by norm_num⟩
  · exact ⟨42, 4671, by norm_num⟩
  · exact ⟨267, 4447, by norm_num⟩
  · exact ⟨2, 4713, by norm_num⟩
  · exact ⟨170, 4546, by norm_num⟩
  · exact ⟨4, 4713, by norm_num⟩
  · exact ⟨5, 4713, by norm_num⟩
  · exact ⟨82, 4637, by norm_num⟩
  · exact ⟨7, 4713, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4721 (i : ℕ) (lo : 4721 ≤ i) (hi : i ≤ 4735) : Row i := by
  interval_cases i
  · exact ⟨99, 4622, by norm_num⟩
  · exact ⟨9, 4713, by norm_num⟩
  · exact ⟨82, 4641, by norm_num⟩
  · exact ⟨702, 4022, by norm_num⟩
  · exact ⟨109, 4616, by norm_num⟩
  · exact ⟨60, 4666, by norm_num⟩
  · exact ⟨14, 4713, by norm_num⟩
  · exact ⟨15, 4713, by norm_num⟩
  · exact ⟨72, 4657, by norm_num⟩
  · exact ⟨107, 4623, by norm_num⟩
  · exact ⟨60, 4671, by norm_num⟩
  · exact ⟨19, 4713, by norm_num⟩
  · exact ⟨110, 4623, by norm_num⟩
  · exact ⟨107, 4627, by norm_num⟩
  · exact ⟨22, 4713, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4736 (i : ℕ) (lo : 4736 ≤ i) (hi : i ≤ 4750) : Row i := by
  interval_cases i
  · exact ⟨70, 4666, by norm_num⟩
  · exact ⟨110, 4627, by norm_num⟩
  · exact ⟨72, 4666, by norm_num⟩
  · exact ⟨82, 4657, by norm_num⟩
  · exact ⟨2, 4738, by norm_num⟩
  · exact ⟨70, 4671, by norm_num⟩
  · exact ⟨4, 4738, by norm_num⟩
  · exact ⟨5, 4738, by norm_num⟩
  · exact ⟨107, 4637, by norm_num⟩
  · exact ⟨7, 4738, by norm_num⟩
  · exact ⟨109, 4637, by norm_num⟩
  · exact ⟨9, 4738, by norm_num⟩
  · exact ⟨82, 4666, by norm_num⟩
  · exact ⟨127, 4622, by norm_num⟩
  · exact ⟨109, 4641, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4451 ≤ i) (hi : i ≤ 4750) : Row i := by
  by_cases hb4451 : i ≤ 4465
  · exact cases4451 i (by omega) hb4451
  by_cases hb4466 : i ≤ 4480
  · exact cases4466 i (by omega) hb4466
  by_cases hb4481 : i ≤ 4495
  · exact cases4481 i (by omega) hb4481
  by_cases hb4496 : i ≤ 4510
  · exact cases4496 i (by omega) hb4496
  by_cases hb4511 : i ≤ 4525
  · exact cases4511 i (by omega) hb4511
  by_cases hb4526 : i ≤ 4540
  · exact cases4526 i (by omega) hb4526
  by_cases hb4541 : i ≤ 4555
  · exact cases4541 i (by omega) hb4541
  by_cases hb4556 : i ≤ 4570
  · exact cases4556 i (by omega) hb4556
  by_cases hb4571 : i ≤ 4585
  · exact cases4571 i (by omega) hb4571
  by_cases hb4586 : i ≤ 4600
  · exact cases4586 i (by omega) hb4586
  by_cases hb4601 : i ≤ 4615
  · exact cases4601 i (by omega) hb4601
  by_cases hb4616 : i ≤ 4630
  · exact cases4616 i (by omega) hb4616
  by_cases hb4631 : i ≤ 4645
  · exact cases4631 i (by omega) hb4631
  by_cases hb4646 : i ≤ 4660
  · exact cases4646 i (by omega) hb4646
  by_cases hb4661 : i ≤ 4675
  · exact cases4661 i (by omega) hb4661
  by_cases hb4676 : i ≤ 4690
  · exact cases4676 i (by omega) hb4676
  by_cases hb4691 : i ≤ 4705
  · exact cases4691 i (by omega) hb4691
  by_cases hb4706 : i ≤ 4720
  · exact cases4706 i (by omega) hb4706
  by_cases hb4721 : i ≤ 4735
  · exact cases4721 i (by omega) hb4721
  exact cases4736 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  exact allCases n (by omega) hu
