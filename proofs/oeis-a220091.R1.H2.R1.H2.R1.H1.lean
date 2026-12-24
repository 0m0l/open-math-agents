import OMAReductions.R_oeis_a220091_R1_H2_R1_H2_R1

-- Only even inputs can meet the disjunction in this interval.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧ n = p + q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4286 (i : ℕ) (lo : 4286 ≤ i) (hi : i ≤ 4300) : Row i := by
  interval_cases i
  · exact ⟨7919, 653, by norm_num⟩
  · exact ⟨8527, 47, by norm_num⟩
  · exact ⟨8573, 3, by norm_num⟩
  · exact ⟨8573, 5, by norm_num⟩
  · exact ⟨8573, 7, by norm_num⟩
  · exact ⟨8269, 313, by norm_num⟩
  · exact ⟨8581, 3, by norm_num⟩
  · exact ⟨8581, 5, by norm_num⟩
  · exact ⟨8581, 7, by norm_num⟩
  · exact ⟨8573, 17, by norm_num⟩
  · exact ⟨8219, 373, by norm_num⟩
  · exact ⟨8311, 283, by norm_num⟩
  · exact ⟨8573, 23, by norm_num⟩
  · exact ⟨8581, 17, by norm_num⟩
  · exact ⟨8597, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4301 (i : ℕ) (lo : 4301 ≤ i) (hi : i ≤ 4315) : Row i := by
  interval_cases i
  · exact ⟨8599, 3, by norm_num⟩
  · exact ⟨8599, 5, by norm_num⟩
  · exact ⟨8599, 7, by norm_num⟩
  · exact ⟨8501, 107, by norm_num⟩
  · exact ⟨8563, 47, by norm_num⟩
  · exact ⟨8609, 3, by norm_num⟩
  · exact ⟨8609, 5, by norm_num⟩
  · exact ⟨8609, 7, by norm_num⟩
  · exact ⟨8221, 397, by norm_num⟩
  · exact ⟨8597, 23, by norm_num⟩
  · exact ⟨8599, 23, by norm_num⟩
  · exact ⟨8521, 103, by norm_num⟩
  · exact ⟨8623, 3, by norm_num⟩
  · exact ⟨8623, 5, by norm_num⟩
  · exact ⟨8627, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4316 (i : ℕ) (lo : 4316 ≤ i) (hi : i ≤ 4330) : Row i := by
  interval_cases i
  · exact ⟨8629, 3, by norm_num⟩
  · exact ⟨8629, 5, by norm_num⟩
  · exact ⟨8629, 7, by norm_num⟩
  · exact ⟨8501, 137, by norm_num⟩
  · exact ⟨8623, 17, by norm_num⟩
  · exact ⟨8539, 103, by norm_num⟩
  · exact ⟨8641, 3, by norm_num⟩
  · exact ⟨8641, 5, by norm_num⟩
  · exact ⟨8641, 7, by norm_num⟩
  · exact ⟨8647, 3, by norm_num⟩
  · exact ⟨8647, 5, by norm_num⟩
  · exact ⟨8647, 7, by norm_num⟩
  · exact ⟨8609, 47, by norm_num⟩
  · exact ⟨8641, 17, by norm_num⟩
  · exact ⟨8377, 283, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4331 (i : ℕ) (lo : 4331 ≤ i) (hi : i ≤ 4345) : Row i := by
  interval_cases i
  · exact ⟨8219, 443, by norm_num⟩
  · exact ⟨8647, 17, by norm_num⟩
  · exact ⟨8663, 3, by norm_num⟩
  · exact ⟨8663, 5, by norm_num⟩
  · exact ⟨8663, 7, by norm_num⟩
  · exact ⟨8669, 3, by norm_num⟩
  · exact ⟨8669, 5, by norm_num⟩
  · exact ⟨8669, 7, by norm_num⟩
  · exact ⟨8101, 577, by norm_num⟩
  · exact ⟨8677, 3, by norm_num⟩
  · exact ⟨8677, 5, by norm_num⟩
  · exact ⟨8681, 3, by norm_num⟩
  · exact ⟨8681, 5, by norm_num⟩
  · exact ⟨8681, 7, by norm_num⟩
  · exact ⟨8377, 313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4346 (i : ℕ) (lo : 4346 ≤ i) (hi : i ≤ 4360) : Row i := by
  interval_cases i
  · exact ⟨8689, 3, by norm_num⟩
  · exact ⟨8689, 5, by norm_num⟩
  · exact ⟨8693, 3, by norm_num⟩
  · exact ⟨8693, 5, by norm_num⟩
  · exact ⟨8693, 7, by norm_num⟩
  · exact ⟨8699, 3, by norm_num⟩
  · exact ⟨8699, 5, by norm_num⟩
  · exact ⟨8699, 7, by norm_num⟩
  · exact ⟨8311, 397, by norm_num⟩
  · exact ⟨8707, 3, by norm_num⟩
  · exact ⟨8707, 5, by norm_num⟩
  · exact ⟨8707, 7, by norm_num⟩
  · exact ⟨8713, 3, by norm_num⟩
  · exact ⟨8713, 5, by norm_num⟩
  · exact ⟨8713, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4361 (i : ℕ) (lo : 4361 ≤ i) (hi : i ≤ 4375) : Row i := by
  interval_cases i
  · exact ⟨8719, 3, by norm_num⟩
  · exact ⟨8719, 5, by norm_num⟩
  · exact ⟨8719, 7, by norm_num⟩
  · exact ⟨8681, 47, by norm_num⟩
  · exact ⟨8713, 17, by norm_num⟩
  · exact ⟨8629, 103, by norm_num⟩
  · exact ⟨8731, 3, by norm_num⟩
  · exact ⟨8731, 5, by norm_num⟩
  · exact ⟨8731, 7, by norm_num⟩
  · exact ⟨8737, 3, by norm_num⟩
  · exact ⟨8737, 5, by norm_num⟩
  · exact ⟨8741, 3, by norm_num⟩
  · exact ⟨8741, 5, by norm_num⟩
  · exact ⟨8741, 7, by norm_num⟩
  · exact ⟨8747, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4376 (i : ℕ) (lo : 4376 ≤ i) (hi : i ≤ 4390) : Row i := by
  interval_cases i
  · exact ⟨8747, 5, by norm_num⟩
  · exact ⟨8747, 7, by norm_num⟩
  · exact ⟨8753, 3, by norm_num⟩
  · exact ⟨8753, 5, by norm_num⟩
  · exact ⟨8753, 7, by norm_num⟩
  · exact ⟨8389, 373, by norm_num⟩
  · exact ⟨8761, 3, by norm_num⟩
  · exact ⟨8761, 5, by norm_num⟩
  · exact ⟨8761, 7, by norm_num⟩
  · exact ⟨8753, 17, by norm_num⟩
  · exact ⟨8669, 103, by norm_num⟩
  · exact ⟨8461, 313, by norm_num⟩
  · exact ⟨8753, 23, by norm_num⟩
  · exact ⟨8761, 17, by norm_num⟩
  · exact ⟨8677, 103, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4391 (i : ℕ) (lo : 4391 ≤ i) (hi : i ≤ 4405) : Row i := by
  interval_cases i
  · exact ⟨8779, 3, by norm_num⟩
  · exact ⟨8779, 5, by norm_num⟩
  · exact ⟨8783, 3, by norm_num⟩
  · exact ⟨8783, 5, by norm_num⟩
  · exact ⟨8783, 7, by norm_num⟩
  · exact ⟨8689, 103, by norm_num⟩
  · exact ⟨8747, 47, by norm_num⟩
  · exact ⟨8779, 17, by norm_num⟩
  · exact ⟨8221, 577, by norm_num⟩
  · exact ⟨8783, 17, by norm_num⟩
  · exact ⟨8779, 23, by norm_num⟩
  · exact ⟨8521, 283, by norm_num⟩
  · exact ⟨8803, 3, by norm_num⟩
  · exact ⟨8803, 5, by norm_num⟩
  · exact ⟨8807, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4406 (i : ℕ) (lo : 4406 ≤ i) (hi : i ≤ 4420) : Row i := by
  interval_cases i
  · exact ⟨8807, 5, by norm_num⟩
  · exact ⟨8807, 7, by norm_num⟩
  · exact ⟨8713, 103, by norm_num⟩
  · exact ⟨8681, 137, by norm_num⟩
  · exact ⟨8803, 17, by norm_num⟩
  · exact ⟨8819, 3, by norm_num⟩
  · exact ⟨8821, 3, by norm_num⟩
  · exact ⟨8821, 5, by norm_num⟩
  · exact ⟨8821, 7, by norm_num⟩
  · exact ⟨8807, 23, by norm_num⟩
  · exact ⟨8389, 443, by norm_num⟩
  · exact ⟨8831, 3, by norm_num⟩
  · exact ⟨8831, 5, by norm_num⟩
  · exact ⟨8831, 7, by norm_num⟩
  · exact ⟨8837, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4421 (i : ℕ) (lo : 4421 ≤ i) (hi : i ≤ 4435) : Row i := by
  interval_cases i
  · exact ⟨8839, 3, by norm_num⟩
  · exact ⟨8839, 5, by norm_num⟩
  · exact ⟨8839, 7, by norm_num⟩
  · exact ⟨8831, 17, by norm_num⟩
  · exact ⟨8803, 47, by norm_num⟩
  · exact ⟨8849, 3, by norm_num⟩
  · exact ⟨8849, 5, by norm_num⟩
  · exact ⟨8849, 7, by norm_num⟩
  · exact ⟨8461, 397, by norm_num⟩
  · exact ⟨8837, 23, by norm_num⟩
  · exact ⟨8839, 23, by norm_num⟩
  · exact ⟨8861, 3, by norm_num⟩
  · exact ⟨8863, 3, by norm_num⟩
  · exact ⟨8863, 5, by norm_num⟩
  · exact ⟨8867, 3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4286 ≤ i) (hi : i ≤ 4435) : Row i := by
  by_cases hb4286 : i ≤ 4300
  · exact cases4286 i (by omega) hb4286
  by_cases hb4301 : i ≤ 4315
  · exact cases4301 i (by omega) hb4301
  by_cases hb4316 : i ≤ 4330
  · exact cases4316 i (by omega) hb4316
  by_cases hb4331 : i ≤ 4345
  · exact cases4331 i (by omega) hb4331
  by_cases hb4346 : i ≤ 4360
  · exact cases4346 i (by omega) hb4346
  by_cases hb4361 : i ≤ 4375
  · exact cases4361 i (by omega) hb4361
  by_cases hb4376 : i ≤ 4390
  · exact cases4376 i (by omega) hb4376
  by_cases hb4391 : i ≤ 4405
  · exact cases4391 i (by omega) hb4391
  by_cases hb4406 : i ≤ 4420
  · exact cases4406 i (by omega) hb4406
  exact cases4421 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a220091_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hadm
  have heven : Even n := by
    rcases hadm with h | h
    · exact h.1
    · omega
  obtain ⟨j, hj⟩ := heven
  have he : n = 2 * (n / 2) := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact by
    rw [show n % 2 = 0 by omega]
    simpa using h
