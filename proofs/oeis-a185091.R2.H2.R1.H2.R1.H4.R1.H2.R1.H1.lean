import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1_H4_R1_H2_R1

-- The odd multiples of three have the form 6i + 3.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 3
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 2 * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6692 (i : ℕ) (lo : 6692 ≤ i) (hi : i ≤ 6701) : Row i := by
  interval_cases i
  · exact ⟨40151, 2, by norm_num⟩
  · exact ⟨40151, 5, by norm_num⟩
  · exact ⟨40163, 2, by norm_num⟩
  · exact ⟨40169, 2, by norm_num⟩
  · exact ⟨40169, 5, by norm_num⟩
  · exact ⟨40163, 11, by norm_num⟩
  · exact ⟨40177, 7, by norm_num⟩
  · exact ⟨40193, 2, by norm_num⟩
  · exact ⟨40193, 5, by norm_num⟩
  · exact ⟨40163, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6702 (i : ℕ) (lo : 6702 ≤ i) (hi : i ≤ 6711) : Row i := by
  interval_cases i
  · exact ⟨40193, 11, by norm_num⟩
  · exact ⟨40163, 29, by norm_num⟩
  · exact ⟨40213, 7, by norm_num⟩
  · exact ⟨40151, 41, by norm_num⟩
  · exact ⟨40213, 13, by norm_num⟩
  · exact ⟨40241, 2, by norm_num⟩
  · exact ⟨40241, 5, by norm_num⟩
  · exact ⟨40253, 2, by norm_num⟩
  · exact ⟨40253, 5, by norm_num⟩
  · exact ⟨40231, 19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6712 (i : ℕ) (lo : 6712 ≤ i) (hi : i ≤ 6721) : Row i := by
  interval_cases i
  · exact ⟨40253, 11, by norm_num⟩
  · exact ⟨40277, 2, by norm_num⟩
  · exact ⟨40283, 2, by norm_num⟩
  · exact ⟨40289, 2, by norm_num⟩
  · exact ⟨40289, 5, by norm_num⟩
  · exact ⟨40283, 11, by norm_num⟩
  · exact ⟨40289, 11, by norm_num⟩
  · exact ⟨40283, 17, by norm_num⟩
  · exact ⟨40289, 17, by norm_num⟩
  · exact ⟨40283, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6722 (i : ℕ) (lo : 6722 ≤ i) (hi : i ≤ 6731) : Row i := by
  interval_cases i
  · exact ⟨40289, 23, by norm_num⟩
  · exact ⟨40283, 29, by norm_num⟩
  · exact ⟨40343, 2, by norm_num⟩
  · exact ⟨40343, 5, by norm_num⟩
  · exact ⟨40277, 41, by norm_num⟩
  · exact ⟨40361, 2, by norm_num⟩
  · exact ⟨40361, 5, by norm_num⟩
  · exact ⟨40351, 13, by norm_num⟩
  · exact ⟨40361, 11, by norm_num⟩
  · exact ⟨40351, 19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6732 (i : ℕ) (lo : 6732 ≤ i) (hi : i ≤ 6741) : Row i := by
  interval_cases i
  · exact ⟨40361, 17, by norm_num⟩
  · exact ⟨40387, 7, by norm_num⟩
  · exact ⟨40361, 23, by norm_num⟩
  · exact ⟨40387, 13, by norm_num⟩
  · exact ⟨40361, 29, by norm_num⟩
  · exact ⟨40387, 19, by norm_num⟩
  · exact ⟨40427, 2, by norm_num⟩
  · exact ⟨40433, 2, by norm_num⟩
  · exact ⟨40433, 5, by norm_num⟩
  · exact ⟨40427, 11, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 6692 ≤ i) (hi : i ≤ 6741) : Row i := by
  by_cases hb6692 : i ≤ 6701
  · exact cases6692 i (by omega) hb6692
  by_cases hb6702 : i ≤ 6711
  · exact cases6702 i (by omega) hb6702
  by_cases hb6712 : i ≤ 6721
  · exact cases6712 i (by omega) hb6712
  by_cases hb6722 : i ≤ 6731
  · exact cases6722 i (by omega) hb6722
  exact cases6732 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a185091_R2_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi ho hd
  obtain ⟨j, hj⟩ := ho
  have he : n = 6 * (n / 6) + 3 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
