import OMAReductions.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- A multiple of six keeps both endpoints in the same residue class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  n.Prime → ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ (n - 6 * t).Prime ∧ (n + 6 * t).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4625 (i : ℕ) (lo : 4625 ≤ i) (hi : i ≤ 4639) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4640 (i : ℕ) (lo : 4640 ≤ i) (hi : i ≤ 4654) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨25, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4655 (i : ℕ) (lo : 4655 ≤ i) (hi : i ≤ 4669) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨16, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4670 (i : ℕ) (lo : 4670 ≤ i) (hi : i ≤ 4684) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4685 (i : ℕ) (lo : 4685 ≤ i) (hi : i ≤ 4699) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4700 (i : ℕ) (lo : 4700 ≤ i) (hi : i ≤ 4714) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4715 (i : ℕ) (lo : 4715 ≤ i) (hi : i ≤ 4729) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨27, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4730 (i : ℕ) (lo : 4730 ≤ i) (hi : i ≤ 4744) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4745 (i : ℕ) (lo : 4745 ≤ i) (hi : i ≤ 4759) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4760 (i : ℕ) (lo : 4760 ≤ i) (hi : i ≤ 4774) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4625 ≤ i) (hi : i ≤ 4774) : Row i := by
  by_cases hb4625 : i ≤ 4639
  · exact cases4625 i (by omega) hb4625
  by_cases hb4640 : i ≤ 4654
  · exact cases4640 i (by omega) hb4640
  by_cases hb4655 : i ≤ 4669
  · exact cases4655 i (by omega) hb4655
  by_cases hb4670 : i ≤ 4684
  · exact cases4670 i (by omega) hb4670
  by_cases hb4685 : i ≤ 4699
  · exact cases4685 i (by omega) hb4685
  by_cases hb4700 : i ≤ 4714
  · exact cases4700 i (by omega) hb4700
  by_cases hb4715 : i ≤ 4729
  · exact cases4715 i (by omega) hb4715
  by_cases hb4730 : i ≤ 4744
  · exact cases4730 i (by omega) hb4730
  by_cases hb4745 : i ≤ 4759
  · exact cases4745 i (by omega) hb4745
  exact cases4760 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp _
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
