import OMAReductions.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1

-- Split twice the center into two primes in the same residue class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 1
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q%6=1 ∧ r%6=1 ∧ q+r=2*n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases26 (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 40) : Row i := by
  interval_cases i
  · exact ⟨7, 307, by norm_num⟩
  · exact ⟨13, 313, by norm_num⟩
  · exact ⟨7, 331, by norm_num⟩
  · exact ⟨13, 337, by norm_num⟩
  · exact ⟨13, 349, by norm_num⟩
  · exact ⟨7, 367, by norm_num⟩
  · exact ⟨7, 379, by norm_num⟩
  · exact ⟨19, 379, by norm_num⟩
  · exact ⟨13, 397, by norm_num⟩
  · exact ⟨13, 409, by norm_num⟩
  · exact ⟨13, 421, by norm_num⟩
  · exact ⟨7, 439, by norm_num⟩
  · exact ⟨19, 439, by norm_num⟩
  · exact ⟨7, 463, by norm_num⟩
  · exact ⟨19, 463, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases41 (i : ℕ) (lo : 41 ≤ i) (hi : i ≤ 55) : Row i := by
  interval_cases i
  · exact ⟨7, 487, by norm_num⟩
  · exact ⟨7, 499, by norm_num⟩
  · exact ⟨19, 499, by norm_num⟩
  · exact ⟨7, 523, by norm_num⟩
  · exact ⟨19, 523, by norm_num⟩
  · exact ⟨7, 547, by norm_num⟩
  · exact ⟨19, 547, by norm_num⟩
  · exact ⟨7, 571, by norm_num⟩
  · exact ⟨13, 577, by norm_num⟩
  · exact ⟨31, 571, by norm_num⟩
  · exact ⟨7, 607, by norm_num⟩
  · exact ⟨7, 619, by norm_num⟩
  · exact ⟨7, 631, by norm_num⟩
  · exact ⟨7, 643, by norm_num⟩
  · exact ⟨19, 643, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases56 (i : ℕ) (lo : 56 ≤ i) (hi : i ≤ 70) : Row i := by
  interval_cases i
  · exact ⟨13, 661, by norm_num⟩
  · exact ⟨13, 673, by norm_num⟩
  · exact ⟨7, 691, by norm_num⟩
  · exact ⟨19, 691, by norm_num⟩
  · exact ⟨13, 709, by norm_num⟩
  · exact ⟨7, 727, by norm_num⟩
  · exact ⟨7, 739, by norm_num⟩
  · exact ⟨7, 751, by norm_num⟩
  · exact ⟨13, 757, by norm_num⟩
  · exact ⟨13, 769, by norm_num⟩
  · exact ⟨7, 787, by norm_num⟩
  · exact ⟨19, 787, by norm_num⟩
  · exact ⟨7, 811, by norm_num⟩
  · exact ⟨7, 823, by norm_num⟩
  · exact ⟨13, 829, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases71 (i : ℕ) (lo : 71 ≤ i) (hi : i ≤ 75) : Row i := by
  interval_cases i
  · exact ⟨31, 823, by norm_num⟩
  · exact ⟨7, 859, by norm_num⟩
  · exact ⟨19, 859, by norm_num⟩
  · exact ⟨7, 883, by norm_num⟩
  · exact ⟨19, 883, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 75) : Row i := by
  by_cases hb26 : i ≤ 40
  · exact cases26 i (by omega) hb26
  by_cases hb41 : i ≤ 55
  · exact cases41 i (by omega) hb41
  by_cases hb56 : i ≤ 70
  · exact cases56 i (by omega) hb56
  exact cases71 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm _ _
  have he : n = 6 * (n / 6) + 1 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
