import OMAReductions.R_oeis_a127329_R2_H1_R1_H2_R1

-- The quotient by six indexes all candidates in this residue class.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 1
  ∃ d : ℕ, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4025 (i : ℕ) (lo : 4025 ≤ i) (hi : i ≤ 4034) : Row i := by
  interval_cases i
  · exact ⟨18, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨144, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨24, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4035 (i : ℕ) (lo : 4035 ≤ i) (hi : i ≤ 4044) : Row i := by
  interval_cases i
  · exact ⟨162, by norm_num⟩
  · exact ⟨120, by norm_num⟩
  · exact ⟨114, by norm_num⟩
  · exact ⟨108, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨132, by norm_num⟩
  · exact ⟨126, by norm_num⟩
  · exact ⟨84, by norm_num⟩
  · exact ⟨78, by norm_num⟩
  · exact ⟨114, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4045 (i : ℕ) (lo : 4045 ≤ i) (hi : i ≤ 4054) : Row i := by
  interval_cases i
  · exact ⟨102, by norm_num⟩
  · exact ⟨96, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨180, by norm_num⟩
  · exact ⟨126, by norm_num⟩
  · exact ⟨72, by norm_num⟩
  · exact ⟨84, by norm_num⟩
  · exact ⟨66, by norm_num⟩
  · exact ⟨72, by norm_num⟩
  · exact ⟨96, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4055 (i : ℕ) (lo : 4055 ≤ i) (hi : i ≤ 4064) : Row i := by
  interval_cases i
  · exact ⟨108, by norm_num⟩
  · exact ⟨234, by norm_num⟩
  · exact ⟨96, by norm_num⟩
  · exact ⟨120, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨138, by norm_num⟩
  · exact ⟨264, by norm_num⟩
  · exact ⟨126, by norm_num⟩
  · exact ⟨42, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4065 (i : ℕ) (lo : 4065 ≤ i) (hi : i ≤ 4074) : Row i := by
  interval_cases i
  · exact ⟨240, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨66, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨264, by norm_num⟩
  · exact ⟨60, by norm_num⟩
  · exact ⟨24, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4025 ≤ i) (hi : i ≤ 4074) : Row i := by
  by_cases hb4025 : i ≤ 4034
  · exact cases4025 i (by omega) hb4025
  by_cases hb4035 : i ≤ 4044
  · exact cases4035 i (by omega) hb4035
  by_cases hb4045 : i ≤ 4054
  · exact cases4045 i (by omega) hb4045
  by_cases hb4055 : i ≤ 4064
  · exact cases4055 i (by omega) hb4055
  exact cases4065 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a127329_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ hm
  have he : n = 6 * (n / 6) + 1 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
