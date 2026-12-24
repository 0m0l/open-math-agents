import OMAReductions.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- The possible quotients by 24 are exactly 31 through 43.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 24 * i + 18

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases31 (i : ℕ) (lo : 31 ≤ i) (hi : i ≤ 43) : Row i := by
  interval_cases i
  · exact ⟨5, 757, by norm_num⟩
  · exact ⟨29, 757, by norm_num⟩
  · exact ⟨53, 757, by norm_num⟩
  · exact ⟨5, 829, by norm_num⟩
  · exact ⟨5, 853, by norm_num⟩
  · exact ⟨5, 877, by norm_num⟩
  · exact ⟨29, 877, by norm_num⟩
  · exact ⟨53, 877, by norm_num⟩
  · exact ⟨101, 853, by norm_num⟩
  · exact ⟨101, 877, by norm_num⟩
  · exact ⟨5, 997, by norm_num⟩
  · exact ⟨5, 1021, by norm_num⟩
  · exact ⟨29, 1021, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have h := cases31 (n / 24) (by omega) (by omega)
  unfold Row at h
  rw [show 24 * (n / 24) + 18 = n by omega] at h
  exact h
