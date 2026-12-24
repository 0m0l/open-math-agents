import OMAReductions.R_oeis_a071636_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- The possible quotients by 24 are exactly 31 through 43.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 24 * i + 10

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases31 (i : ℕ) (lo : 31 ≤ i) (hi : i ≤ 43) : Row i := by
  interval_cases i
  · exact ⟨53, 701, by norm_num⟩
  · exact ⟨5, 773, by norm_num⟩
  · exact ⟨5, 797, by norm_num⟩
  · exact ⟨5, 821, by norm_num⟩
  · exact ⟨29, 821, by norm_num⟩
  · exact ⟨53, 821, by norm_num⟩
  · exact ⟨101, 797, by norm_num⟩
  · exact ⟨101, 821, by norm_num⟩
  · exact ⟨5, 941, by norm_num⟩
  · exact ⟨29, 941, by norm_num⟩
  · exact ⟨53, 941, by norm_num⟩
  · exact ⟨5, 1013, by norm_num⟩
  · exact ⟨29, 1013, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a071636_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have h := cases31 (n / 24) (by omega) (by omega)
  unfold Row at h
  rw [show 24 * (n / 24) + 10 = n by omega] at h
  exact h
