import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Choose a single member of the filtered range.
open OeisA103151

private abbrev Row (i : ℕ) : Prop :=
  let n := 6*i+2
  ∃ p : ℕ, p < n+1 ∧ p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧ Nat.Prime (2*n+1-2*p)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20 (i : ℕ) (lo : 20 ≤ i) (hi : i ≤ 34) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases35 (i : ℕ) (lo : 35 ≤ i) (hi : i ≤ 49) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50 (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 64) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases65 (i : ℕ) (lo : 65 ≤ i) (hi : i ≤ 69) : Row i := by
  interval_cases i
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 20 ≤ i) (hi : i ≤ 69) : Row i := by
  by_cases hb20 : i ≤ 34
  · exact cases20 i (by omega) hb20
  by_cases hb35 : i ≤ 49
  · exact cases35 i (by omega) hb35
  by_cases hb50 : i ≤ 64
  · exact cases50 i (by omega) hb50
  exact cases65 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu h3 _ h2
  obtain ⟨p,h⟩ := allCases (n/6) (by omega) (by omega)
  dsimp at h
  rw [show 6 * (n/6) + 2 = n by omega] at h
  unfold a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2⟩⟩
