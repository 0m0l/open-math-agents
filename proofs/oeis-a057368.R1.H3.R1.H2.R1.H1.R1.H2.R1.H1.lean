import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Choose a positive second square in the stated range.
private abbrev Row (i : ℕ) : Prop :=
  let n := 8 * i + 1
  n.Prime → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n^2 + b^2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases644 (i : ℕ) (lo : 644 ≤ i) (hi : i ≤ 658) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases659 (i : ℕ) (lo : 659 ≤ i) (hi : i ≤ 673) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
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
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases674 (i : ℕ) (lo : 674 ≤ i) (hi : i ≤ 681) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨28, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 644 ≤ i) (hi : i ≤ 681) : Row i := by
  by_cases hb644 : i ≤ 658
  · exact cases644 i (by omega) hb644
  by_cases hb659 : i ≤ 673
  · exact cases659 i (by omega) hb659
  exact cases674 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hp hm
  have he : n = 8 * (n / 8) + 1 := by omega
  have h := allCases (n / 8) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
