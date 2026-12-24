import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Choose a positive second square in the stated range.
private abbrev Row (i : ℕ) : Prop :=
  let n := 8 * i + 1
  n.Prime → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n^2 + b^2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases682 (i : ℕ) (lo : 682 ≤ i) (hi : i ≤ 696) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases697 (i : ℕ) (lo : 697 ≤ i) (hi : i ≤ 711) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases712 (i : ℕ) (lo : 712 ≤ i) (hi : i ≤ 718) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 682 ≤ i) (hi : i ≤ 718) : Row i := by
  by_cases hb682 : i ≤ 696
  · exact cases682 i (by omega) hb682
  by_cases hb697 : i ≤ 711
  · exact cases697 i (by omega) hb697
  exact cases712 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp hm
  have he : n = 8 * (n / 8) + 1 := by omega
  have h := allCases (n / 8) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
