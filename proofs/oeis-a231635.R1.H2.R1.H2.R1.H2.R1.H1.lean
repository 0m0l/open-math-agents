import OMAReductions.R_oeis_a231635_R1_H2_R1_H2_R1_H2_R1

-- Index the 150 odd candidates. For each admissible prime give the first valid split.
private abbrev Row (i : ℕ) : Prop :=
  let n := 251 + 2 * i
  n.Prime → ¬ (n - 2).Prime → ∃ j : ℕ, 2 ≤ j ∧ 2 * j ≤ n ∧ (j * (n - j) - 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases0 (i : ℕ) (lo : 0 ≤ i) (hi : i ≤ 14) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15 (i : ℕ) (lo : 15 ≤ i) (hi : i ≤ 29) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases30 (i : ℕ) (lo : 30 ≤ i) (hi : i ≤ 44) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨7, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases45 (i : ℕ) (lo : 45 ≤ i) (hi : i ≤ 59) : Row i := by
  interval_cases i
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨17, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases60 (i : ℕ) (lo : 60 ≤ i) (hi : i ≤ 74) : Row i := by
  interval_cases i
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨4, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases75 (i : ℕ) (lo : 75 ≤ i) (hi : i ≤ 89) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases90 (i : ℕ) (lo : 90 ≤ i) (hi : i ≤ 104) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨6, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases105 (i : ℕ) (lo : 105 ≤ i) (hi : i ≤ 119) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases120 (i : ℕ) (lo : 120 ≤ i) (hi : i ≤ 134) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases135 (i : ℕ) (lo : 135 ≤ i) (hi : i ≤ 149) : Row i := by
  interval_cases i
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun _ h => absurd (by decide) h
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)
  · exact fun hp _ => absurd hp (by decide)
  · exact fun _ _ => ⟨7, by norm_num⟩
  · exact fun hp _ => absurd hp (by decide)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 0 ≤ i) (hi : i ≤ 149) : Row i := by
  by_cases hb0 : i ≤ 14
  · exact cases0 i (by omega) hb0
  by_cases hb15 : i ≤ 29
  · exact cases15 i (by omega) hb15
  by_cases hb30 : i ≤ 44
  · exact cases30 i (by omega) hb30
  by_cases hb45 : i ≤ 59
  · exact cases45 i (by omega) hb45
  by_cases hb60 : i ≤ 74
  · exact cases60 i (by omega) hb60
  by_cases hb75 : i ≤ 89
  · exact cases75 i (by omega) hb75
  by_cases hb90 : i ≤ 104
  · exact cases90 i (by omega) hb90
  by_cases hb105 : i ≤ 119
  · exact cases105 i (by omega) hb105
  by_cases hb120 : i ≤ 134
  · exact cases120 i (by omega) hb120
  exact cases135 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp hprev
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 251 + 2 * (m - 125) := by omega
  rw [he] at hp hprev ⊢
  exact allCases (m - 125) (Nat.zero_le _) (by omega) hp hprev
