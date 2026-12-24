import OMAReductions.R_oeis_a306400_R1_H2_R1_H2_R1_H2_R1

-- The residues 6i + 5 give just fifty candidates, many composite.
private abbrev Row (i : ℕ) : Prop :=
  let p := 6 * i + 5
  p.Prime → ∃ q : ℕ, q.Prime ∧ (p + q ^ 2 - 1).Prime ∧ (p + q ^ 2 + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases216 (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 235) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨47, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases236 (i : ℕ) (lo : 236 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact fun _ => ⟨43, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨577, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨43, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 265) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 265) : Row i := by
  by_cases hb216 : i ≤ 225
  · exact cases216 i (by omega) hb216
  by_cases hb226 : i ≤ 235
  · exact cases226 i (by omega) hb226
  by_cases hb236 : i ≤ 245
  · exact cases236 i (by omega) hb236
  by_cases hb246 : i ≤ 255
  · exact cases246 i (by omega) hb246
  exact cases256 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a306400_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod
  have he : p = 6 * (p / 6) + 5 := by omega
  have h := allCases (p / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
