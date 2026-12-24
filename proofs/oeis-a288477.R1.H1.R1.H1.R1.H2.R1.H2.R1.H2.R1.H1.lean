import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- For multiples of twelve, check the sign according to the parity of the exponent.
private abbrev Row (i : ℕ) : Prop :=
  let n := 12 * i
  ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (n + 2 ^ k + 1).Prime else (n + 2 ^ k - 1).Prime)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1566 (i : ℕ) (lo : 1566 ≤ i) (hi : i ≤ 1580) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1581 (i : ℕ) (lo : 1581 ≤ i) (hi : i ≤ 1595) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1596 (i : ℕ) (lo : 1596 ≤ i) (hi : i ≤ 1610) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1611 (i : ℕ) (lo : 1611 ≤ i) (hi : i ≤ 1625) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1626 (i : ℕ) (lo : 1626 ≤ i) (hi : i ≤ 1640) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1641 (i : ℕ) (lo : 1641 ≤ i) (hi : i ≤ 1655) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1656 (i : ℕ) (lo : 1656 ≤ i) (hi : i ≤ 1665) : Row i := by
  interval_cases i
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1566 ≤ i) (hi : i ≤ 1665) : Row i := by
  by_cases hb1566 : i ≤ 1580
  · exact cases1566 i (by omega) hb1566
  by_cases hb1581 : i ≤ 1595
  · exact cases1581 i (by omega) hb1581
  by_cases hb1596 : i ≤ 1610
  · exact cases1596 i (by omega) hb1596
  by_cases hb1611 : i ≤ 1625
  · exact cases1611 i (by omega) hb1611
  by_cases hb1626 : i ≤ 1640
  · exact cases1626 i (by omega) hb1626
  by_cases hb1641 : i ≤ 1655
  · exact cases1641 i (by omega) hb1641
  exact cases1656 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ h4 h3
  have he : n = 12 * (n / 12) := by omega
  have h := allCases (n / 12) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
