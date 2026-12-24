import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- For multiples of twelve, check the sign according to the parity of the exponent.
private abbrev Row (i : ℕ) : Prop :=
  let n := 12 * i
  ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (n + 2 ^ k + 1).Prime else (n + 2 ^ k - 1).Prime)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1466 (i : ℕ) (lo : 1466 ≤ i) (hi : i ≤ 1475) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1476 (i : ℕ) (lo : 1476 ≤ i) (hi : i ≤ 1485) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1486 (i : ℕ) (lo : 1486 ≤ i) (hi : i ≤ 1495) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1496 (i : ℕ) (lo : 1496 ≤ i) (hi : i ≤ 1505) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1506 (i : ℕ) (lo : 1506 ≤ i) (hi : i ≤ 1515) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1516 (i : ℕ) (lo : 1516 ≤ i) (hi : i ≤ 1525) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1526 (i : ℕ) (lo : 1526 ≤ i) (hi : i ≤ 1535) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1536 (i : ℕ) (lo : 1536 ≤ i) (hi : i ≤ 1545) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1546 (i : ℕ) (lo : 1546 ≤ i) (hi : i ≤ 1555) : Row i := by
  interval_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1556 (i : ℕ) (lo : 1556 ≤ i) (hi : i ≤ 1565) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1466 ≤ i) (hi : i ≤ 1565) : Row i := by
  by_cases hb1466 : i ≤ 1475
  · exact cases1466 i (by omega) hb1466
  by_cases hb1476 : i ≤ 1485
  · exact cases1476 i (by omega) hb1476
  by_cases hb1486 : i ≤ 1495
  · exact cases1486 i (by omega) hb1486
  by_cases hb1496 : i ≤ 1505
  · exact cases1496 i (by omega) hb1496
  by_cases hb1506 : i ≤ 1515
  · exact cases1506 i (by omega) hb1506
  by_cases hb1516 : i ≤ 1525
  · exact cases1516 i (by omega) hb1516
  by_cases hb1526 : i ≤ 1535
  · exact cases1526 i (by omega) hb1526
  by_cases hb1536 : i ≤ 1545
  · exact cases1536 i (by omega) hb1536
  by_cases hb1546 : i ≤ 1555
  · exact cases1546 i (by omega) hb1546
  exact cases1556 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h4 h3
  have he : n = 12 * (n / 12) := by omega
  have h := allCases (n / 12) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
