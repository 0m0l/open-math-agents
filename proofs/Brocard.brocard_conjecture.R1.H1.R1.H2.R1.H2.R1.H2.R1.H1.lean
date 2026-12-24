import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for Brocard.brocard_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let x := 2 * i + 1
  ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases482 (i : ℕ) (lo : 482 ≤ i) (hi : i ≤ 496) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases497 (i : ℕ) (lo : 497 ≤ i) (hi : i ≤ 511) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases512 (i : ℕ) (lo : 512 ≤ i) (hi : i ≤ 526) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases527 (i : ℕ) (lo : 527 ≤ i) (hi : i ≤ 541) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases542 (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 556) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases557 (i : ℕ) (lo : 557 ≤ i) (hi : i ≤ 571) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases572 (i : ℕ) (lo : 572 ≤ i) (hi : i ≤ 586) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨54, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases587 (i : ℕ) (lo : 587 ≤ i) (hi : i ≤ 601) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases602 (i : ℕ) (lo : 602 ≤ i) (hi : i ≤ 616) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases617 (i : ℕ) (lo : 617 ≤ i) (hi : i ≤ 631) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 482 ≤ i) (hi : i ≤ 631) : Row i := by
  by_cases hb482 : i ≤ 496
  · exact cases482 i (by omega) hb482
  by_cases hb497 : i ≤ 511
  · exact cases497 i (by omega) hb497
  by_cases hb512 : i ≤ 526
  · exact cases512 i (by omega) hb512
  by_cases hb527 : i ≤ 541
  · exact cases527 i (by omega) hb527
  by_cases hb542 : i ≤ 556
  · exact cases542 i (by omega) hb542
  by_cases hb557 : i ≤ 571
  · exact cases557 i (by omega) hb557
  by_cases hb572 : i ≤ 586
  · exact cases572 i (by omega) hb572
  by_cases hb587 : i ≤ 601
  · exact cases587 i (by omega) hb587
  by_cases hb602 : i ≤ 616
  · exact cases602 i (by omega) hb602
  exact cases617 i (by omega) hi

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  obtain ⟨u,huu⟩ := h0
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 2 * (n / 2) + 1 by omega] at h
