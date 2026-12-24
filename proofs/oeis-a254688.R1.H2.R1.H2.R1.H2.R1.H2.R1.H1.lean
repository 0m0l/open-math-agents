import OMAReductions.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Index the odd inputs by m = 2i + 1. Each row supplies an even offset.
private abbrev Row (i : ℕ) : Prop :=
  let m := 2 * i + 1
  ∃ d : ℕ, Even d ∧ 0 < d ∧ d < m ∧ (m - d).Prime ∧ (m + d).Prime ∧ (2 * d + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases512 (i : ℕ) (lo : 512 ≤ i) (hi : i ≤ 526) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨186, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨138, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases527 (i : ℕ) (lo : 527 ≤ i) (hi : i ≤ 541) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨50, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases542 (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 556) : Row i := by
  interval_cases i
  · exact ⟨138, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨138, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨50, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases557 (i : ℕ) (lo : 557 ≤ i) (hi : i ≤ 571) : Row i := by
  interval_cases i
  · exact ⟨168, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨56, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨120, by norm_num, by norm_num⟩
  · exact ⟨98, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases572 (i : ℕ) (lo : 572 ≤ i) (hi : i ≤ 586) : Row i := by
  interval_cases i
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨128, by norm_num, by norm_num⟩
  · exact ⟨138, by norm_num, by norm_num⟩
  · exact ⟨270, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases587 (i : ℕ) (lo : 587 ≤ i) (hi : i ≤ 601) : Row i := by
  interval_cases i
  · exact ⟨114, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨98, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨138, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨186, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases602 (i : ℕ) (lo : 602 ≤ i) (hi : i ≤ 616) : Row i := by
  interval_cases i
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨156, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
  · exact ⟨56, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨140, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases617 (i : ℕ) (lo : 617 ≤ i) (hi : i ≤ 631) : Row i := by
  interval_cases i
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨186, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨50, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨168, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases632 (i : ℕ) (lo : 632 ≤ i) (hi : i ≤ 646) : Row i := by
  interval_cases i
  · exact ⟨36, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨156, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases647 (i : ℕ) (lo : 647 ≤ i) (hi : i ≤ 661) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨186, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨120, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨114, by norm_num, by norm_num⟩
  · exact ⟨116, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num⟩
  · exact ⟨168, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 512 ≤ i) (hi : i ≤ 661) : Row i := by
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
  by_cases hb617 : i ≤ 631
  · exact cases617 i (by omega) hb617
  by_cases hb632 : i ≤ 646
  · exact cases632 i (by omega) hb632
  exact cases647 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi ho
  obtain ⟨i, rfl⟩ := ho
  exact allCases i (by omega) (by omega)
