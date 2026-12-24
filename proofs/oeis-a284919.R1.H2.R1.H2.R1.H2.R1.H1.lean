import OMAReductions.R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1

-- A prime offset around 6i with both neighbors prime.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < 6*i ∧ (6*i-p).Prime ∧ (6*i+p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases463 (i : ℕ) (lo : 463 ≤ i) (hi : i ≤ 477) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases478 (i : ℕ) (lo : 478 ≤ i) (hi : i ≤ 492) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases493 (i : ℕ) (lo : 493 ≤ i) (hi : i ≤ 507) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases508 (i : ℕ) (lo : 508 ≤ i) (hi : i ≤ 522) : Row i := by
  interval_cases i
  · exact ⟨139, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨71, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases523 (i : ℕ) (lo : 523 ≤ i) (hi : i ≤ 537) : Row i := by
  interval_cases i
  · exact ⟨29, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨89, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases538 (i : ℕ) (lo : 538 ≤ i) (hi : i ≤ 552) : Row i := by
  interval_cases i
  · exact ⟨179, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨83, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases553 (i : ℕ) (lo : 553 ≤ i) (hi : i ≤ 567) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases568 (i : ℕ) (lo : 568 ≤ i) (hi : i ≤ 582) : Row i := by
  interval_cases i
  · exact ⟨61, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨79, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases583 (i : ℕ) (lo : 583 ≤ i) (hi : i ≤ 597) : Row i := by
  interval_cases i
  · exact ⟨29, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases598 (i : ℕ) (lo : 598 ≤ i) (hi : i ≤ 612) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases613 (i : ℕ) (lo : 613 ≤ i) (hi : i ≤ 627) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨61, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases628 (i : ℕ) (lo : 628 ≤ i) (hi : i ≤ 642) : Row i := by
  interval_cases i
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases643 (i : ℕ) (lo : 643 ≤ i) (hi : i ≤ 657) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases658 (i : ℕ) (lo : 658 ≤ i) (hi : i ≤ 672) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases673 (i : ℕ) (lo : 673 ≤ i) (hi : i ≤ 687) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases688 (i : ℕ) (lo : 688 ≤ i) (hi : i ≤ 702) : Row i := by
  interval_cases i
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨59, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases703 (i : ℕ) (lo : 703 ≤ i) (hi : i ≤ 717) : Row i := by
  interval_cases i
  · exact ⟨41, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨61, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases718 (i : ℕ) (lo : 718 ≤ i) (hi : i ≤ 732) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases733 (i : ℕ) (lo : 733 ≤ i) (hi : i ≤ 747) : Row i := by
  interval_cases i
  · exact ⟨59, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨127, by norm_num⟩
  · exact ⟨31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases748 (i : ℕ) (lo : 748 ≤ i) (hi : i ≤ 762) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 463 ≤ i) (hi : i ≤ 762) : Row i := by
  by_cases hb463 : i ≤ 477
  · exact cases463 i (by omega) hb463
  by_cases hb478 : i ≤ 492
  · exact cases478 i (by omega) hb478
  by_cases hb493 : i ≤ 507
  · exact cases493 i (by omega) hb493
  by_cases hb508 : i ≤ 522
  · exact cases508 i (by omega) hb508
  by_cases hb523 : i ≤ 537
  · exact cases523 i (by omega) hb523
  by_cases hb538 : i ≤ 552
  · exact cases538 i (by omega) hb538
  by_cases hb553 : i ≤ 567
  · exact cases553 i (by omega) hb553
  by_cases hb568 : i ≤ 582
  · exact cases568 i (by omega) hb568
  by_cases hb583 : i ≤ 597
  · exact cases583 i (by omega) hb583
  by_cases hb598 : i ≤ 612
  · exact cases598 i (by omega) hb598
  by_cases hb613 : i ≤ 627
  · exact cases613 i (by omega) hb613
  by_cases hb628 : i ≤ 642
  · exact cases628 i (by omega) hb628
  by_cases hb643 : i ≤ 657
  · exact cases643 i (by omega) hb643
  by_cases hb658 : i ≤ 672
  · exact cases658 i (by omega) hb658
  by_cases hb673 : i ≤ 687
  · exact cases673 i (by omega) hb673
  by_cases hb688 : i ≤ 702
  · exact cases688 i (by omega) hb688
  by_cases hb703 : i ≤ 717
  · exact cases703 i (by omega) hb703
  by_cases hb718 : i ≤ 732
  · exact cases718 i (by omega) hb718
  by_cases hb733 : i ≤ 747
  · exact cases733 i (by omega) hb733
  exact cases748 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
