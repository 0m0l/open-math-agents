import OMAReductions.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Symmetric offsets in the class 5 modulo 6.
private abbrev Row (i : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ i ∧ (6*(i-d)+5).Prime ∧ (6*(i+d)+5).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 495) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases496 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 525) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases526 (i : ℕ) (lo : 526 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 555) : Row i := by
  interval_cases i
  · exact ⟨8, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases556 (i : ℕ) (lo : 556 ≤ i) (hi : i ≤ 570) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 585) : Row i := by
  interval_cases i
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases586 (i : ℕ) (lo : 586 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨38, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 615) : Row i := by
  interval_cases i
  · exact ⟨25, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases616 (i : ℕ) (lo : 616 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 645) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases646 (i : ℕ) (lo : 646 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 675) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases676 (i : ℕ) (lo : 676 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 705) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨34, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases706 (i : ℕ) (lo : 706 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 735) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases736 (i : ℕ) (lo : 736 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases751 (i : ℕ) (lo : 751 ≤ i) (hi : i ≤ 765) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases766 (i : ℕ) (lo : 766 ≤ i) (hi : i ≤ 780) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 780) : Row i := by
  by_cases hb481 : i ≤ 495
  · exact cases481 i (by omega) hb481
  by_cases hb496 : i ≤ 510
  · exact cases496 i (by omega) hb496
  by_cases hb511 : i ≤ 525
  · exact cases511 i (by omega) hb511
  by_cases hb526 : i ≤ 540
  · exact cases526 i (by omega) hb526
  by_cases hb541 : i ≤ 555
  · exact cases541 i (by omega) hb541
  by_cases hb556 : i ≤ 570
  · exact cases556 i (by omega) hb556
  by_cases hb571 : i ≤ 585
  · exact cases571 i (by omega) hb571
  by_cases hb586 : i ≤ 600
  · exact cases586 i (by omega) hb586
  by_cases hb601 : i ≤ 615
  · exact cases601 i (by omega) hb601
  by_cases hb616 : i ≤ 630
  · exact cases616 i (by omega) hb616
  by_cases hb631 : i ≤ 645
  · exact cases631 i (by omega) hb631
  by_cases hb646 : i ≤ 660
  · exact cases646 i (by omega) hb646
  by_cases hb661 : i ≤ 675
  · exact cases661 i (by omega) hb661
  by_cases hb676 : i ≤ 690
  · exact cases676 i (by omega) hb676
  by_cases hb691 : i ≤ 705
  · exact cases691 i (by omega) hb691
  by_cases hb706 : i ≤ 720
  · exact cases706 i (by omega) hb706
  by_cases hb721 : i ≤ 735
  · exact cases721 i (by omega) hb721
  by_cases hb736 : i ≤ 750
  · exact cases736 i (by omega) hb736
  by_cases hb751 : i ≤ 765
  · exact cases751 i (by omega) hb751
  exact cases766 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  exact allCases n (by omega) hhi
