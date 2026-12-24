import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA234642.conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let t := i
  ∃ p : ℕ, 5 ≤ p ∧ p < t ∧ p.Prime ∧ (2*t-p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2451 (i : ℕ) (lo : 2451 ≤ i) (hi : i ≤ 2465) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2466 (i : ℕ) (lo : 2466 ≤ i) (hi : i ≤ 2480) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2481 (i : ℕ) (lo : 2481 ≤ i) (hi : i ≤ 2495) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2496 (i : ℕ) (lo : 2496 ≤ i) (hi : i ≤ 2510) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2511 (i : ℕ) (lo : 2511 ≤ i) (hi : i ≤ 2525) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2526 (i : ℕ) (lo : 2526 ≤ i) (hi : i ≤ 2540) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2541 (i : ℕ) (lo : 2541 ≤ i) (hi : i ≤ 2555) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2556 (i : ℕ) (lo : 2556 ≤ i) (hi : i ≤ 2570) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2571 (i : ℕ) (lo : 2571 ≤ i) (hi : i ≤ 2585) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2586 (i : ℕ) (lo : 2586 ≤ i) (hi : i ≤ 2600) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2601 (i : ℕ) (lo : 2601 ≤ i) (hi : i ≤ 2615) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2616 (i : ℕ) (lo : 2616 ≤ i) (hi : i ≤ 2630) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2631 (i : ℕ) (lo : 2631 ≤ i) (hi : i ≤ 2645) : Row i := by
  interval_cases i
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2646 (i : ℕ) (lo : 2646 ≤ i) (hi : i ≤ 2660) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2661 (i : ℕ) (lo : 2661 ≤ i) (hi : i ≤ 2675) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2676 (i : ℕ) (lo : 2676 ≤ i) (hi : i ≤ 2690) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨139, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2691 (i : ℕ) (lo : 2691 ≤ i) (hi : i ≤ 2705) : Row i := by
  interval_cases i
  · exact ⟨31, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2706 (i : ℕ) (lo : 2706 ≤ i) (hi : i ≤ 2720) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2721 (i : ℕ) (lo : 2721 ≤ i) (hi : i ≤ 2735) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2736 (i : ℕ) (lo : 2736 ≤ i) (hi : i ≤ 2750) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2451 ≤ i) (hi : i ≤ 2750) : Row i := by
  by_cases hb2451 : i ≤ 2465
  · exact cases2451 i (by omega) hb2451
  by_cases hb2466 : i ≤ 2480
  · exact cases2466 i (by omega) hb2466
  by_cases hb2481 : i ≤ 2495
  · exact cases2481 i (by omega) hb2481
  by_cases hb2496 : i ≤ 2510
  · exact cases2496 i (by omega) hb2496
  by_cases hb2511 : i ≤ 2525
  · exact cases2511 i (by omega) hb2511
  by_cases hb2526 : i ≤ 2540
  · exact cases2526 i (by omega) hb2526
  by_cases hb2541 : i ≤ 2555
  · exact cases2541 i (by omega) hb2541
  by_cases hb2556 : i ≤ 2570
  · exact cases2556 i (by omega) hb2556
  by_cases hb2571 : i ≤ 2585
  · exact cases2571 i (by omega) hb2571
  by_cases hb2586 : i ≤ 2600
  · exact cases2586 i (by omega) hb2586
  by_cases hb2601 : i ≤ 2615
  · exact cases2601 i (by omega) hb2601
  by_cases hb2616 : i ≤ 2630
  · exact cases2616 i (by omega) hb2616
  by_cases hb2631 : i ≤ 2645
  · exact cases2631 i (by omega) hb2631
  by_cases hb2646 : i ≤ 2660
  · exact cases2646 i (by omega) hb2646
  by_cases hb2661 : i ≤ 2675
  · exact cases2661 i (by omega) hb2661
  by_cases hb2676 : i ≤ 2690
  · exact cases2676 i (by omega) hb2676
  by_cases hb2691 : i ≤ 2705
  · exact cases2691 i (by omega) hb2691
  by_cases hb2706 : i ≤ 2720
  · exact cases2706 i (by omega) hb2706
  by_cases hb2721 : i ≤ 2735
  · exact cases2721 i (by omega) hb2721
  exact cases2736 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu
