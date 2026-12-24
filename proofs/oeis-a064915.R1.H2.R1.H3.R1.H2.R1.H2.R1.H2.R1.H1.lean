import OMAReductions.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Only multiples of seven are excluded.
private abbrev Row (i : ℕ) : Prop :=
  (¬ 7 ∣ i) → ∃ q : ℕ, q.Prime ∧ (30*i-q*49).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases513 (i : ℕ) (lo : 513 ≤ i) (hi : i ≤ 527) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases528 (i : ℕ) (lo : 528 ≤ i) (hi : i ≤ 542) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases543 (i : ℕ) (lo : 543 ≤ i) (hi : i ≤ 557) : Row i := by
  interval_cases i
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases558 (i : ℕ) (lo : 558 ≤ i) (hi : i ≤ 572) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases573 (i : ℕ) (lo : 573 ≤ i) (hi : i ≤ 587) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases588 (i : ℕ) (lo : 588 ≤ i) (hi : i ≤ 602) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases603 (i : ℕ) (lo : 603 ≤ i) (hi : i ≤ 617) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨37, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases618 (i : ℕ) (lo : 618 ≤ i) (hi : i ≤ 632) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases633 (i : ℕ) (lo : 633 ≤ i) (hi : i ≤ 647) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases648 (i : ℕ) (lo : 648 ≤ i) (hi : i ≤ 662) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases663 (i : ℕ) (lo : 663 ≤ i) (hi : i ≤ 677) : Row i := by
  interval_cases i
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases678 (i : ℕ) (lo : 678 ≤ i) (hi : i ≤ 692) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases693 (i : ℕ) (lo : 693 ≤ i) (hi : i ≤ 707) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases708 (i : ℕ) (lo : 708 ≤ i) (hi : i ≤ 722) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases723 (i : ℕ) (lo : 723 ≤ i) (hi : i ≤ 737) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases738 (i : ℕ) (lo : 738 ≤ i) (hi : i ≤ 752) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases753 (i : ℕ) (lo : 753 ≤ i) (hi : i ≤ 767) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases768 (i : ℕ) (lo : 768 ≤ i) (hi : i ≤ 782) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases783 (i : ℕ) (lo : 783 ≤ i) (hi : i ≤ 797) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨43, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases798 (i : ℕ) (lo : 798 ≤ i) (hi : i ≤ 812) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 513 ≤ i) (hi : i ≤ 812) : Row i := by
  by_cases hb513 : i ≤ 527
  · exact cases513 i (by omega) hb513
  by_cases hb528 : i ≤ 542
  · exact cases528 i (by omega) hb528
  by_cases hb543 : i ≤ 557
  · exact cases543 i (by omega) hb543
  by_cases hb558 : i ≤ 572
  · exact cases558 i (by omega) hb558
  by_cases hb573 : i ≤ 587
  · exact cases573 i (by omega) hb573
  by_cases hb588 : i ≤ 602
  · exact cases588 i (by omega) hb588
  by_cases hb603 : i ≤ 617
  · exact cases603 i (by omega) hb603
  by_cases hb618 : i ≤ 632
  · exact cases618 i (by omega) hb618
  by_cases hb633 : i ≤ 647
  · exact cases633 i (by omega) hb633
  by_cases hb648 : i ≤ 662
  · exact cases648 i (by omega) hb648
  by_cases hb663 : i ≤ 677
  · exact cases663 i (by omega) hb663
  by_cases hb678 : i ≤ 692
  · exact cases678 i (by omega) hb678
  by_cases hb693 : i ≤ 707
  · exact cases693 i (by omega) hb693
  by_cases hb708 : i ≤ 722
  · exact cases708 i (by omega) hb708
  by_cases hb723 : i ≤ 737
  · exact cases723 i (by omega) hb723
  by_cases hb738 : i ≤ 752
  · exact cases738 i (by omega) hb738
  by_cases hb753 : i ≤ 767
  · exact cases753 i (by omega) hb753
  by_cases hb768 : i ≤ 782
  · exact cases768 i (by omega) hb768
  by_cases hb783 : i ≤ 797
  · exact cases783 i (by omega) hb783
  exact cases798 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
