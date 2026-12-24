import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA234642.conjecture.R2.H1.R2.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let r := i
  r.Prime → ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨34, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨26, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨16, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨28, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨16, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨28, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨16, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨20, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 800) : Row i := by
  by_cases hb501 : i ≤ 515
  · exact cases501 i (by omega) hb501
  by_cases hb516 : i ≤ 530
  · exact cases516 i (by omega) hb516
  by_cases hb531 : i ≤ 545
  · exact cases531 i (by omega) hb531
  by_cases hb546 : i ≤ 560
  · exact cases546 i (by omega) hb546
  by_cases hb561 : i ≤ 575
  · exact cases561 i (by omega) hb561
  by_cases hb576 : i ≤ 590
  · exact cases576 i (by omega) hb576
  by_cases hb591 : i ≤ 605
  · exact cases591 i (by omega) hb591
  by_cases hb606 : i ≤ 620
  · exact cases606 i (by omega) hb606
  by_cases hb621 : i ≤ 635
  · exact cases621 i (by omega) hb621
  by_cases hb636 : i ≤ 650
  · exact cases636 i (by omega) hb636
  by_cases hb651 : i ≤ 665
  · exact cases651 i (by omega) hb651
  by_cases hb666 : i ≤ 680
  · exact cases666 i (by omega) hb666
  by_cases hb681 : i ≤ 695
  · exact cases681 i (by omega) hb681
  by_cases hb696 : i ≤ 710
  · exact cases696 i (by omega) hb696
  by_cases hb711 : i ≤ 725
  · exact cases711 i (by omega) hb711
  by_cases hb726 : i ≤ 740
  · exact cases726 i (by omega) hb726
  by_cases hb741 : i ≤ 755
  · exact cases741 i (by omega) hb741
  by_cases hb756 : i ≤ 770
  · exact cases756 i (by omega) hb756
  by_cases hb771 : i ≤ 785
  · exact cases771 i (by omega) hb771
  exact cases786 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu h0
