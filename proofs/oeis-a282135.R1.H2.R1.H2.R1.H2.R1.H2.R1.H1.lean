import OMAReductions.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a282135.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ a < b ∧ a + b = k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨1, 500, by norm_num⟩
  · exact ⟨2, 500, by norm_num⟩
  · exact ⟨3, 500, by norm_num⟩
  · exact ⟨1, 503, by norm_num⟩
  · exact ⟨2, 503, by norm_num⟩
  · exact ⟨3, 503, by norm_num⟩
  · exact ⟨1, 506, by norm_num⟩
  · exact ⟨2, 506, by norm_num⟩
  · exact ⟨1, 508, by norm_num⟩
  · exact ⟨2, 508, by norm_num⟩
  · exact ⟨1, 510, by norm_num⟩
  · exact ⟨1, 511, by norm_num⟩
  · exact ⟨2, 511, by norm_num⟩
  · exact ⟨1, 513, by norm_num⟩
  · exact ⟨2, 513, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨3, 513, by norm_num⟩
  · exact ⟨6, 511, by norm_num⟩
  · exact ⟨5, 513, by norm_num⟩
  · exact ⟨1, 518, by norm_num⟩
  · exact ⟨2, 518, by norm_num⟩
  · exact ⟨1, 520, by norm_num⟩
  · exact ⟨2, 520, by norm_num⟩
  · exact ⟨3, 520, by norm_num⟩
  · exact ⟨6, 518, by norm_num⟩
  · exact ⟨5, 520, by norm_num⟩
  · exact ⟨6, 520, by norm_num⟩
  · exact ⟨7, 520, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩
  · exact ⟨1, 528, by norm_num⟩
  · exact ⟨2, 528, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨1, 530, by norm_num⟩
  · exact ⟨1, 531, by norm_num⟩
  · exact ⟨2, 531, by norm_num⟩
  · exact ⟨3, 531, by norm_num⟩
  · exact ⟨5, 530, by norm_num⟩
  · exact ⟨5, 531, by norm_num⟩
  · exact ⟨1, 536, by norm_num⟩
  · exact ⟨2, 536, by norm_num⟩
  · exact ⟨1, 538, by norm_num⟩
  · exact ⟨2, 538, by norm_num⟩
  · exact ⟨3, 538, by norm_num⟩
  · exact ⟨6, 536, by norm_num⟩
  · exact ⟨1, 542, by norm_num⟩
  · exact ⟨1, 543, by norm_num⟩
  · exact ⟨2, 543, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨1, 545, by norm_num⟩
  · exact ⟨2, 545, by norm_num⟩
  · exact ⟨3, 545, by norm_num⟩
  · exact ⟨6, 543, by norm_num⟩
  · exact ⟨5, 545, by norm_num⟩
  · exact ⟨1, 550, by norm_num⟩
  · exact ⟨1, 551, by norm_num⟩
  · exact ⟨1, 552, by norm_num⟩
  · exact ⟨1, 553, by norm_num⟩
  · exact ⟨2, 553, by norm_num⟩
  · exact ⟨1, 555, by norm_num⟩
  · exact ⟨2, 555, by norm_num⟩
  · exact ⟨1, 557, by norm_num⟩
  · exact ⟨2, 557, by norm_num⟩
  · exact ⟨3, 557, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨1, 560, by norm_num⟩
  · exact ⟨2, 560, by norm_num⟩
  · exact ⟨1, 562, by norm_num⟩
  · exact ⟨2, 562, by norm_num⟩
  · exact ⟨3, 562, by norm_num⟩
  · exact ⟨1, 565, by norm_num⟩
  · exact ⟨2, 565, by norm_num⟩
  · exact ⟨3, 565, by norm_num⟩
  · exact ⟨7, 562, by norm_num⟩
  · exact ⟨5, 565, by norm_num⟩
  · exact ⟨6, 565, by norm_num⟩
  · exact ⟨7, 565, by norm_num⟩
  · exact ⟨1, 572, by norm_num⟩
  · exact ⟨2, 572, by norm_num⟩
  · exact ⟨3, 572, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨11, 565, by norm_num⟩
  · exact ⟨1, 576, by norm_num⟩
  · exact ⟨1, 577, by norm_num⟩
  · exact ⟨1, 578, by norm_num⟩
  · exact ⟨2, 578, by norm_num⟩
  · exact ⟨3, 578, by norm_num⟩
  · exact ⟨5, 577, by norm_num⟩
  · exact ⟨5, 578, by norm_num⟩
  · exact ⟨1, 583, by norm_num⟩
  · exact ⟨2, 583, by norm_num⟩
  · exact ⟨1, 585, by norm_num⟩
  · exact ⟨1, 586, by norm_num⟩
  · exact ⟨2, 586, by norm_num⟩
  · exact ⟨1, 588, by norm_num⟩
  · exact ⟨2, 588, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨1, 590, by norm_num⟩
  · exact ⟨1, 591, by norm_num⟩
  · exact ⟨2, 591, by norm_num⟩
  · exact ⟨1, 593, by norm_num⟩
  · exact ⟨2, 593, by norm_num⟩
  · exact ⟨1, 595, by norm_num⟩
  · exact ⟨2, 595, by norm_num⟩
  · exact ⟨1, 597, by norm_num⟩
  · exact ⟨2, 597, by norm_num⟩
  · exact ⟨3, 597, by norm_num⟩
  · exact ⟨6, 595, by norm_num⟩
  · exact ⟨1, 601, by norm_num⟩
  · exact ⟨1, 602, by norm_num⟩
  · exact ⟨2, 602, by norm_num⟩
  · exact ⟨3, 602, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨1, 605, by norm_num⟩
  · exact ⟨1, 606, by norm_num⟩
  · exact ⟨1, 607, by norm_num⟩
  · exact ⟨2, 607, by norm_num⟩
  · exact ⟨3, 607, by norm_num⟩
  · exact ⟨5, 606, by norm_num⟩
  · exact ⟨5, 607, by norm_num⟩
  · exact ⟨1, 612, by norm_num⟩
  · exact ⟨2, 612, by norm_num⟩
  · exact ⟨3, 612, by norm_num⟩
  · exact ⟨1, 615, by norm_num⟩
  · exact ⟨1, 616, by norm_num⟩
  · exact ⟨2, 616, by norm_num⟩
  · exact ⟨1, 618, by norm_num⟩
  · exact ⟨2, 618, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨3, 618, by norm_num⟩
  · exact ⟨1, 621, by norm_num⟩
  · exact ⟨1, 622, by norm_num⟩
  · exact ⟨1, 623, by norm_num⟩
  · exact ⟨2, 623, by norm_num⟩
  · exact ⟨3, 623, by norm_num⟩
  · exact ⟨5, 622, by norm_num⟩
  · exact ⟨5, 623, by norm_num⟩
  · exact ⟨1, 628, by norm_num⟩
  · exact ⟨2, 628, by norm_num⟩
  · exact ⟨3, 628, by norm_num⟩
  · exact ⟨10, 622, by norm_num⟩
  · exact ⟨1, 632, by norm_num⟩
  · exact ⟨2, 632, by norm_num⟩
  · exact ⟨3, 632, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨13, 623, by norm_num⟩
  · exact ⟨5, 632, by norm_num⟩
  · exact ⟨1, 637, by norm_num⟩
  · exact ⟨2, 637, by norm_num⟩
  · exact ⟨3, 637, by norm_num⟩
  · exact ⟨13, 628, by norm_num⟩
  · exact ⟨1, 641, by norm_num⟩
  · exact ⟨1, 642, by norm_num⟩
  · exact ⟨2, 642, by norm_num⟩
  · exact ⟨3, 642, by norm_num⟩
  · exact ⟨5, 641, by norm_num⟩
  · exact ⟨1, 646, by norm_num⟩
  · exact ⟨2, 646, by norm_num⟩
  · exact ⟨1, 648, by norm_num⟩
  · exact ⟨2, 648, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨3, 648, by norm_num⟩
  · exact ⟨1, 651, by norm_num⟩
  · exact ⟨2, 651, by norm_num⟩
  · exact ⟨1, 653, by norm_num⟩
  · exact ⟨2, 653, by norm_num⟩
  · exact ⟨1, 655, by norm_num⟩
  · exact ⟨2, 655, by norm_num⟩
  · exact ⟨1, 657, by norm_num⟩
  · exact ⟨2, 657, by norm_num⟩
  · exact ⟨3, 657, by norm_num⟩
  · exact ⟨6, 655, by norm_num⟩
  · exact ⟨1, 661, by norm_num⟩
  · exact ⟨2, 661, by norm_num⟩
  · exact ⟨3, 661, by norm_num⟩
  · exact ⟨10, 655, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨5, 661, by norm_num⟩
  · exact ⟨6, 661, by norm_num⟩
  · exact ⟨1, 667, by norm_num⟩
  · exact ⟨2, 667, by norm_num⟩
  · exact ⟨3, 667, by norm_num⟩
  · exact ⟨1, 670, by norm_num⟩
  · exact ⟨1, 671, by norm_num⟩
  · exact ⟨2, 671, by norm_num⟩
  · exact ⟨3, 671, by norm_num⟩
  · exact ⟨5, 670, by norm_num⟩
  · exact ⟨1, 675, by norm_num⟩
  · exact ⟨1, 676, by norm_num⟩
  · exact ⟨2, 676, by norm_num⟩
  · exact ⟨3, 676, by norm_num⟩
  · exact ⟨5, 675, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨5, 676, by norm_num⟩
  · exact ⟨6, 676, by norm_num⟩
  · exact ⟨1, 682, by norm_num⟩
  · exact ⟨1, 683, by norm_num⟩
  · exact ⟨2, 683, by norm_num⟩
  · exact ⟨1, 685, by norm_num⟩
  · exact ⟨2, 685, by norm_num⟩
  · exact ⟨3, 685, by norm_num⟩
  · exact ⟨1, 688, by norm_num⟩
  · exact ⟨2, 688, by norm_num⟩
  · exact ⟨3, 688, by norm_num⟩
  · exact ⟨7, 685, by norm_num⟩
  · exact ⟨1, 692, by norm_num⟩
  · exact ⟨1, 693, by norm_num⟩
  · exact ⟨2, 693, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨3, 693, by norm_num⟩
  · exact ⟨1, 696, by norm_num⟩
  · exact ⟨2, 696, by norm_num⟩
  · exact ⟨3, 696, by norm_num⟩
  · exact ⟨7, 693, by norm_num⟩
  · exact ⟨1, 700, by norm_num⟩
  · exact ⟨2, 700, by norm_num⟩
  · exact ⟨3, 700, by norm_num⟩
  · exact ⟨1, 703, by norm_num⟩
  · exact ⟨2, 703, by norm_num⟩
  · exact ⟨1, 705, by norm_num⟩
  · exact ⟨2, 705, by norm_num⟩
  · exact ⟨1, 707, by norm_num⟩
  · exact ⟨2, 707, by norm_num⟩
  · exact ⟨3, 707, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨1, 710, by norm_num⟩
  · exact ⟨2, 710, by norm_num⟩
  · exact ⟨1, 712, by norm_num⟩
  · exact ⟨2, 712, by norm_num⟩
  · exact ⟨3, 712, by norm_num⟩
  · exact ⟨6, 710, by norm_num⟩
  · exact ⟨1, 716, by norm_num⟩
  · exact ⟨2, 716, by norm_num⟩
  · exact ⟨3, 716, by norm_num⟩
  · exact ⟨10, 710, by norm_num⟩
  · exact ⟨5, 716, by norm_num⟩
  · exact ⟨1, 721, by norm_num⟩
  · exact ⟨2, 721, by norm_num⟩
  · exact ⟨1, 723, by norm_num⟩
  · exact ⟨2, 723, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨3, 723, by norm_num⟩
  · exact ⟨1, 726, by norm_num⟩
  · exact ⟨1, 727, by norm_num⟩
  · exact ⟨2, 727, by norm_num⟩
  · exact ⟨3, 727, by norm_num⟩
  · exact ⟨5, 726, by norm_num⟩
  · exact ⟨5, 727, by norm_num⟩
  · exact ⟨6, 727, by norm_num⟩
  · exact ⟨7, 727, by norm_num⟩
  · exact ⟨12, 723, by norm_num⟩
  · exact ⟨10, 726, by norm_num⟩
  · exact ⟨10, 727, by norm_num⟩
  · exact ⟨1, 737, by norm_num⟩
  · exact ⟨2, 737, by norm_num⟩
  · exact ⟨3, 737, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨1, 740, by norm_num⟩
  · exact ⟨1, 741, by norm_num⟩
  · exact ⟨2, 741, by norm_num⟩
  · exact ⟨3, 741, by norm_num⟩
  · exact ⟨5, 740, by norm_num⟩
  · exact ⟨5, 741, by norm_num⟩
  · exact ⟨6, 741, by norm_num⟩
  · exact ⟨1, 747, by norm_num⟩
  · exact ⟨2, 747, by norm_num⟩
  · exact ⟨3, 747, by norm_num⟩
  · exact ⟨10, 741, by norm_num⟩
  · exact ⟨1, 751, by norm_num⟩
  · exact ⟨1, 752, by norm_num⟩
  · exact ⟨1, 753, by norm_num⟩
  · exact ⟨2, 753, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨3, 753, by norm_num⟩
  · exact ⟨5, 752, by norm_num⟩
  · exact ⟨5, 753, by norm_num⟩
  · exact ⟨1, 758, by norm_num⟩
  · exact ⟨2, 758, by norm_num⟩
  · exact ⟨1, 760, by norm_num⟩
  · exact ⟨1, 761, by norm_num⟩
  · exact ⟨2, 761, by norm_num⟩
  · exact ⟨3, 761, by norm_num⟩
  · exact ⟨5, 760, by norm_num⟩
  · exact ⟨1, 765, by norm_num⟩
  · exact ⟨1, 766, by norm_num⟩
  · exact ⟨1, 767, by norm_num⟩
  · exact ⟨2, 767, by norm_num⟩
  · exact ⟨3, 767, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨1, 770, by norm_num⟩
  · exact ⟨2, 770, by norm_num⟩
  · exact ⟨3, 770, by norm_num⟩
  · exact ⟨1, 773, by norm_num⟩
  · exact ⟨2, 773, by norm_num⟩
  · exact ⟨1, 775, by norm_num⟩
  · exact ⟨1, 776, by norm_num⟩
  · exact ⟨1, 777, by norm_num⟩
  · exact ⟨2, 777, by norm_num⟩
  · exact ⟨3, 777, by norm_num⟩
  · exact ⟨5, 776, by norm_num⟩
  · exact ⟨5, 777, by norm_num⟩
  · exact ⟨6, 777, by norm_num⟩
  · exact ⟨7, 777, by norm_num⟩
  · exact ⟨10, 775, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨10, 776, by norm_num⟩
  · exact ⟨10, 777, by norm_num⟩
  · exact ⟨1, 787, by norm_num⟩
  · exact ⟨1, 788, by norm_num⟩
  · exact ⟨2, 788, by norm_num⟩
  · exact ⟨3, 788, by norm_num⟩
  · exact ⟨5, 787, by norm_num⟩
  · exact ⟨5, 788, by norm_num⟩
  · exact ⟨1, 793, by norm_num⟩
  · exact ⟨2, 793, by norm_num⟩
  · exact ⟨3, 793, by norm_num⟩
  · exact ⟨10, 787, by norm_num⟩
  · exact ⟨1, 797, by norm_num⟩
  · exact ⟨1, 798, by norm_num⟩
  · exact ⟨2, 798, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu
