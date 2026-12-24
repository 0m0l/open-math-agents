import OMAReductions.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA103151.conjecture.R1.H2.R3.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ u v : ℕ, 2 * u + v + 1 = k ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨0, 500, by norm_num⟩
  · exact ⟨3, 495, by norm_num⟩
  · exact ⟨1, 500, by norm_num⟩
  · exact ⟨0, 503, by norm_num⟩
  · exact ⟨2, 500, by norm_num⟩
  · exact ⟨1, 503, by norm_num⟩
  · exact ⟨0, 506, by norm_num⟩
  · exact ⟨2, 503, by norm_num⟩
  · exact ⟨0, 508, by norm_num⟩
  · exact ⟨3, 503, by norm_num⟩
  · exact ⟨0, 510, by norm_num⟩
  · exact ⟨0, 511, by norm_num⟩
  · exact ⟨1, 510, by norm_num⟩
  · exact ⟨0, 513, by norm_num⟩
  · exact ⟨2, 510, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨1, 513, by norm_num⟩
  · exact ⟨3, 510, by norm_num⟩
  · exact ⟨2, 513, by norm_num⟩
  · exact ⟨0, 518, by norm_num⟩
  · exact ⟨3, 513, by norm_num⟩
  · exact ⟨0, 520, by norm_num⟩
  · exact ⟨4, 513, by norm_num⟩
  · exact ⟨1, 520, by norm_num⟩
  · exact ⟨6, 511, by norm_num⟩
  · exact ⟨2, 520, by norm_num⟩
  · exact ⟨6, 513, by norm_num⟩
  · exact ⟨3, 520, by norm_num⟩
  · exact ⟨0, 527, by norm_num⟩
  · exact ⟨0, 528, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨0, 530, by norm_num⟩
  · exact ⟨0, 531, by norm_num⟩
  · exact ⟨1, 530, by norm_num⟩
  · exact ⟨1, 531, by norm_num⟩
  · exact ⟨2, 530, by norm_num⟩
  · exact ⟨2, 531, by norm_num⟩
  · exact ⟨0, 536, by norm_num⟩
  · exact ⟨3, 531, by norm_num⟩
  · exact ⟨0, 538, by norm_num⟩
  · exact ⟨4, 531, by norm_num⟩
  · exact ⟨1, 538, by norm_num⟩
  · exact ⟨7, 527, by norm_num⟩
  · exact ⟨0, 542, by norm_num⟩
  · exact ⟨0, 543, by norm_num⟩
  · exact ⟨1, 542, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨0, 545, by norm_num⟩
  · exact ⟨2, 542, by norm_num⟩
  · exact ⟨1, 545, by norm_num⟩
  · exact ⟨3, 542, by norm_num⟩
  · exact ⟨2, 545, by norm_num⟩
  · exact ⟨0, 550, by norm_num⟩
  · exact ⟨0, 551, by norm_num⟩
  · exact ⟨0, 552, by norm_num⟩
  · exact ⟨0, 553, by norm_num⟩
  · exact ⟨1, 552, by norm_num⟩
  · exact ⟨0, 555, by norm_num⟩
  · exact ⟨2, 552, by norm_num⟩
  · exact ⟨0, 557, by norm_num⟩
  · exact ⟨3, 552, by norm_num⟩
  · exact ⟨1, 557, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨0, 560, by norm_num⟩
  · exact ⟨2, 557, by norm_num⟩
  · exact ⟨0, 562, by norm_num⟩
  · exact ⟨3, 557, by norm_num⟩
  · exact ⟨1, 562, by norm_num⟩
  · exact ⟨0, 565, by norm_num⟩
  · exact ⟨2, 562, by norm_num⟩
  · exact ⟨1, 565, by norm_num⟩
  · exact ⟨3, 562, by norm_num⟩
  · exact ⟨2, 565, by norm_num⟩
  · exact ⟨4, 562, by norm_num⟩
  · exact ⟨3, 565, by norm_num⟩
  · exact ⟨0, 572, by norm_num⟩
  · exact ⟨4, 565, by norm_num⟩
  · exact ⟨1, 572, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨9, 557, by norm_num⟩
  · exact ⟨0, 576, by norm_num⟩
  · exact ⟨0, 577, by norm_num⟩
  · exact ⟨0, 578, by norm_num⟩
  · exact ⟨1, 577, by norm_num⟩
  · exact ⟨1, 578, by norm_num⟩
  · exact ⟨2, 577, by norm_num⟩
  · exact ⟨2, 578, by norm_num⟩
  · exact ⟨0, 583, by norm_num⟩
  · exact ⟨3, 578, by norm_num⟩
  · exact ⟨0, 585, by norm_num⟩
  · exact ⟨0, 586, by norm_num⟩
  · exact ⟨1, 585, by norm_num⟩
  · exact ⟨0, 588, by norm_num⟩
  · exact ⟨2, 585, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨0, 590, by norm_num⟩
  · exact ⟨0, 591, by norm_num⟩
  · exact ⟨1, 590, by norm_num⟩
  · exact ⟨0, 593, by norm_num⟩
  · exact ⟨2, 590, by norm_num⟩
  · exact ⟨0, 595, by norm_num⟩
  · exact ⟨3, 590, by norm_num⟩
  · exact ⟨0, 597, by norm_num⟩
  · exact ⟨4, 590, by norm_num⟩
  · exact ⟨1, 597, by norm_num⟩
  · exact ⟨6, 588, by norm_num⟩
  · exact ⟨0, 601, by norm_num⟩
  · exact ⟨0, 602, by norm_num⟩
  · exact ⟨1, 601, by norm_num⟩
  · exact ⟨1, 602, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨0, 605, by norm_num⟩
  · exact ⟨0, 606, by norm_num⟩
  · exact ⟨0, 607, by norm_num⟩
  · exact ⟨1, 606, by norm_num⟩
  · exact ⟨1, 607, by norm_num⟩
  · exact ⟨2, 606, by norm_num⟩
  · exact ⟨2, 607, by norm_num⟩
  · exact ⟨0, 612, by norm_num⟩
  · exact ⟨3, 607, by norm_num⟩
  · exact ⟨1, 612, by norm_num⟩
  · exact ⟨0, 615, by norm_num⟩
  · exact ⟨0, 616, by norm_num⟩
  · exact ⟨1, 615, by norm_num⟩
  · exact ⟨0, 618, by norm_num⟩
  · exact ⟨2, 615, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨1, 618, by norm_num⟩
  · exact ⟨0, 621, by norm_num⟩
  · exact ⟨0, 622, by norm_num⟩
  · exact ⟨0, 623, by norm_num⟩
  · exact ⟨1, 622, by norm_num⟩
  · exact ⟨1, 623, by norm_num⟩
  · exact ⟨2, 622, by norm_num⟩
  · exact ⟨2, 623, by norm_num⟩
  · exact ⟨0, 628, by norm_num⟩
  · exact ⟨3, 623, by norm_num⟩
  · exact ⟨1, 628, by norm_num⟩
  · exact ⟨4, 623, by norm_num⟩
  · exact ⟨0, 632, by norm_num⟩
  · exact ⟨6, 621, by norm_num⟩
  · exact ⟨1, 632, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨6, 623, by norm_num⟩
  · exact ⟨2, 632, by norm_num⟩
  · exact ⟨0, 637, by norm_num⟩
  · exact ⟨3, 632, by norm_num⟩
  · exact ⟨1, 637, by norm_num⟩
  · exact ⟨4, 632, by norm_num⟩
  · exact ⟨0, 641, by norm_num⟩
  · exact ⟨0, 642, by norm_num⟩
  · exact ⟨1, 641, by norm_num⟩
  · exact ⟨1, 642, by norm_num⟩
  · exact ⟨2, 641, by norm_num⟩
  · exact ⟨0, 646, by norm_num⟩
  · exact ⟨3, 641, by norm_num⟩
  · exact ⟨0, 648, by norm_num⟩
  · exact ⟨4, 641, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨1, 648, by norm_num⟩
  · exact ⟨0, 651, by norm_num⟩
  · exact ⟨2, 648, by norm_num⟩
  · exact ⟨0, 653, by norm_num⟩
  · exact ⟨3, 648, by norm_num⟩
  · exact ⟨0, 655, by norm_num⟩
  · exact ⟨4, 648, by norm_num⟩
  · exact ⟨0, 657, by norm_num⟩
  · exact ⟨6, 646, by norm_num⟩
  · exact ⟨1, 657, by norm_num⟩
  · exact ⟨6, 648, by norm_num⟩
  · exact ⟨0, 661, by norm_num⟩
  · exact ⟨7, 648, by norm_num⟩
  · exact ⟨1, 661, by norm_num⟩
  · exact ⟨8, 648, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨2, 661, by norm_num⟩
  · exact ⟨9, 648, by norm_num⟩
  · exact ⟨0, 667, by norm_num⟩
  · exact ⟨11, 646, by norm_num⟩
  · exact ⟨1, 667, by norm_num⟩
  · exact ⟨0, 670, by norm_num⟩
  · exact ⟨0, 671, by norm_num⟩
  · exact ⟨1, 670, by norm_num⟩
  · exact ⟨1, 671, by norm_num⟩
  · exact ⟨2, 670, by norm_num⟩
  · exact ⟨0, 675, by norm_num⟩
  · exact ⟨0, 676, by norm_num⟩
  · exact ⟨1, 675, by norm_num⟩
  · exact ⟨1, 676, by norm_num⟩
  · exact ⟨2, 675, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨2, 676, by norm_num⟩
  · exact ⟨3, 675, by norm_num⟩
  · exact ⟨0, 682, by norm_num⟩
  · exact ⟨0, 683, by norm_num⟩
  · exact ⟨1, 682, by norm_num⟩
  · exact ⟨0, 685, by norm_num⟩
  · exact ⟨2, 682, by norm_num⟩
  · exact ⟨1, 685, by norm_num⟩
  · exact ⟨0, 688, by norm_num⟩
  · exact ⟨2, 685, by norm_num⟩
  · exact ⟨1, 688, by norm_num⟩
  · exact ⟨3, 685, by norm_num⟩
  · exact ⟨0, 692, by norm_num⟩
  · exact ⟨0, 693, by norm_num⟩
  · exact ⟨1, 692, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨1, 693, by norm_num⟩
  · exact ⟨0, 696, by norm_num⟩
  · exact ⟨2, 693, by norm_num⟩
  · exact ⟨1, 696, by norm_num⟩
  · exact ⟨3, 693, by norm_num⟩
  · exact ⟨0, 700, by norm_num⟩
  · exact ⟨4, 693, by norm_num⟩
  · exact ⟨1, 700, by norm_num⟩
  · exact ⟨0, 703, by norm_num⟩
  · exact ⟨2, 700, by norm_num⟩
  · exact ⟨0, 705, by norm_num⟩
  · exact ⟨3, 700, by norm_num⟩
  · exact ⟨0, 707, by norm_num⟩
  · exact ⟨4, 700, by norm_num⟩
  · exact ⟨1, 707, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨0, 710, by norm_num⟩
  · exact ⟨2, 707, by norm_num⟩
  · exact ⟨0, 712, by norm_num⟩
  · exact ⟨3, 707, by norm_num⟩
  · exact ⟨1, 712, by norm_num⟩
  · exact ⟨4, 707, by norm_num⟩
  · exact ⟨0, 716, by norm_num⟩
  · exact ⟨6, 705, by norm_num⟩
  · exact ⟨1, 716, by norm_num⟩
  · exact ⟨6, 707, by norm_num⟩
  · exact ⟨2, 716, by norm_num⟩
  · exact ⟨0, 721, by norm_num⟩
  · exact ⟨3, 716, by norm_num⟩
  · exact ⟨0, 723, by norm_num⟩
  · exact ⟨4, 716, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨1, 723, by norm_num⟩
  · exact ⟨0, 726, by norm_num⟩
  · exact ⟨0, 727, by norm_num⟩
  · exact ⟨1, 726, by norm_num⟩
  · exact ⟨1, 727, by norm_num⟩
  · exact ⟨2, 726, by norm_num⟩
  · exact ⟨2, 727, by norm_num⟩
  · exact ⟨3, 726, by norm_num⟩
  · exact ⟨3, 727, by norm_num⟩
  · exact ⟨4, 726, by norm_num⟩
  · exact ⟨4, 727, by norm_num⟩
  · exact ⟨13, 710, by norm_num⟩
  · exact ⟨0, 737, by norm_num⟩
  · exact ⟨6, 726, by norm_num⟩
  · exact ⟨1, 737, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨0, 740, by norm_num⟩
  · exact ⟨0, 741, by norm_num⟩
  · exact ⟨1, 740, by norm_num⟩
  · exact ⟨1, 741, by norm_num⟩
  · exact ⟨2, 740, by norm_num⟩
  · exact ⟨2, 741, by norm_num⟩
  · exact ⟨3, 740, by norm_num⟩
  · exact ⟨0, 747, by norm_num⟩
  · exact ⟨4, 740, by norm_num⟩
  · exact ⟨1, 747, by norm_num⟩
  · exact ⟨17, 716, by norm_num⟩
  · exact ⟨0, 751, by norm_num⟩
  · exact ⟨0, 752, by norm_num⟩
  · exact ⟨0, 753, by norm_num⟩
  · exact ⟨1, 752, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨1, 753, by norm_num⟩
  · exact ⟨2, 752, by norm_num⟩
  · exact ⟨2, 753, by norm_num⟩
  · exact ⟨0, 758, by norm_num⟩
  · exact ⟨3, 753, by norm_num⟩
  · exact ⟨0, 760, by norm_num⟩
  · exact ⟨0, 761, by norm_num⟩
  · exact ⟨1, 760, by norm_num⟩
  · exact ⟨1, 761, by norm_num⟩
  · exact ⟨2, 760, by norm_num⟩
  · exact ⟨0, 765, by norm_num⟩
  · exact ⟨0, 766, by norm_num⟩
  · exact ⟨0, 767, by norm_num⟩
  · exact ⟨1, 766, by norm_num⟩
  · exact ⟨1, 767, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨0, 770, by norm_num⟩
  · exact ⟨2, 767, by norm_num⟩
  · exact ⟨1, 770, by norm_num⟩
  · exact ⟨0, 773, by norm_num⟩
  · exact ⟨2, 770, by norm_num⟩
  · exact ⟨0, 775, by norm_num⟩
  · exact ⟨0, 776, by norm_num⟩
  · exact ⟨0, 777, by norm_num⟩
  · exact ⟨1, 776, by norm_num⟩
  · exact ⟨1, 777, by norm_num⟩
  · exact ⟨2, 776, by norm_num⟩
  · exact ⟨2, 777, by norm_num⟩
  · exact ⟨3, 776, by norm_num⟩
  · exact ⟨3, 777, by norm_num⟩
  · exact ⟨4, 776, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨4, 777, by norm_num⟩
  · exact ⟨8, 770, by norm_num⟩
  · exact ⟨0, 787, by norm_num⟩
  · exact ⟨0, 788, by norm_num⟩
  · exact ⟨1, 787, by norm_num⟩
  · exact ⟨1, 788, by norm_num⟩
  · exact ⟨2, 787, by norm_num⟩
  · exact ⟨2, 788, by norm_num⟩
  · exact ⟨0, 793, by norm_num⟩
  · exact ⟨3, 788, by norm_num⟩
  · exact ⟨1, 793, by norm_num⟩
  · exact ⟨4, 788, by norm_num⟩
  · exact ⟨0, 797, by norm_num⟩
  · exact ⟨0, 798, by norm_num⟩
  · exact ⟨1, 797, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  exact allCases n (by omega) hu
