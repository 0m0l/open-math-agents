import OMAReductions.R_oeis_a152522_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a152522.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧ a + b = k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 465) : Row i := by
  interval_cases i
  · exact ⟨3, 448, by norm_num⟩
  · exact ⟨1, 451, by norm_num⟩
  · exact ⟨1, 452, by norm_num⟩
  · exact ⟨1, 453, by norm_num⟩
  · exact ⟨2, 453, by norm_num⟩
  · exact ⟨1, 455, by norm_num⟩
  · exact ⟨2, 455, by norm_num⟩
  · exact ⟨3, 455, by norm_num⟩
  · exact ⟨1, 458, by norm_num⟩
  · exact ⟨2, 458, by norm_num⟩
  · exact ⟨3, 458, by norm_num⟩
  · exact ⟨1, 461, by norm_num⟩
  · exact ⟨2, 461, by norm_num⟩
  · exact ⟨3, 461, by norm_num⟩
  · exact ⟨7, 458, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases466 (i : ℕ) (lo : 466 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact ⟨1, 465, by norm_num⟩
  · exact ⟨1, 466, by norm_num⟩
  · exact ⟨1, 467, by norm_num⟩
  · exact ⟨2, 467, by norm_num⟩
  · exact ⟨3, 467, by norm_num⟩
  · exact ⟨5, 466, by norm_num⟩
  · exact ⟨5, 467, by norm_num⟩
  · exact ⟨1, 472, by norm_num⟩
  · exact ⟨2, 472, by norm_num⟩
  · exact ⟨3, 472, by norm_num⟩
  · exact ⟨1, 475, by norm_num⟩
  · exact ⟨1, 476, by norm_num⟩
  · exact ⟨2, 476, by norm_num⟩
  · exact ⟨3, 476, by norm_num⟩
  · exact ⟨5, 475, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 495) : Row i := by
  interval_cases i
  · exact ⟨5, 476, by norm_num⟩
  · exact ⟨1, 481, by norm_num⟩
  · exact ⟨2, 481, by norm_num⟩
  · exact ⟨3, 481, by norm_num⟩
  · exact ⟨10, 475, by norm_num⟩
  · exact ⟨5, 481, by norm_num⟩
  · exact ⟨1, 486, by norm_num⟩
  · exact ⟨2, 486, by norm_num⟩
  · exact ⟨3, 486, by norm_num⟩
  · exact ⟨18, 472, by norm_num⟩
  · exact ⟨5, 486, by norm_num⟩
  · exact ⟨6, 486, by norm_num⟩
  · exact ⟨1, 492, by norm_num⟩
  · exact ⟨2, 492, by norm_num⟩
  · exact ⟨3, 492, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases496 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  · exact ⟨1, 495, by norm_num⟩
  · exact ⟨2, 495, by norm_num⟩
  · exact ⟨3, 495, by norm_num⟩
  · exact ⟨7, 492, by norm_num⟩
  · exact ⟨5, 495, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 525) : Row i := by
  interval_cases i
  · exact ⟨1, 510, by norm_num⟩
  · exact ⟨1, 511, by norm_num⟩
  · exact ⟨2, 511, by norm_num⟩
  · exact ⟨1, 513, by norm_num⟩
  · exact ⟨2, 513, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases526 (i : ℕ) (lo : 526 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  · exact ⟨6, 520, by norm_num⟩
  · exact ⟨7, 520, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩
  · exact ⟨1, 528, by norm_num⟩
  · exact ⟨2, 528, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 555) : Row i := by
  interval_cases i
  · exact ⟨3, 538, by norm_num⟩
  · exact ⟨6, 536, by norm_num⟩
  · exact ⟨1, 542, by norm_num⟩
  · exact ⟨1, 543, by norm_num⟩
  · exact ⟨2, 543, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases556 (i : ℕ) (lo : 556 ≤ i) (hi : i ≤ 570) : Row i := by
  interval_cases i
  · exact ⟨1, 555, by norm_num⟩
  · exact ⟨2, 555, by norm_num⟩
  · exact ⟨1, 557, by norm_num⟩
  · exact ⟨2, 557, by norm_num⟩
  · exact ⟨3, 557, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 585) : Row i := by
  interval_cases i
  · exact ⟨6, 565, by norm_num⟩
  · exact ⟨7, 565, by norm_num⟩
  · exact ⟨1, 572, by norm_num⟩
  · exact ⟨2, 572, by norm_num⟩
  · exact ⟨3, 572, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases586 (i : ℕ) (lo : 586 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  · exact ⟨1, 585, by norm_num⟩
  · exact ⟨1, 586, by norm_num⟩
  · exact ⟨2, 586, by norm_num⟩
  · exact ⟨1, 588, by norm_num⟩
  · exact ⟨2, 588, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 615) : Row i := by
  interval_cases i
  · exact ⟨6, 595, by norm_num⟩
  · exact ⟨1, 601, by norm_num⟩
  · exact ⟨1, 602, by norm_num⟩
  · exact ⟨2, 602, by norm_num⟩
  · exact ⟨3, 602, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases616 (i : ℕ) (lo : 616 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨1, 615, by norm_num⟩
  · exact ⟨1, 616, by norm_num⟩
  · exact ⟨2, 616, by norm_num⟩
  · exact ⟨1, 618, by norm_num⟩
  · exact ⟨2, 618, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 645) : Row i := by
  interval_cases i
  · exact ⟨3, 628, by norm_num⟩
  · exact ⟨10, 622, by norm_num⟩
  · exact ⟨1, 632, by norm_num⟩
  · exact ⟨2, 632, by norm_num⟩
  · exact ⟨3, 632, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases646 (i : ℕ) (lo : 646 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨5, 641, by norm_num⟩
  · exact ⟨1, 646, by norm_num⟩
  · exact ⟨2, 646, by norm_num⟩
  · exact ⟨1, 648, by norm_num⟩
  · exact ⟨2, 648, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 675) : Row i := by
  interval_cases i
  · exact ⟨6, 655, by norm_num⟩
  · exact ⟨1, 661, by norm_num⟩
  · exact ⟨2, 661, by norm_num⟩
  · exact ⟨3, 661, by norm_num⟩
  · exact ⟨10, 655, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases676 (i : ℕ) (lo : 676 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨1, 675, by norm_num⟩
  · exact ⟨1, 676, by norm_num⟩
  · exact ⟨2, 676, by norm_num⟩
  · exact ⟨3, 676, by norm_num⟩
  · exact ⟨5, 675, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 705) : Row i := by
  interval_cases i
  · exact ⟨3, 688, by norm_num⟩
  · exact ⟨7, 685, by norm_num⟩
  · exact ⟨1, 692, by norm_num⟩
  · exact ⟨1, 693, by norm_num⟩
  · exact ⟨2, 693, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases706 (i : ℕ) (lo : 706 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨1, 705, by norm_num⟩
  · exact ⟨2, 705, by norm_num⟩
  · exact ⟨1, 707, by norm_num⟩
  · exact ⟨2, 707, by norm_num⟩
  · exact ⟨3, 707, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 735) : Row i := by
  interval_cases i
  · exact ⟨5, 716, by norm_num⟩
  · exact ⟨1, 721, by norm_num⟩
  · exact ⟨2, 721, by norm_num⟩
  · exact ⟨1, 723, by norm_num⟩
  · exact ⟨2, 723, by norm_num⟩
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases736 (i : ℕ) (lo : 736 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨10, 726, by norm_num⟩
  · exact ⟨10, 727, by norm_num⟩
  · exact ⟨1, 737, by norm_num⟩
  · exact ⟨2, 737, by norm_num⟩
  · exact ⟨3, 737, by norm_num⟩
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

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 750) : Row i := by
  by_cases hb451 : i ≤ 465
  · exact cases451 i (by omega) hb451
  by_cases hb466 : i ≤ 480
  · exact cases466 i (by omega) hb466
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
  exact cases736 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  exact allCases n (by omega) hu
