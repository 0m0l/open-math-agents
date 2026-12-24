import OMAReductions.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a152522.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 465) : Row i := by
  interval_cases i
  · exact ⟨1, 449, by norm_num⟩
  · exact ⟨0, 451, by norm_num⟩
  · exact ⟨1, 451, by norm_num⟩
  · exact ⟨2, 451, by norm_num⟩
  · exact ⟨0, 454, by norm_num⟩
  · exact ⟨1, 454, by norm_num⟩
  · exact ⟨0, 456, by norm_num⟩
  · exact ⟨1, 456, by norm_num⟩
  · exact ⟨0, 458, by norm_num⟩
  · exact ⟨1, 458, by norm_num⟩
  · exact ⟨2, 458, by norm_num⟩
  · exact ⟨3, 458, by norm_num⟩
  · exact ⟨0, 462, by norm_num⟩
  · exact ⟨1, 462, by norm_num⟩
  · exact ⟨0, 464, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases466 (i : ℕ) (lo : 466 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact ⟨1, 464, by norm_num⟩
  · exact ⟨0, 466, by norm_num⟩
  · exact ⟨1, 466, by norm_num⟩
  · exact ⟨2, 466, by norm_num⟩
  · exact ⟨0, 469, by norm_num⟩
  · exact ⟨1, 469, by norm_num⟩
  · exact ⟨2, 469, by norm_num⟩
  · exact ⟨0, 472, by norm_num⟩
  · exact ⟨0, 473, by norm_num⟩
  · exact ⟨1, 473, by norm_num⟩
  · exact ⟨2, 473, by norm_num⟩
  · exact ⟨0, 476, by norm_num⟩
  · exact ⟨1, 476, by norm_num⟩
  · exact ⟨2, 476, by norm_num⟩
  · exact ⟨0, 479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 495) : Row i := by
  interval_cases i
  · exact ⟨1, 479, by norm_num⟩
  · exact ⟨2, 479, by norm_num⟩
  · exact ⟨0, 482, by norm_num⟩
  · exact ⟨0, 483, by norm_num⟩
  · exact ⟨0, 484, by norm_num⟩
  · exact ⟨1, 484, by norm_num⟩
  · exact ⟨2, 484, by norm_num⟩
  · exact ⟨0, 487, by norm_num⟩
  · exact ⟨1, 487, by norm_num⟩
  · exact ⟨0, 489, by norm_num⟩
  · exact ⟨1, 489, by norm_num⟩
  · exact ⟨2, 489, by norm_num⟩
  · exact ⟨0, 492, by norm_num⟩
  · exact ⟨0, 493, by norm_num⟩
  · exact ⟨0, 494, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases496 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  · exact ⟨1, 494, by norm_num⟩
  · exact ⟨2, 494, by norm_num⟩
  · exact ⟨3, 494, by norm_num⟩
  · exact ⟨4, 494, by norm_num⟩
  · exact ⟨0, 499, by norm_num⟩
  · exact ⟨1, 499, by norm_num⟩
  · exact ⟨0, 501, by norm_num⟩
  · exact ⟨1, 501, by norm_num⟩
  · exact ⟨0, 503, by norm_num⟩
  · exact ⟨1, 503, by norm_num⟩
  · exact ⟨2, 503, by norm_num⟩
  · exact ⟨0, 506, by norm_num⟩
  · exact ⟨1, 506, by norm_num⟩
  · exact ⟨2, 506, by norm_num⟩
  · exact ⟨3, 506, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 525) : Row i := by
  interval_cases i
  · exact ⟨4, 506, by norm_num⟩
  · exact ⟨8, 503, by norm_num⟩
  · exact ⟨6, 506, by norm_num⟩
  · exact ⟨0, 513, by norm_num⟩
  · exact ⟨0, 514, by norm_num⟩
  · exact ⟨1, 514, by norm_num⟩
  · exact ⟨2, 514, by norm_num⟩
  · exact ⟨3, 514, by norm_num⟩
  · exact ⟨4, 514, by norm_num⟩
  · exact ⟨0, 519, by norm_num⟩
  · exact ⟨1, 519, by norm_num⟩
  · exact ⟨2, 519, by norm_num⟩
  · exact ⟨0, 522, by norm_num⟩
  · exact ⟨1, 522, by norm_num⟩
  · exact ⟨2, 522, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases526 (i : ℕ) (lo : 526 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  · exact ⟨3, 522, by norm_num⟩
  · exact ⟨4, 522, by norm_num⟩
  · exact ⟨0, 527, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩
  · exact ⟨2, 527, by norm_num⟩
  · exact ⟨3, 527, by norm_num⟩
  · exact ⟨0, 531, by norm_num⟩
  · exact ⟨1, 531, by norm_num⟩
  · exact ⟨0, 533, by norm_num⟩
  · exact ⟨0, 534, by norm_num⟩
  · exact ⟨1, 534, by norm_num⟩
  · exact ⟨0, 536, by norm_num⟩
  · exact ⟨1, 536, by norm_num⟩
  · exact ⟨2, 536, by norm_num⟩
  · exact ⟨3, 536, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 555) : Row i := by
  interval_cases i
  · exact ⟨4, 536, by norm_num⟩
  · exact ⟨0, 541, by norm_num⟩
  · exact ⟨0, 542, by norm_num⟩
  · exact ⟨1, 542, by norm_num⟩
  · exact ⟨2, 542, by norm_num⟩
  · exact ⟨3, 542, by norm_num⟩
  · exact ⟨4, 542, by norm_num⟩
  · exact ⟨6, 541, by norm_num⟩
  · exact ⟨6, 542, by norm_num⟩
  · exact ⟨0, 549, by norm_num⟩
  · exact ⟨1, 549, by norm_num⟩
  · exact ⟨2, 549, by norm_num⟩
  · exact ⟨3, 549, by norm_num⟩
  · exact ⟨0, 553, by norm_num⟩
  · exact ⟨0, 554, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases556 (i : ℕ) (lo : 556 ≤ i) (hi : i ≤ 570) : Row i := by
  interval_cases i
  · exact ⟨1, 554, by norm_num⟩
  · exact ⟨2, 554, by norm_num⟩
  · exact ⟨0, 557, by norm_num⟩
  · exact ⟨1, 557, by norm_num⟩
  · exact ⟨0, 559, by norm_num⟩
  · exact ⟨1, 559, by norm_num⟩
  · exact ⟨0, 561, by norm_num⟩
  · exact ⟨1, 561, by norm_num⟩
  · exact ⟨2, 561, by norm_num⟩
  · exact ⟨0, 564, by norm_num⟩
  · exact ⟨1, 564, by norm_num⟩
  · exact ⟨2, 564, by norm_num⟩
  · exact ⟨0, 567, by norm_num⟩
  · exact ⟨0, 568, by norm_num⟩
  · exact ⟨1, 568, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 585) : Row i := by
  interval_cases i
  · exact ⟨2, 568, by norm_num⟩
  · exact ⟨3, 568, by norm_num⟩
  · exact ⟨4, 568, by norm_num⟩
  · exact ⟨6, 567, by norm_num⟩
  · exact ⟨0, 574, by norm_num⟩
  · exact ⟨1, 574, by norm_num⟩
  · exact ⟨0, 576, by norm_num⟩
  · exact ⟨0, 577, by norm_num⟩
  · exact ⟨1, 577, by norm_num⟩
  · exact ⟨2, 577, by norm_num⟩
  · exact ⟨3, 577, by norm_num⟩
  · exact ⟨0, 581, by norm_num⟩
  · exact ⟨1, 581, by norm_num⟩
  · exact ⟨2, 581, by norm_num⟩
  · exact ⟨3, 581, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases586 (i : ℕ) (lo : 586 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  · exact ⟨4, 581, by norm_num⟩
  · exact ⟨9, 577, by norm_num⟩
  · exact ⟨0, 587, by norm_num⟩
  · exact ⟨0, 588, by norm_num⟩
  · exact ⟨0, 589, by norm_num⟩
  · exact ⟨1, 589, by norm_num⟩
  · exact ⟨2, 589, by norm_num⟩
  · exact ⟨0, 592, by norm_num⟩
  · exact ⟨1, 592, by norm_num⟩
  · exact ⟨2, 592, by norm_num⟩
  · exact ⟨3, 592, by norm_num⟩
  · exact ⟨0, 596, by norm_num⟩
  · exact ⟨1, 596, by norm_num⟩
  · exact ⟨0, 598, by norm_num⟩
  · exact ⟨1, 598, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 615) : Row i := by
  interval_cases i
  · exact ⟨2, 598, by norm_num⟩
  · exact ⟨3, 598, by norm_num⟩
  · exact ⟨0, 602, by norm_num⟩
  · exact ⟨0, 603, by norm_num⟩
  · exact ⟨1, 603, by norm_num⟩
  · exact ⟨2, 603, by norm_num⟩
  · exact ⟨3, 603, by norm_num⟩
  · exact ⟨4, 603, by norm_num⟩
  · exact ⟨6, 602, by norm_num⟩
  · exact ⟨0, 609, by norm_num⟩
  · exact ⟨1, 609, by norm_num⟩
  · exact ⟨0, 611, by norm_num⟩
  · exact ⟨0, 612, by norm_num⟩
  · exact ⟨1, 612, by norm_num⟩
  · exact ⟨2, 612, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases616 (i : ℕ) (lo : 616 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨3, 612, by norm_num⟩
  · exact ⟨0, 616, by norm_num⟩
  · exact ⟨1, 616, by norm_num⟩
  · exact ⟨2, 616, by norm_num⟩
  · exact ⟨0, 619, by norm_num⟩
  · exact ⟨1, 619, by norm_num⟩
  · exact ⟨2, 619, by norm_num⟩
  · exact ⟨3, 619, by norm_num⟩
  · exact ⟨4, 619, by norm_num⟩
  · exact ⟨8, 616, by norm_num⟩
  · exact ⟨6, 619, by norm_num⟩
  · exact ⟨0, 626, by norm_num⟩
  · exact ⟨0, 627, by norm_num⟩
  · exact ⟨1, 627, by norm_num⟩
  · exact ⟨0, 629, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 645) : Row i := by
  interval_cases i
  · exact ⟨1, 629, by norm_num⟩
  · exact ⟨2, 629, by norm_num⟩
  · exact ⟨0, 632, by norm_num⟩
  · exact ⟨0, 633, by norm_num⟩
  · exact ⟨1, 633, by norm_num⟩
  · exact ⟨2, 633, by norm_num⟩
  · exact ⟨0, 636, by norm_num⟩
  · exact ⟨1, 636, by norm_num⟩
  · exact ⟨0, 638, by norm_num⟩
  · exact ⟨1, 638, by norm_num⟩
  · exact ⟨2, 638, by norm_num⟩
  · exact ⟨0, 641, by norm_num⟩
  · exact ⟨1, 641, by norm_num⟩
  · exact ⟨0, 643, by norm_num⟩
  · exact ⟨1, 643, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases646 (i : ℕ) (lo : 646 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨2, 643, by norm_num⟩
  · exact ⟨0, 646, by norm_num⟩
  · exact ⟨1, 646, by norm_num⟩
  · exact ⟨2, 646, by norm_num⟩
  · exact ⟨3, 646, by norm_num⟩
  · exact ⟨4, 646, by norm_num⟩
  · exact ⟨0, 651, by norm_num⟩
  · exact ⟨0, 652, by norm_num⟩
  · exact ⟨0, 653, by norm_num⟩
  · exact ⟨0, 654, by norm_num⟩
  · exact ⟨1, 654, by norm_num⟩
  · exact ⟨2, 654, by norm_num⟩
  · exact ⟨0, 657, by norm_num⟩
  · exact ⟨1, 657, by norm_num⟩
  · exact ⟨2, 657, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 675) : Row i := by
  interval_cases i
  · exact ⟨3, 657, by norm_num⟩
  · exact ⟨4, 657, by norm_num⟩
  · exact ⟨8, 654, by norm_num⟩
  · exact ⟨6, 657, by norm_num⟩
  · exact ⟨0, 664, by norm_num⟩
  · exact ⟨1, 664, by norm_num⟩
  · exact ⟨0, 666, by norm_num⟩
  · exact ⟨0, 667, by norm_num⟩
  · exact ⟨0, 668, by norm_num⟩
  · exact ⟨0, 669, by norm_num⟩
  · exact ⟨1, 669, by norm_num⟩
  · exact ⟨2, 669, by norm_num⟩
  · exact ⟨3, 669, by norm_num⟩
  · exact ⟨4, 669, by norm_num⟩
  · exact ⟨0, 674, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases676 (i : ℕ) (lo : 676 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨1, 674, by norm_num⟩
  · exact ⟨2, 674, by norm_num⟩
  · exact ⟨3, 674, by norm_num⟩
  · exact ⟨0, 678, by norm_num⟩
  · exact ⟨0, 679, by norm_num⟩
  · exact ⟨1, 679, by norm_num⟩
  · exact ⟨0, 681, by norm_num⟩
  · exact ⟨1, 681, by norm_num⟩
  · exact ⟨2, 681, by norm_num⟩
  · exact ⟨3, 681, by norm_num⟩
  · exact ⟨4, 681, by norm_num⟩
  · exact ⟨7, 679, by norm_num⟩
  · exact ⟨0, 687, by norm_num⟩
  · exact ⟨0, 688, by norm_num⟩
  · exact ⟨0, 689, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 705) : Row i := by
  interval_cases i
  · exact ⟨1, 689, by norm_num⟩
  · exact ⟨2, 689, by norm_num⟩
  · exact ⟨0, 692, by norm_num⟩
  · exact ⟨1, 692, by norm_num⟩
  · exact ⟨2, 692, by norm_num⟩
  · exact ⟨3, 692, by norm_num⟩
  · exact ⟨4, 692, by norm_num⟩
  · exact ⟨8, 689, by norm_num⟩
  · exact ⟨6, 692, by norm_num⟩
  · exact ⟨7, 692, by norm_num⟩
  · exact ⟨8, 692, by norm_num⟩
  · exact ⟨0, 701, by norm_num⟩
  · exact ⟨0, 702, by norm_num⟩
  · exact ⟨1, 702, by norm_num⟩
  · exact ⟨0, 704, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases706 (i : ℕ) (lo : 706 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨1, 704, by norm_num⟩
  · exact ⟨0, 706, by norm_num⟩
  · exact ⟨1, 706, by norm_num⟩
  · exact ⟨0, 708, by norm_num⟩
  · exact ⟨0, 709, by norm_num⟩
  · exact ⟨1, 709, by norm_num⟩
  · exact ⟨0, 711, by norm_num⟩
  · exact ⟨1, 711, by norm_num⟩
  · exact ⟨0, 713, by norm_num⟩
  · exact ⟨0, 714, by norm_num⟩
  · exact ⟨1, 714, by norm_num⟩
  · exact ⟨2, 714, by norm_num⟩
  · exact ⟨3, 714, by norm_num⟩
  · exact ⟨4, 714, by norm_num⟩
  · exact ⟨6, 713, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 735) : Row i := by
  interval_cases i
  · exact ⟨6, 714, by norm_num⟩
  · exact ⟨7, 714, by norm_num⟩
  · exact ⟨0, 722, by norm_num⟩
  · exact ⟨1, 722, by norm_num⟩
  · exact ⟨0, 724, by norm_num⟩
  · exact ⟨1, 724, by norm_num⟩
  · exact ⟨2, 724, by norm_num⟩
  · exact ⟨3, 724, by norm_num⟩
  · exact ⟨0, 728, by norm_num⟩
  · exact ⟨1, 728, by norm_num⟩
  · exact ⟨2, 728, by norm_num⟩
  · exact ⟨0, 731, by norm_num⟩
  · exact ⟨0, 732, by norm_num⟩
  · exact ⟨1, 732, by norm_num⟩
  · exact ⟨0, 734, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases736 (i : ℕ) (lo : 736 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨1, 734, by norm_num⟩
  · exact ⟨0, 736, by norm_num⟩
  · exact ⟨1, 736, by norm_num⟩
  · exact ⟨2, 736, by norm_num⟩
  · exact ⟨3, 736, by norm_num⟩
  · exact ⟨4, 736, by norm_num⟩
  · exact ⟨0, 741, by norm_num⟩
  · exact ⟨0, 742, by norm_num⟩
  · exact ⟨0, 743, by norm_num⟩
  · exact ⟨1, 743, by norm_num⟩
  · exact ⟨2, 743, by norm_num⟩
  · exact ⟨0, 746, by norm_num⟩
  · exact ⟨1, 746, by norm_num⟩
  · exact ⟨0, 748, by norm_num⟩
  · exact ⟨1, 748, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  exact allCases n (by omega) hu
