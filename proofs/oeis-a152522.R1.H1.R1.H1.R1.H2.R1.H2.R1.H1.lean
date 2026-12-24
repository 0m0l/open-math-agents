import OMAReductions.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a152522.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧ a + b + 1 = k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases452 (i : ℕ) (lo : 452 ≤ i) (hi : i ≤ 466) : Row i := by
  interval_cases i
  · exact ⟨2, 449, by norm_num⟩
  · exact ⟨1, 451, by norm_num⟩
  · exact ⟨2, 451, by norm_num⟩
  · exact ⟨3, 451, by norm_num⟩
  · exact ⟨1, 454, by norm_num⟩
  · exact ⟨2, 454, by norm_num⟩
  · exact ⟨1, 456, by norm_num⟩
  · exact ⟨2, 456, by norm_num⟩
  · exact ⟨1, 458, by norm_num⟩
  · exact ⟨2, 458, by norm_num⟩
  · exact ⟨3, 458, by norm_num⟩
  · exact ⟨6, 456, by norm_num⟩
  · exact ⟨1, 462, by norm_num⟩
  · exact ⟨2, 462, by norm_num⟩
  · exact ⟨1, 464, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases467 (i : ℕ) (lo : 467 ≤ i) (hi : i ≤ 481) : Row i := by
  interval_cases i
  · exact ⟨2, 464, by norm_num⟩
  · exact ⟨1, 466, by norm_num⟩
  · exact ⟨2, 466, by norm_num⟩
  · exact ⟨3, 466, by norm_num⟩
  · exact ⟨1, 469, by norm_num⟩
  · exact ⟨2, 469, by norm_num⟩
  · exact ⟨3, 469, by norm_num⟩
  · exact ⟨1, 472, by norm_num⟩
  · exact ⟨1, 473, by norm_num⟩
  · exact ⟨2, 473, by norm_num⟩
  · exact ⟨3, 473, by norm_num⟩
  · exact ⟨1, 476, by norm_num⟩
  · exact ⟨2, 476, by norm_num⟩
  · exact ⟨3, 476, by norm_num⟩
  · exact ⟨1, 479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases482 (i : ℕ) (lo : 482 ≤ i) (hi : i ≤ 496) : Row i := by
  interval_cases i
  · exact ⟨2, 479, by norm_num⟩
  · exact ⟨3, 479, by norm_num⟩
  · exact ⟨1, 482, by norm_num⟩
  · exact ⟨1, 483, by norm_num⟩
  · exact ⟨1, 484, by norm_num⟩
  · exact ⟨2, 484, by norm_num⟩
  · exact ⟨3, 484, by norm_num⟩
  · exact ⟨1, 487, by norm_num⟩
  · exact ⟨2, 487, by norm_num⟩
  · exact ⟨1, 489, by norm_num⟩
  · exact ⟨2, 489, by norm_num⟩
  · exact ⟨3, 489, by norm_num⟩
  · exact ⟨1, 492, by norm_num⟩
  · exact ⟨1, 493, by norm_num⟩
  · exact ⟨1, 494, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases497 (i : ℕ) (lo : 497 ≤ i) (hi : i ≤ 511) : Row i := by
  interval_cases i
  · exact ⟨2, 494, by norm_num⟩
  · exact ⟨3, 494, by norm_num⟩
  · exact ⟨5, 493, by norm_num⟩
  · exact ⟨5, 494, by norm_num⟩
  · exact ⟨1, 499, by norm_num⟩
  · exact ⟨2, 499, by norm_num⟩
  · exact ⟨1, 501, by norm_num⟩
  · exact ⟨2, 501, by norm_num⟩
  · exact ⟨1, 503, by norm_num⟩
  · exact ⟨2, 503, by norm_num⟩
  · exact ⟨3, 503, by norm_num⟩
  · exact ⟨1, 506, by norm_num⟩
  · exact ⟨2, 506, by norm_num⟩
  · exact ⟨3, 506, by norm_num⟩
  · exact ⟨7, 503, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases512 (i : ℕ) (lo : 512 ≤ i) (hi : i ≤ 526) : Row i := by
  interval_cases i
  · exact ⟨5, 506, by norm_num⟩
  · exact ⟨6, 506, by norm_num⟩
  · exact ⟨7, 506, by norm_num⟩
  · exact ⟨1, 513, by norm_num⟩
  · exact ⟨1, 514, by norm_num⟩
  · exact ⟨2, 514, by norm_num⟩
  · exact ⟨3, 514, by norm_num⟩
  · exact ⟨5, 513, by norm_num⟩
  · exact ⟨5, 514, by norm_num⟩
  · exact ⟨1, 519, by norm_num⟩
  · exact ⟨2, 519, by norm_num⟩
  · exact ⟨3, 519, by norm_num⟩
  · exact ⟨1, 522, by norm_num⟩
  · exact ⟨2, 522, by norm_num⟩
  · exact ⟨3, 522, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases527 (i : ℕ) (lo : 527 ≤ i) (hi : i ≤ 541) : Row i := by
  interval_cases i
  · exact ⟨7, 519, by norm_num⟩
  · exact ⟨5, 522, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩
  · exact ⟨2, 527, by norm_num⟩
  · exact ⟨3, 527, by norm_num⟩
  · exact ⟨12, 519, by norm_num⟩
  · exact ⟨1, 531, by norm_num⟩
  · exact ⟨2, 531, by norm_num⟩
  · exact ⟨1, 533, by norm_num⟩
  · exact ⟨1, 534, by norm_num⟩
  · exact ⟨2, 534, by norm_num⟩
  · exact ⟨1, 536, by norm_num⟩
  · exact ⟨2, 536, by norm_num⟩
  · exact ⟨3, 536, by norm_num⟩
  · exact ⟨6, 534, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases542 (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 556) : Row i := by
  interval_cases i
  · exact ⟨5, 536, by norm_num⟩
  · exact ⟨1, 541, by norm_num⟩
  · exact ⟨1, 542, by norm_num⟩
  · exact ⟨2, 542, by norm_num⟩
  · exact ⟨3, 542, by norm_num⟩
  · exact ⟨5, 541, by norm_num⟩
  · exact ⟨5, 542, by norm_num⟩
  · exact ⟨6, 542, by norm_num⟩
  · exact ⟨7, 542, by norm_num⟩
  · exact ⟨1, 549, by norm_num⟩
  · exact ⟨2, 549, by norm_num⟩
  · exact ⟨3, 549, by norm_num⟩
  · exact ⟨11, 542, by norm_num⟩
  · exact ⟨1, 553, by norm_num⟩
  · exact ⟨1, 554, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases557 (i : ℕ) (lo : 557 ≤ i) (hi : i ≤ 571) : Row i := by
  interval_cases i
  · exact ⟨2, 554, by norm_num⟩
  · exact ⟨3, 554, by norm_num⟩
  · exact ⟨1, 557, by norm_num⟩
  · exact ⟨2, 557, by norm_num⟩
  · exact ⟨1, 559, by norm_num⟩
  · exact ⟨2, 559, by norm_num⟩
  · exact ⟨1, 561, by norm_num⟩
  · exact ⟨2, 561, by norm_num⟩
  · exact ⟨3, 561, by norm_num⟩
  · exact ⟨1, 564, by norm_num⟩
  · exact ⟨2, 564, by norm_num⟩
  · exact ⟨3, 564, by norm_num⟩
  · exact ⟨1, 567, by norm_num⟩
  · exact ⟨1, 568, by norm_num⟩
  · exact ⟨2, 568, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases572 (i : ℕ) (lo : 572 ≤ i) (hi : i ≤ 586) : Row i := by
  interval_cases i
  · exact ⟨3, 568, by norm_num⟩
  · exact ⟨5, 567, by norm_num⟩
  · exact ⟨5, 568, by norm_num⟩
  · exact ⟨6, 568, by norm_num⟩
  · exact ⟨1, 574, by norm_num⟩
  · exact ⟨2, 574, by norm_num⟩
  · exact ⟨1, 576, by norm_num⟩
  · exact ⟨1, 577, by norm_num⟩
  · exact ⟨2, 577, by norm_num⟩
  · exact ⟨3, 577, by norm_num⟩
  · exact ⟨5, 576, by norm_num⟩
  · exact ⟨1, 581, by norm_num⟩
  · exact ⟨2, 581, by norm_num⟩
  · exact ⟨3, 581, by norm_num⟩
  · exact ⟨11, 574, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases587 (i : ℕ) (lo : 587 ≤ i) (hi : i ≤ 601) : Row i := by
  interval_cases i
  · exact ⟨5, 581, by norm_num⟩
  · exact ⟨6, 581, by norm_num⟩
  · exact ⟨1, 587, by norm_num⟩
  · exact ⟨1, 588, by norm_num⟩
  · exact ⟨1, 589, by norm_num⟩
  · exact ⟨2, 589, by norm_num⟩
  · exact ⟨3, 589, by norm_num⟩
  · exact ⟨1, 592, by norm_num⟩
  · exact ⟨2, 592, by norm_num⟩
  · exact ⟨3, 592, by norm_num⟩
  · exact ⟨7, 589, by norm_num⟩
  · exact ⟨1, 596, by norm_num⟩
  · exact ⟨2, 596, by norm_num⟩
  · exact ⟨1, 598, by norm_num⟩
  · exact ⟨2, 598, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases602 (i : ℕ) (lo : 602 ≤ i) (hi : i ≤ 616) : Row i := by
  interval_cases i
  · exact ⟨3, 598, by norm_num⟩
  · exact ⟨6, 596, by norm_num⟩
  · exact ⟨1, 602, by norm_num⟩
  · exact ⟨1, 603, by norm_num⟩
  · exact ⟨2, 603, by norm_num⟩
  · exact ⟨3, 603, by norm_num⟩
  · exact ⟨5, 602, by norm_num⟩
  · exact ⟨5, 603, by norm_num⟩
  · exact ⟨6, 603, by norm_num⟩
  · exact ⟨1, 609, by norm_num⟩
  · exact ⟨2, 609, by norm_num⟩
  · exact ⟨1, 611, by norm_num⟩
  · exact ⟨1, 612, by norm_num⟩
  · exact ⟨2, 612, by norm_num⟩
  · exact ⟨3, 612, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases617 (i : ℕ) (lo : 617 ≤ i) (hi : i ≤ 631) : Row i := by
  interval_cases i
  · exact ⟨5, 611, by norm_num⟩
  · exact ⟨1, 616, by norm_num⟩
  · exact ⟨2, 616, by norm_num⟩
  · exact ⟨3, 616, by norm_num⟩
  · exact ⟨1, 619, by norm_num⟩
  · exact ⟨2, 619, by norm_num⟩
  · exact ⟨3, 619, by norm_num⟩
  · exact ⟨7, 616, by norm_num⟩
  · exact ⟨5, 619, by norm_num⟩
  · exact ⟨6, 619, by norm_num⟩
  · exact ⟨7, 619, by norm_num⟩
  · exact ⟨1, 626, by norm_num⟩
  · exact ⟨1, 627, by norm_num⟩
  · exact ⟨2, 627, by norm_num⟩
  · exact ⟨1, 629, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases632 (i : ℕ) (lo : 632 ≤ i) (hi : i ≤ 646) : Row i := by
  interval_cases i
  · exact ⟨2, 629, by norm_num⟩
  · exact ⟨3, 629, by norm_num⟩
  · exact ⟨1, 632, by norm_num⟩
  · exact ⟨1, 633, by norm_num⟩
  · exact ⟨2, 633, by norm_num⟩
  · exact ⟨3, 633, by norm_num⟩
  · exact ⟨1, 636, by norm_num⟩
  · exact ⟨2, 636, by norm_num⟩
  · exact ⟨1, 638, by norm_num⟩
  · exact ⟨2, 638, by norm_num⟩
  · exact ⟨3, 638, by norm_num⟩
  · exact ⟨1, 641, by norm_num⟩
  · exact ⟨2, 641, by norm_num⟩
  · exact ⟨1, 643, by norm_num⟩
  · exact ⟨2, 643, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases647 (i : ℕ) (lo : 647 ≤ i) (hi : i ≤ 661) : Row i := by
  interval_cases i
  · exact ⟨3, 643, by norm_num⟩
  · exact ⟨1, 646, by norm_num⟩
  · exact ⟨2, 646, by norm_num⟩
  · exact ⟨3, 646, by norm_num⟩
  · exact ⟨7, 643, by norm_num⟩
  · exact ⟨5, 646, by norm_num⟩
  · exact ⟨1, 651, by norm_num⟩
  · exact ⟨1, 652, by norm_num⟩
  · exact ⟨1, 653, by norm_num⟩
  · exact ⟨1, 654, by norm_num⟩
  · exact ⟨2, 654, by norm_num⟩
  · exact ⟨3, 654, by norm_num⟩
  · exact ⟨1, 657, by norm_num⟩
  · exact ⟨2, 657, by norm_num⟩
  · exact ⟨3, 657, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases662 (i : ℕ) (lo : 662 ≤ i) (hi : i ≤ 676) : Row i := by
  interval_cases i
  · exact ⟨7, 654, by norm_num⟩
  · exact ⟨5, 657, by norm_num⟩
  · exact ⟨6, 657, by norm_num⟩
  · exact ⟨7, 657, by norm_num⟩
  · exact ⟨1, 664, by norm_num⟩
  · exact ⟨2, 664, by norm_num⟩
  · exact ⟨1, 666, by norm_num⟩
  · exact ⟨1, 667, by norm_num⟩
  · exact ⟨1, 668, by norm_num⟩
  · exact ⟨1, 669, by norm_num⟩
  · exact ⟨2, 669, by norm_num⟩
  · exact ⟨3, 669, by norm_num⟩
  · exact ⟨5, 668, by norm_num⟩
  · exact ⟨5, 669, by norm_num⟩
  · exact ⟨1, 674, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases677 (i : ℕ) (lo : 677 ≤ i) (hi : i ≤ 691) : Row i := by
  interval_cases i
  · exact ⟨2, 674, by norm_num⟩
  · exact ⟨3, 674, by norm_num⟩
  · exact ⟨10, 668, by norm_num⟩
  · exact ⟨1, 678, by norm_num⟩
  · exact ⟨1, 679, by norm_num⟩
  · exact ⟨2, 679, by norm_num⟩
  · exact ⟨1, 681, by norm_num⟩
  · exact ⟨2, 681, by norm_num⟩
  · exact ⟨3, 681, by norm_num⟩
  · exact ⟨6, 679, by norm_num⟩
  · exact ⟨5, 681, by norm_num⟩
  · exact ⟨6, 681, by norm_num⟩
  · exact ⟨1, 687, by norm_num⟩
  · exact ⟨1, 688, by norm_num⟩
  · exact ⟨1, 689, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases692 (i : ℕ) (lo : 692 ≤ i) (hi : i ≤ 706) : Row i := by
  interval_cases i
  · exact ⟨2, 689, by norm_num⟩
  · exact ⟨3, 689, by norm_num⟩
  · exact ⟨1, 692, by norm_num⟩
  · exact ⟨2, 692, by norm_num⟩
  · exact ⟨3, 692, by norm_num⟩
  · exact ⟨7, 689, by norm_num⟩
  · exact ⟨5, 692, by norm_num⟩
  · exact ⟨6, 692, by norm_num⟩
  · exact ⟨7, 692, by norm_num⟩
  · exact ⟨11, 689, by norm_num⟩
  · exact ⟨12, 689, by norm_num⟩
  · exact ⟨1, 701, by norm_num⟩
  · exact ⟨1, 702, by norm_num⟩
  · exact ⟨2, 702, by norm_num⟩
  · exact ⟨1, 704, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases707 (i : ℕ) (lo : 707 ≤ i) (hi : i ≤ 721) : Row i := by
  interval_cases i
  · exact ⟨2, 704, by norm_num⟩
  · exact ⟨1, 706, by norm_num⟩
  · exact ⟨2, 706, by norm_num⟩
  · exact ⟨1, 708, by norm_num⟩
  · exact ⟨1, 709, by norm_num⟩
  · exact ⟨2, 709, by norm_num⟩
  · exact ⟨1, 711, by norm_num⟩
  · exact ⟨2, 711, by norm_num⟩
  · exact ⟨1, 713, by norm_num⟩
  · exact ⟨1, 714, by norm_num⟩
  · exact ⟨2, 714, by norm_num⟩
  · exact ⟨3, 714, by norm_num⟩
  · exact ⟨5, 713, by norm_num⟩
  · exact ⟨5, 714, by norm_num⟩
  · exact ⟨6, 714, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases722 (i : ℕ) (lo : 722 ≤ i) (hi : i ≤ 736) : Row i := by
  interval_cases i
  · exact ⟨7, 714, by norm_num⟩
  · exact ⟨11, 711, by norm_num⟩
  · exact ⟨1, 722, by norm_num⟩
  · exact ⟨2, 722, by norm_num⟩
  · exact ⟨1, 724, by norm_num⟩
  · exact ⟨2, 724, by norm_num⟩
  · exact ⟨3, 724, by norm_num⟩
  · exact ⟨6, 722, by norm_num⟩
  · exact ⟨1, 728, by norm_num⟩
  · exact ⟨2, 728, by norm_num⟩
  · exact ⟨3, 728, by norm_num⟩
  · exact ⟨1, 731, by norm_num⟩
  · exact ⟨1, 732, by norm_num⟩
  · exact ⟨2, 732, by norm_num⟩
  · exact ⟨1, 734, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases737 (i : ℕ) (lo : 737 ≤ i) (hi : i ≤ 751) : Row i := by
  interval_cases i
  · exact ⟨2, 734, by norm_num⟩
  · exact ⟨1, 736, by norm_num⟩
  · exact ⟨2, 736, by norm_num⟩
  · exact ⟨3, 736, by norm_num⟩
  · exact ⟨6, 734, by norm_num⟩
  · exact ⟨5, 736, by norm_num⟩
  · exact ⟨1, 741, by norm_num⟩
  · exact ⟨1, 742, by norm_num⟩
  · exact ⟨1, 743, by norm_num⟩
  · exact ⟨2, 743, by norm_num⟩
  · exact ⟨3, 743, by norm_num⟩
  · exact ⟨1, 746, by norm_num⟩
  · exact ⟨2, 746, by norm_num⟩
  · exact ⟨1, 748, by norm_num⟩
  · exact ⟨2, 748, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 452 ≤ i) (hi : i ≤ 751) : Row i := by
  by_cases hb452 : i ≤ 466
  · exact cases452 i (by omega) hb452
  by_cases hb467 : i ≤ 481
  · exact cases467 i (by omega) hb467
  by_cases hb482 : i ≤ 496
  · exact cases482 i (by omega) hb482
  by_cases hb497 : i ≤ 511
  · exact cases497 i (by omega) hb497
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
  by_cases hb647 : i ≤ 661
  · exact cases647 i (by omega) hb647
  by_cases hb662 : i ≤ 676
  · exact cases662 i (by omega) hb662
  by_cases hb677 : i ≤ 691
  · exact cases677 i (by omega) hb677
  by_cases hb692 : i ≤ 706
  · exact cases692 i (by omega) hb692
  by_cases hb707 : i ≤ 721
  · exact cases707 i (by omega) hb707
  by_cases hb722 : i ≤ 736
  · exact cases722 i (by omega) hb722
  exact cases737 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
