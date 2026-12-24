import OMAReductions.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- A twin-prime pair and a further prime.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a + b = i ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 658) : Row i := by
  interval_cases i
  · exact ⟨1, 650, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 652, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 652, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 654, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 654, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 656, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 656, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 656, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases659 (i : ℕ) (lo : 659 ≤ i) (hi : i ≤ 666) : Row i := by
  interval_cases i
  · exact ⟨9, 650, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 660, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 660, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 660, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 654, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 660, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 656, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 666, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases667 (i : ℕ) (lo : 667 ≤ i) (hi : i ≤ 674) : Row i := by
  interval_cases i
  · exact ⟨1, 666, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 666, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 669, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 670, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 670, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 670, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 669, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 674, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases675 (i : ℕ) (lo : 675 ≤ i) (hi : i ≤ 682) : Row i := by
  interval_cases i
  · exact ⟨0, 675, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 675, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 675, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 674, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 675, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 674, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 681, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 682, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases683 (i : ℕ) (lo : 683 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨1, 682, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 684, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 684, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 684, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 687, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 687, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 687, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 684, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 698) : Row i := by
  interval_cases i
  · exact ⟨0, 691, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 692, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 692, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 692, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 695, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 695, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 695, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 692, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases699 (i : ℕ) (lo : 699 ≤ i) (hi : i ≤ 706) : Row i := by
  interval_cases i
  · exact ⟨0, 699, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 699, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 699, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 702, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 702, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 704, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 704, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 706, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases707 (i : ℕ) (lo : 707 ≤ i) (hi : i ≤ 714) : Row i := by
  interval_cases i
  · exact ⟨1, 706, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 706, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 709, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 709, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 711, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 711, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 711, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 692, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases715 (i : ℕ) (lo : 715 ≤ i) (hi : i ≤ 722) : Row i := by
  interval_cases i
  · exact ⟨0, 715, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 715, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 715, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 709, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 715, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 720, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 720, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 722, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases723 (i : ℕ) (lo : 723 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  · exact ⟨1, 722, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 722, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 725, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 726, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 726, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 726, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 725, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 726, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 738) : Row i := by
  interval_cases i
  · exact ⟨6, 725, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 726, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 722, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 725, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 726, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 736, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 736, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 736, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases739 (i : ℕ) (lo : 739 ≤ i) (hi : i ≤ 746) : Row i := by
  interval_cases i
  · exact ⟨0, 739, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 740, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 740, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 740, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 739, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 740, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 739, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 746, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases747 (i : ℕ) (lo : 747 ≤ i) (hi : i ≤ 754) : Row i := by
  interval_cases i
  · exact ⟨1, 746, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 746, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 740, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 750, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 751, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 752, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 752, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 752, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases755 (i : ℕ) (lo : 755 ≤ i) (hi : i ≤ 762) : Row i := by
  interval_cases i
  · exact ⟨4, 751, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 752, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 757, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 757, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 759, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 760, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 760, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 760, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases763 (i : ℕ) (lo : 763 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨4, 759, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 764, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 765, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 766, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 766, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 766, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 769, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 769, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 778) : Row i := by
  interval_cases i
  · exact ⟨2, 769, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 772, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 772, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 774, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 775, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 776, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 776, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 776, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases779 (i : ℕ) (lo : 779 ≤ i) (hi : i ≤ 786) : Row i := by
  interval_cases i
  · exact ⟨4, 775, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 776, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 775, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 776, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 774, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 775, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 776, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 786, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases787 (i : ℕ) (lo : 787 ≤ i) (hi : i ≤ 794) : Row i := by
  interval_cases i
  · exact ⟨0, 787, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 787, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 787, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 786, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 787, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 792, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 792, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 792, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases795 (i : ℕ) (lo : 795 ≤ i) (hi : i ≤ 802) : Row i := by
  interval_cases i
  · exact ⟨9, 786, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 796, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 797, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 797, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 799, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 799, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 801, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 801, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases803 (i : ℕ) (lo : 803 ≤ i) (hi : i ≤ 810) : Row i := by
  interval_cases i
  · exact ⟨2, 801, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 804, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 804, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 804, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 801, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 804, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 809, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 809, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases811 (i : ℕ) (lo : 811 ≤ i) (hi : i ≤ 818) : Row i := by
  interval_cases i
  · exact ⟨2, 809, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 801, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 809, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 797, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 809, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 816, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 817, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 817, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases819 (i : ℕ) (lo : 819 ≤ i) (hi : i ≤ 826) : Row i := by
  interval_cases i
  · exact ⟨2, 817, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 816, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 821, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 821, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 821, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 824, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 825, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 825, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases827 (i : ℕ) (lo : 827 ≤ i) (hi : i ≤ 834) : Row i := by
  interval_cases i
  · exact ⟨0, 827, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 827, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 827, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 830, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 831, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 832, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 832, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 834, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases835 (i : ℕ) (lo : 835 ≤ i) (hi : i ≤ 842) : Row i := by
  interval_cases i
  · exact ⟨1, 834, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 836, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 836, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 836, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 830, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 836, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 832, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 842, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases843 (i : ℕ) (lo : 843 ≤ i) (hi : i ≤ 850) : Row i := by
  interval_cases i
  · exact ⟨1, 842, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 842, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 845, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 845, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 845, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 842, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 849, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 850, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases851 (i : ℕ) (lo : 851 ≤ i) (hi : i ≤ 858) : Row i := by
  interval_cases i
  · exact ⟨0, 851, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 852, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 852, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 852, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 851, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 852, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 851, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 852, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases859 (i : ℕ) (lo : 859 ≤ i) (hi : i ≤ 866) : Row i := by
  interval_cases i
  · exact ⟨9, 850, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 860, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 860, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 862, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 862, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 862, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 865, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 865, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases867 (i : ℕ) (lo : 867 ≤ i) (hi : i ≤ 874) : Row i := by
  interval_cases i
  · exact ⟨0, 867, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 867, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 867, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 870, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 871, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 871, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 871, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 870, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases875 (i : ℕ) (lo : 875 ≤ i) (hi : i ≤ 882) : Row i := by
  interval_cases i
  · exact ⟨4, 871, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 870, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 871, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 867, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 879, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 879, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 879, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 871, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases883 (i : ℕ) (lo : 883 ≤ i) (hi : i ≤ 890) : Row i := by
  interval_cases i
  · exact ⟨4, 879, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 867, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 879, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 886, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 886, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 886, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 867, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 890, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases891 (i : ℕ) (lo : 891 ≤ i) (hi : i ≤ 898) : Row i := by
  interval_cases i
  · exact ⟨1, 890, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 890, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 871, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 890, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 886, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 890, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 886, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 867, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases899 (i : ℕ) (lo : 899 ≤ i) (hi : i ≤ 906) : Row i := by
  interval_cases i
  · exact ⟨9, 890, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 900, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 901, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 902, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 902, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 904, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 905, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 906, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases907 (i : ℕ) (lo : 907 ≤ i) (hi : i ≤ 914) : Row i := by
  interval_cases i
  · exact ⟨0, 907, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 907, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 907, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 906, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 907, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 912, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 912, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 912, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases915 (i : ℕ) (lo : 915 ≤ i) (hi : i ≤ 922) : Row i := by
  interval_cases i
  · exact ⟨9, 906, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 916, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 916, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 916, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 919, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 920, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 920, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 920, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases923 (i : ℕ) (lo : 923 ≤ i) (hi : i ≤ 930) : Row i := by
  interval_cases i
  · exact ⟨4, 919, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 920, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 925, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 926, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 927, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 927, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 929, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 929, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases931 (i : ℕ) (lo : 931 ≤ i) (hi : i ≤ 938) : Row i := by
  interval_cases i
  · exact ⟨2, 929, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 926, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 929, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 925, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 929, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 936, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 936, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 936, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases939 (i : ℕ) (lo : 939 ≤ i) (hi : i ≤ 946) : Row i := by
  interval_cases i
  · exact ⟨0, 939, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 940, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 941, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 942, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 942, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 942, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 941, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 946, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases947 (i : ℕ) (lo : 947 ≤ i) (hi : i ≤ 950) : Row i := by
  interval_cases i
  · exact ⟨0, 947, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 947, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 949, rfl, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 949, rfl, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 950) : Row i := by
  by_cases hb651 : i ≤ 658
  · exact cases651 i (by omega) hb651
  by_cases hb659 : i ≤ 666
  · exact cases659 i (by omega) hb659
  by_cases hb667 : i ≤ 674
  · exact cases667 i (by omega) hb667
  by_cases hb675 : i ≤ 682
  · exact cases675 i (by omega) hb675
  by_cases hb683 : i ≤ 690
  · exact cases683 i (by omega) hb683
  by_cases hb691 : i ≤ 698
  · exact cases691 i (by omega) hb691
  by_cases hb699 : i ≤ 706
  · exact cases699 i (by omega) hb699
  by_cases hb707 : i ≤ 714
  · exact cases707 i (by omega) hb707
  by_cases hb715 : i ≤ 722
  · exact cases715 i (by omega) hb715
  by_cases hb723 : i ≤ 730
  · exact cases723 i (by omega) hb723
  by_cases hb731 : i ≤ 738
  · exact cases731 i (by omega) hb731
  by_cases hb739 : i ≤ 746
  · exact cases739 i (by omega) hb739
  by_cases hb747 : i ≤ 754
  · exact cases747 i (by omega) hb747
  by_cases hb755 : i ≤ 762
  · exact cases755 i (by omega) hb755
  by_cases hb763 : i ≤ 770
  · exact cases763 i (by omega) hb763
  by_cases hb771 : i ≤ 778
  · exact cases771 i (by omega) hb771
  by_cases hb779 : i ≤ 786
  · exact cases779 i (by omega) hb779
  by_cases hb787 : i ≤ 794
  · exact cases787 i (by omega) hb787
  by_cases hb795 : i ≤ 802
  · exact cases795 i (by omega) hb795
  by_cases hb803 : i ≤ 810
  · exact cases803 i (by omega) hb803
  by_cases hb811 : i ≤ 818
  · exact cases811 i (by omega) hb811
  by_cases hb819 : i ≤ 826
  · exact cases819 i (by omega) hb819
  by_cases hb827 : i ≤ 834
  · exact cases827 i (by omega) hb827
  by_cases hb835 : i ≤ 842
  · exact cases835 i (by omega) hb835
  by_cases hb843 : i ≤ 850
  · exact cases843 i (by omega) hb843
  by_cases hb851 : i ≤ 858
  · exact cases851 i (by omega) hb851
  by_cases hb859 : i ≤ 866
  · exact cases859 i (by omega) hb859
  by_cases hb867 : i ≤ 874
  · exact cases867 i (by omega) hb867
  by_cases hb875 : i ≤ 882
  · exact cases875 i (by omega) hb875
  by_cases hb883 : i ≤ 890
  · exact cases883 i (by omega) hb883
  by_cases hb891 : i ≤ 898
  · exact cases891 i (by omega) hb891
  by_cases hb899 : i ≤ 906
  · exact cases899 i (by omega) hb899
  by_cases hb907 : i ≤ 914
  · exact cases907 i (by omega) hb907
  by_cases hb915 : i ≤ 922
  · exact cases915 i (by omega) hb915
  by_cases hb923 : i ≤ 930
  · exact cases923 i (by omega) hb923
  by_cases hb931 : i ≤ 938
  · exact cases931 i (by omega) hb931
  by_cases hb939 : i ≤ 946
  · exact cases939 i (by omega) hb939
  exact cases947 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact allCases n hl hh
