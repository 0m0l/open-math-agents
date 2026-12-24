import OMAReductions.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1

-- Squares are excluded by an explicit factorization. For the other inputs use a positive x.
private abbrev Row (i : ℕ) : Prop :=
  ¬ (2 < i ∧ IsSquare i) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (i*x^2-1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases701 (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 715) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨21, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases716 (i : ℕ) (lo : 716 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd ⟨by norm_num, 27, rfl⟩ h
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 745) : Row i := by
  interval_cases i
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨84, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases746 (i : ℕ) (lo : 746 ≤ i) (hi : i ≤ 760) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨54, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases761 (i : ℕ) (lo : 761 ≤ i) (hi : i ≤ 775) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun _ => ⟨31, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨27, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases776 (i : ℕ) (lo : 776 ≤ i) (hi : i ≤ 790) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd ⟨by norm_num, 28, rfl⟩ h
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases791 (i : ℕ) (lo : 791 ≤ i) (hi : i ≤ 805) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨54, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases806 (i : ℕ) (lo : 806 ≤ i) (hi : i ≤ 820) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases821 (i : ℕ) (lo : 821 ≤ i) (hi : i ≤ 835) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨168, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases836 (i : ℕ) (lo : 836 ≤ i) (hi : i ≤ 850) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd ⟨by norm_num, 29, rfl⟩ h
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases851 (i : ℕ) (lo : 851 ≤ i) (hi : i ≤ 865) : Row i := by
  interval_cases i
  · exact fun _ => ⟨22, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases866 (i : ℕ) (lo : 866 ≤ i) (hi : i ≤ 880) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases881 (i : ℕ) (lo : 881 ≤ i) (hi : i ≤ 895) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨66, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases896 (i : ℕ) (lo : 896 ≤ i) (hi : i ≤ 910) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd ⟨by norm_num, 30, rfl⟩ h
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases911 (i : ℕ) (lo : 911 ≤ i) (hi : i ≤ 925) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases926 (i : ℕ) (lo : 926 ≤ i) (hi : i ≤ 940) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨10, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨15, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases941 (i : ℕ) (lo : 941 ≤ i) (hi : i ≤ 955) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases956 (i : ℕ) (lo : 956 ≤ i) (hi : i ≤ 970) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨14, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd ⟨by norm_num, 31, rfl⟩ h
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases971 (i : ℕ) (lo : 971 ≤ i) (hi : i ≤ 985) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨48, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases986 (i : ℕ) (lo : 986 ≤ i) (hi : i ≤ 1000) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 1000) : Row i := by
  by_cases hb701 : i ≤ 715
  · exact cases701 i (by omega) hb701
  by_cases hb716 : i ≤ 730
  · exact cases716 i (by omega) hb716
  by_cases hb731 : i ≤ 745
  · exact cases731 i (by omega) hb731
  by_cases hb746 : i ≤ 760
  · exact cases746 i (by omega) hb746
  by_cases hb761 : i ≤ 775
  · exact cases761 i (by omega) hb761
  by_cases hb776 : i ≤ 790
  · exact cases776 i (by omega) hb776
  by_cases hb791 : i ≤ 805
  · exact cases791 i (by omega) hb791
  by_cases hb806 : i ≤ 820
  · exact cases806 i (by omega) hb806
  by_cases hb821 : i ≤ 835
  · exact cases821 i (by omega) hb821
  by_cases hb836 : i ≤ 850
  · exact cases836 i (by omega) hb836
  by_cases hb851 : i ≤ 865
  · exact cases851 i (by omega) hb851
  by_cases hb866 : i ≤ 880
  · exact cases866 i (by omega) hb866
  by_cases hb881 : i ≤ 895
  · exact cases881 i (by omega) hb881
  by_cases hb896 : i ≤ 910
  · exact cases896 i (by omega) hb896
  by_cases hb911 : i ≤ 925
  · exact cases911 i (by omega) hb911
  by_cases hb926 : i ≤ 940
  · exact cases926 i (by omega) hb926
  by_cases hb941 : i ≤ 955
  · exact cases941 i (by omega) hb941
  by_cases hb956 : i ≤ 970
  · exact cases956 i (by omega) hb956
  by_cases hb971 : i ≤ 985
  · exact cases971 i (by omega) hb971
  exact cases986 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
