import OMAReductions.R_oeis_a397619_R1_H2_R1_H2_R1_H2_R1

-- Test two different indices for each input allowed by the congruence.
private abbrev Row (i : ℕ) : Prop :=
  (2 * i + 1) % 3 ≠ 0 → ∃ a b : ℕ, a < i ∧ b < i ∧ a ≠ b ∧ ((2 * i + 1) * (2 * a + 2) + 1).Prime ∧ ((2 * i + 1) * (2 * b + 2) + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2628 (i : ℕ) (lo : 2628 ≤ i) (hi : i ≤ 2642) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩
  · exact fun _ => ⟨4, 20, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨9, 12, by norm_num⟩
  · exact fun _ => ⟨4, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨5, 6, by norm_num⟩
  · exact fun _ => ⟨1, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 6, by norm_num⟩
  · exact fun _ => ⟨2, 19, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2643 (i : ℕ) (lo : 2643 ≤ i) (hi : i ≤ 2657) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨5, 8, by norm_num⟩
  · exact fun _ => ⟨10, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 12, by norm_num⟩
  · exact fun _ => ⟨5, 8, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 17, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 5, by norm_num⟩
  · exact fun _ => ⟨7, 20, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2658 (i : ℕ) (lo : 2658 ≤ i) (hi : i ≤ 2672) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 5, by norm_num⟩
  · exact fun _ => ⟨4, 22, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 5, by norm_num⟩
  · exact fun _ => ⟨1, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 9, by norm_num⟩
  · exact fun _ => ⟨4, 10, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2673 (i : ℕ) (lo : 2673 ≤ i) (hi : i ≤ 2687) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨9, 15, by norm_num⟩
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 14, by norm_num⟩
  · exact fun _ => ⟨4, 10, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 12, by norm_num⟩
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 3, by norm_num⟩
  · exact fun _ => ⟨5, 10, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2688 (i : ℕ) (lo : 2688 ≤ i) (hi : i ≤ 2702) : Row i := by
  interval_cases i
  · exact fun _ => ⟨8, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 9, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 9, by norm_num⟩
  · exact fun _ => ⟨4, 20, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, 18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2703 (i : ℕ) (lo : 2703 ≤ i) (hi : i ≤ 2717) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 8, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 18, by norm_num⟩
  · exact fun _ => ⟨2, 10, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 18, by norm_num⟩
  · exact fun _ => ⟨5, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 9, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 15, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2718 (i : ℕ) (lo : 2718 ≤ i) (hi : i ≤ 2732) : Row i := by
  interval_cases i
  · exact fun _ => ⟨4, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 2, by norm_num⟩
  · exact fun _ => ⟨1, 10, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 6, by norm_num⟩
  · exact fun _ => ⟨16, 20, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun _ => ⟨1, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨14, 18, by norm_num⟩
  · exact fun _ => ⟨8, 13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2733 (i : ℕ) (lo : 2733 ≤ i) (hi : i ≤ 2747) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨8, 24, by norm_num⟩
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 9, by norm_num⟩
  · exact fun _ => ⟨10, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨9, 12, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 3, by norm_num⟩
  · exact fun _ => ⟨13, 17, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2748 (i : ℕ) (lo : 2748 ≤ i) (hi : i ≤ 2762) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 8, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 18, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, 14, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 9, by norm_num⟩
  · exact fun _ => ⟨2, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 15, by norm_num⟩
  · exact fun _ => ⟨7, 13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2763 (i : ℕ) (lo : 2763 ≤ i) (hi : i ≤ 2777) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 8, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 5, by norm_num⟩
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 8, by norm_num⟩
  · exact fun _ => ⟨1, 23, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 11, by norm_num⟩
  · exact fun _ => ⟨5, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 14, by norm_num⟩
  · exact fun _ => ⟨4, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2778 (i : ℕ) (lo : 2778 ≤ i) (hi : i ≤ 2792) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨5, 15, by norm_num⟩
  · exact fun _ => ⟨4, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨5, 12, by norm_num⟩
  · exact fun _ => ⟨10, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 3, by norm_num⟩
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2793 (i : ℕ) (lo : 2793 ≤ i) (hi : i ≤ 2807) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩
  · exact fun _ => ⟨4, 20, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 8, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩
  · exact fun _ => ⟨5, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨9, 24, by norm_num⟩
  · exact fun _ => ⟨8, 13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨12, 14, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2808 (i : ℕ) (lo : 2808 ≤ i) (hi : i ≤ 2822) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 5, by norm_num⟩
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 8, by norm_num⟩
  · exact fun _ => ⟨8, 19, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨11, 14, by norm_num⟩
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 8, by norm_num⟩
  · exact fun _ => ⟨28, 29, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2823 (i : ℕ) (lo : 2823 ≤ i) (hi : i ≤ 2837) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, 16, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨8, 9, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨12, 17, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨5, 6, by norm_num⟩
  · exact fun _ => ⟨7, 13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 8, by norm_num⟩
  · exact fun _ => ⟨4, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2838 (i : ℕ) (lo : 2838 ≤ i) (hi : i ≤ 2852) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨8, 9, by norm_num⟩
  · exact fun _ => ⟨11, 25, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩
  · exact fun _ => ⟨4, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 15, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 5, by norm_num⟩
  · exact fun _ => ⟨10, 13, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2853 (i : ℕ) (lo : 2853 ≤ i) (hi : i ≤ 2867) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 19, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 2, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 11, by norm_num⟩
  · exact fun _ => ⟨1, 2, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 5, by norm_num⟩
  · exact fun _ => ⟨25, 28, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2868 (i : ℕ) (lo : 2868 ≤ i) (hi : i ≤ 2882) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, 29, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 15, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩
  · exact fun _ => ⟨8, 19, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 3, by norm_num⟩
  · exact fun _ => ⟨7, 8, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2883 (i : ℕ) (lo : 2883 ≤ i) (hi : i ≤ 2897) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 23, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨9, 24, by norm_num⟩
  · exact fun _ => ⟨4, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨12, 17, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 11, by norm_num⟩
  · exact fun _ => ⟨10, 11, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 6, by norm_num⟩
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2898 (i : ℕ) (lo : 2898 ≤ i) (hi : i ≤ 2912) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 7, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 12, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 3, by norm_num⟩
  · exact fun _ => ⟨5, 16, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨17, 20, by norm_num⟩
  · exact fun _ => ⟨4, 10, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨5, 8, by norm_num⟩
  · exact fun _ => ⟨4, 8, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2913 (i : ℕ) (lo : 2913 ≤ i) (hi : i ≤ 2927) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨3, 8, by norm_num⟩
  · exact fun _ => ⟨1, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 9, by norm_num⟩
  · exact fun _ => ⟨1, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨2, 5, by norm_num⟩
  · exact fun _ => ⟨4, 5, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨0, 9, by norm_num⟩
  · exact fun _ => ⟨2, 4, by norm_num⟩
  · exact fun h => absurd (by norm_num) h
  · exact fun _ => ⟨6, 9, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2628 ≤ i) (hi : i ≤ 2927) : Row i := by
  by_cases hb2628 : i ≤ 2642
  · exact cases2628 i (by omega) hb2628
  by_cases hb2643 : i ≤ 2657
  · exact cases2643 i (by omega) hb2643
  by_cases hb2658 : i ≤ 2672
  · exact cases2658 i (by omega) hb2658
  by_cases hb2673 : i ≤ 2687
  · exact cases2673 i (by omega) hb2673
  by_cases hb2688 : i ≤ 2702
  · exact cases2688 i (by omega) hb2688
  by_cases hb2703 : i ≤ 2717
  · exact cases2703 i (by omega) hb2703
  by_cases hb2718 : i ≤ 2732
  · exact cases2718 i (by omega) hb2718
  by_cases hb2733 : i ≤ 2747
  · exact cases2733 i (by omega) hb2733
  by_cases hb2748 : i ≤ 2762
  · exact cases2748 i (by omega) hb2748
  by_cases hb2763 : i ≤ 2777
  · exact cases2763 i (by omega) hb2763
  by_cases hb2778 : i ≤ 2792
  · exact cases2778 i (by omega) hb2778
  by_cases hb2793 : i ≤ 2807
  · exact cases2793 i (by omega) hb2793
  by_cases hb2808 : i ≤ 2822
  · exact cases2808 i (by omega) hb2808
  by_cases hb2823 : i ≤ 2837
  · exact cases2823 i (by omega) hb2823
  by_cases hb2838 : i ≤ 2852
  · exact cases2838 i (by omega) hb2838
  by_cases hb2853 : i ≤ 2867
  · exact cases2853 i (by omega) hb2853
  by_cases hb2868 : i ≤ 2882
  · exact cases2868 i (by omega) hb2868
  by_cases hb2883 : i ≤ 2897
  · exact cases2883 i (by omega) hb2883
  by_cases hb2898 : i ≤ 2912
  · exact cases2898 i (by omega) hb2898
  exact cases2913 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a397619_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
