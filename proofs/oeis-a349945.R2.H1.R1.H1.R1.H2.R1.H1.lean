import OMAReductions.R_oeis_a349945_R2_H1_R1_H1_R1_H2_R1

-- Odd targets, indexed by (n-1)/2.
open OMA.S_oeis_a349945

private abbrev Row (i : ℕ) : Prop :=
  ∃ x y z w : ℕ, P (2 * i + 1) x y z w

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500 (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 514) : Row i := by
  interval_cases i
  · exact ⟨0, 5, 4, 68, by unfold P; decide⟩
  · exact ⟨0, 9, 7, 47, by unfold P; decide⟩
  · exact ⟨0, 5, 0, 70, by unfold P; decide⟩
  · exact ⟨1, 6, 5, 65, by unfold P; decide⟩
  · exact ⟨0, 9, 2, 68, by unfold P; decide⟩
  · exact ⟨0, 19, 1, 57, by unfold P; decide⟩
  · exact ⟨0, 8, 4, 67, by unfold P; decide⟩
  · exact ⟨1, 7, 8, 27, by unfold P; decide⟩
  · exact ⟨0, 13, 8, 12, by unfold P; decide⟩
  · exact ⟨0, 7, 5, 65, by unfold P; decide⟩
  · exact ⟨0, 0, 7, 52, by unfold P; decide⟩
  · exact ⟨1, 1, 7, 52, by unfold P; decide⟩
  · exact ⟨0, 1, 8, 32, by unfold P; decide⟩
  · exact ⟨0, 19, 3, 57, by unfold P; decide⟩
  · exact ⟨0, 1, 6, 62, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases515 (i : ℕ) (lo : 515 ≤ i) (hi : i ≤ 529) : Row i := by
  interval_cases i
  · exact ⟨1, 3, 7, 52, by unfold P; decide⟩
  · exact ⟨0, 3, 8, 32, by unfold P; decide⟩
  · exact ⟨0, 11, 3, 67, by unfold P; decide⟩
  · exact ⟨0, 0, 1, 72, by unfold P; decide⟩
  · exact ⟨1, 1, 1, 72, by unfold P; decide⟩
  · exact ⟨0, 1, 2, 72, by unfold P; decide⟩
  · exact ⟨0, 1, 7, 53, by unfold P; decide⟩
  · exact ⟨0, 12, 2, 67, by unfold P; decide⟩
  · exact ⟨1, 2, 7, 53, by unfold P; decide⟩
  · exact ⟨0, 3, 2, 72, by unfold P; decide⟩
  · exact ⟨0, 3, 7, 53, by unfold P; decide⟩
  · exact ⟨0, 0, 3, 72, by unfold P; decide⟩
  · exact ⟨1, 1, 3, 72, by unfold P; decide⟩
  · exact ⟨0, 2, 3, 72, by unfold P; decide⟩
  · exact ⟨0, 19, 7, 33, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases530 (i : ℕ) (lo : 530 ≤ i) (hi : i ≤ 544) : Row i := by
  interval_cases i
  · exact ⟨0, 9, 0, 70, by unfold P; decide⟩
  · exact ⟨1, 3, 3, 72, by unfold P; decide⟩
  · exact ⟨0, 5, 2, 72, by unfold P; decide⟩
  · exact ⟨0, 1, 1, 73, by unfold P; decide⟩
  · exact ⟨0, 0, 2, 73, by unfold P; decide⟩
  · exact ⟨1, 1, 2, 73, by unfold P; decide⟩
  · exact ⟨0, 2, 2, 73, by unfold P; decide⟩
  · exact ⟨0, 3, 1, 73, by unfold P; decide⟩
  · exact ⟨0, 7, 6, 62, by unfold P; decide⟩
  · exact ⟨1, 3, 2, 73, by unfold P; decide⟩
  · exact ⟨0, 19, 0, 60, by unfold P; decide⟩
  · exact ⟨0, 1, 3, 73, by unfold P; decide⟩
  · exact ⟨0, 4, 2, 73, by unfold P; decide⟩
  · exact ⟨1, 2, 3, 73, by unfold P; decide⟩
  · exact ⟨0, 1, 4, 72, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases545 (i : ℕ) (lo : 545 ≤ i) (hi : i ≤ 559) : Row i := by
  interval_cases i
  · exact ⟨0, 3, 3, 73, by unfold P; decide⟩
  · exact ⟨0, 0, 8, 37, by unfold P; decide⟩
  · exact ⟨1, 1, 8, 37, by unfold P; decide⟩
  · exact ⟨0, 2, 8, 37, by unfold P; decide⟩
  · exact ⟨0, 17, 3, 63, by unfold P; decide⟩
  · exact ⟨0, 8, 1, 72, by unfold P; decide⟩
  · exact ⟨1, 3, 8, 37, by unfold P; decide⟩
  · exact ⟨0, 0, 5, 70, by unfold P; decide⟩
  · exact ⟨0, 5, 3, 73, by unfold P; decide⟩
  · exact ⟨0, 1, 8, 38, by unfold P; decide⟩
  · exact ⟨1, 13, 3, 68, by unfold P; decide⟩
  · exact ⟨0, 5, 4, 72, by unfold P; decide⟩
  · exact ⟨0, 7, 1, 73, by unfold P; decide⟩
  · exact ⟨0, 0, 4, 73, by unfold P; decide⟩
  · exact ⟨1, 1, 4, 73, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases560 (i : ℕ) (lo : 560 ≤ i) (hi : i ≤ 574) : Row i := by
  interval_cases i
  · exact ⟨0, 2, 4, 73, by unfold P; decide⟩
  · exact ⟨0, 9, 7, 53, by unfold P; decide⟩
  · exact ⟨0, 0, 0, 75, by unfold P; decide⟩
  · exact ⟨1, 1, 0, 75, by unfold P; decide⟩
  · exact ⟨0, 2, 0, 75, by unfold P; decide⟩
  · exact ⟨0, 1, 7, 57, by unfold P; decide⟩
  · exact ⟨0, 4, 4, 73, by unfold P; decide⟩
  · exact ⟨1, 2, 7, 57, by unfold P; decide⟩
  · exact ⟨0, 7, 4, 72, by unfold P; decide⟩
  · exact ⟨0, 3, 7, 57, by unfold P; decide⟩
  · exact ⟨0, 4, 0, 75, by unfold P; decide⟩
  · exact ⟨1, 5, 4, 73, by unfold P; decide⟩
  · exact ⟨0, 11, 8, 32, by unfold P; decide⟩
  · exact ⟨0, 9, 1, 73, by unfold P; decide⟩
  · exact ⟨0, 11, 6, 62, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases575 (i : ℕ) (lo : 575 ≤ i) (hi : i ≤ 589) : Row i := by
  interval_cases i
  · exact ⟨1, 5, 0, 75, by unfold P; decide⟩
  · exact ⟨0, 0, 7, 58, by unfold P; decide⟩
  · exact ⟨0, 5, 7, 57, by unfold P; decide⟩
  · exact ⟨0, 0, 6, 67, by unfold P; decide⟩
  · exact ⟨1, 1, 6, 67, by unfold P; decide⟩
  · exact ⟨0, 2, 6, 67, by unfold P; decide⟩
  · exact ⟨0, 9, 3, 73, by unfold P; decide⟩
  · exact ⟨0, 12, 7, 52, by unfold P; decide⟩
  · exact ⟨1, 3, 6, 67, by unfold P; decide⟩
  · exact ⟨0, 4, 7, 58, by unfold P; decide⟩
  · exact ⟨0, 19, 3, 63, by unfold P; decide⟩
  · exact ⟨0, 1, 8, 42, by unfold P; decide⟩
  · exact ⟨1, 7, 0, 75, by unfold P; decide⟩
  · exact ⟨0, 18, 8, 13, by unfold P; decide⟩
  · exact ⟨0, 7, 7, 57, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases590 (i : ℕ) (lo : 590 ≤ i) (hi : i ≤ 604) : Row i := by
  interval_cases i
  · exact ⟨0, 3, 8, 42, by unfold P; decide⟩
  · exact ⟨1, 5, 6, 67, by unfold P; decide⟩
  · exact ⟨0, 1, 6, 68, by unfold P; decide⟩
  · exact ⟨0, 1, 1, 77, by unfold P; decide⟩
  · exact ⟨0, 0, 2, 77, by unfold P; decide⟩
  · exact ⟨1, 1, 2, 77, by unfold P; decide⟩
  · exact ⟨0, 2, 2, 77, by unfold P; decide⟩
  · exact ⟨0, 3, 1, 77, by unfold P; decide⟩
  · exact ⟨0, 5, 8, 42, by unfold P; decide⟩
  · exact ⟨1, 3, 2, 77, by unfold P; decide⟩
  · exact ⟨0, 15, 4, 68, by unfold P; decide⟩
  · exact ⟨0, 1, 3, 77, by unfold P; decide⟩
  · exact ⟨0, 4, 2, 77, by unfold P; decide⟩
  · exact ⟨1, 2, 3, 77, by unfold P; decide⟩
  · exact ⟨0, 5, 6, 68, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases605 (i : ℕ) (lo : 605 ≤ i) (hi : i ≤ 619) : Row i := by
  interval_cases i
  · exact ⟨0, 3, 3, 77, by unfold P; decide⟩
  · exact ⟨0, 12, 2, 73, by unfold P; decide⟩
  · exact ⟨1, 5, 2, 77, by unfold P; decide⟩
  · exact ⟨0, 0, 1, 78, by unfold P; decide⟩
  · exact ⟨0, 27, 7, 7, by unfold P; decide⟩
  · exact ⟨0, 1, 2, 78, by unfold P; decide⟩
  · exact ⟨1, 6, 1, 77, by unfold P; decide⟩
  · exact ⟨0, 6, 2, 77, by unfold P; decide⟩
  · exact ⟨0, 5, 3, 77, by unfold P; decide⟩
  · exact ⟨0, 3, 2, 78, by unfold P; decide⟩
  · exact ⟨1, 10, 7, 57, by unfold P; decide⟩
  · exact ⟨0, 0, 3, 78, by unfold P; decide⟩
  · exact ⟨0, 7, 1, 77, by unfold P; decide⟩
  · exact ⟨0, 0, 4, 77, by unfold P; decide⟩
  · exact ⟨1, 1, 4, 77, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases620 (i : ℕ) (lo : 620 ≤ i) (hi : i ≤ 634) : Row i := by
  interval_cases i
  · exact ⟨0, 2, 4, 77, by unfold P; decide⟩
  · exact ⟨0, 27, 7, 13, by unfold P; decide⟩
  · exact ⟨0, 5, 2, 78, by unfold P; decide⟩
  · exact ⟨1, 3, 4, 77, by unfold P; decide⟩
  · exact ⟨0, 0, 7, 62, by unfold P; decide⟩
  · exact ⟨0, 1, 5, 75, by unfold P; decide⟩
  · exact ⟨0, 2, 7, 62, by unfold P; decide⟩
  · exact ⟨1, 2, 5, 75, by unfold P; decide⟩
  · exact ⟨0, 10, 6, 67, by unfold P; decide⟩
  · exact ⟨0, 3, 5, 75, by unfold P; decide⟩
  · exact ⟨0, 0, 8, 47, by unfold P; decide⟩
  · exact ⟨1, 1, 8, 47, by unfold P; decide⟩
  · exact ⟨0, 2, 8, 47, by unfold P; decide⟩
  · exact ⟨0, 9, 1, 77, by unfold P; decide⟩
  · exact ⟨0, 1, 4, 78, by unfold P; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases635 (i : ℕ) (lo : 635 ≤ i) (hi : i ≤ 649) : Row i := by
  interval_cases i
  · exact ⟨1, 3, 8, 47, by unfold P; decide⟩
  · exact ⟨0, 6, 4, 77, by unfold P; decide⟩
  · exact ⟨0, 1, 7, 63, by unfold P; decide⟩
  · exact ⟨0, 3, 4, 78, by unfold P; decide⟩
  · exact ⟨1, 2, 7, 63, by unfold P; decide⟩
  · exact ⟨0, 1, 0, 80, by unfold P; decide⟩
  · exact ⟨0, 3, 7, 63, by unfold P; decide⟩
  · exact ⟨0, 6, 7, 62, by unfold P; decide⟩
  · exact ⟨1, 5, 8, 47, by unfold P; decide⟩
  · exact ⟨0, 3, 0, 80, by unfold P; decide⟩
  · exact ⟨0, 15, 1, 73, by unfold P; decide⟩
  · exact ⟨0, 5, 4, 78, by unfold P; decide⟩
  · exact ⟨1, 13, 0, 75, by unfold P; decide⟩
  · exact ⟨0, 1, 6, 72, by unfold P; decide⟩
  · exact ⟨0, 5, 7, 63, by unfold P; decide⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 649) : Row i := by
  by_cases hb500 : i ≤ 514
  · exact cases500 i (by omega) hb500
  by_cases hb515 : i ≤ 529
  · exact cases515 i (by omega) hb515
  by_cases hb530 : i ≤ 544
  · exact cases530 i (by omega) hb530
  by_cases hb545 : i ≤ 559
  · exact cases545 i (by omega) hb545
  by_cases hb560 : i ≤ 574
  · exact cases560 i (by omega) hb560
  by_cases hb575 : i ≤ 589
  · exact cases575 i (by omega) hb575
  by_cases hb590 : i ≤ 604
  · exact cases590 i (by omega) hb590
  by_cases hb605 : i ≤ 619
  · exact cases605 i (by omega) hb605
  by_cases hb620 : i ≤ 634
  · exact cases620 i (by omega) hb620
  exact cases635 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a349945_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n ho hl hu
  obtain ⟨i, hi⟩ := ho
  subst n
  exact allCases i (by omega) (by omega)
