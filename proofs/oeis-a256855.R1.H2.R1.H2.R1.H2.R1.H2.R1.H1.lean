import OMAReductions.R_oeis_a256855_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- The third variable is an integer and may be negative.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, ∃ z : ℤ, (i : ℤ) = (x : ℤ)*(3*x-1)/2 + (y : ℤ)*(3*y-1) + z*(3*z+1)/2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2451 (i : ℕ) (lo : 2451 ≤ i) (hi : i ≤ 2465) : Row i := by
  interval_cases i
  · exact ⟨40, 5, -1, by decide +kernel⟩
  · exact ⟨40, 5, 1, by decide +kernel⟩
  · exact ⟨39, 8, 2, by decide +kernel⟩
  · exact ⟨36, 11, -11, by decide +kernel⟩
  · exact ⟨40, 5, -2, by decide +kernel⟩
  · exact ⟨39, 6, -8, by decide +kernel⟩
  · exact ⟨40, 5, 2, by decide +kernel⟩
  · exact ⟨39, 8, -3, by decide +kernel⟩
  · exact ⟨40, 4, -5, by decide +kernel⟩
  · exact ⟨40, 2, -7, by decide +kernel⟩
  · exact ⟨40, 3, 6, by decide +kernel⟩
  · exact ⟨40, 5, -3, by decide +kernel⟩
  · exact ⟨38, 10, 4, by decide +kernel⟩
  · exact ⟨40, 4, 5, by decide +kernel⟩
  · exact ⟨40, 5, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2466 (i : ℕ) (lo : 2466 ≤ i) (hi : i ≤ 2480) : Row i := by
  interval_cases i
  · exact ⟨37, 8, -13, by decide +kernel⟩
  · exact ⟨40, 2, 7, by decide +kernel⟩
  · exact ⟨39, 8, -4, by decide +kernel⟩
  · exact ⟨35, 13, 10, by decide +kernel⟩
  · exact ⟨37, 12, 3, by decide +kernel⟩
  · exact ⟨38, 6, 12, by decide +kernel⟩
  · exact ⟨40, 5, -4, by decide +kernel⟩
  · exact ⟨39, 3, 11, by decide +kernel⟩
  · exact ⟨40, 3, -7, by decide +kernel⟩
  · exact ⟨40, 4, -6, by decide +kernel⟩
  · exact ⟨40, 5, 4, by decide +kernel⟩
  · exact ⟨39, 5, -10, by decide +kernel⟩
  · exact ⟨38, 4, -14, by decide +kernel⟩
  · exact ⟨39, 7, 7, by decide +kernel⟩
  · exact ⟨40, 0, 8, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2481 (i : ℕ) (lo : 2481 ≤ i) (hi : i ≤ 2495) : Row i := by
  interval_cases i
  · exact ⟨40, 4, 6, by decide +kernel⟩
  · exact ⟨40, 6, 0, by decide +kernel⟩
  · exact ⟨40, 6, -1, by decide +kernel⟩
  · exact ⟨40, 6, 1, by decide +kernel⟩
  · exact ⟨40, 5, -5, by decide +kernel⟩
  · exact ⟨39, 8, 5, by decide +kernel⟩
  · exact ⟨40, 6, -2, by decide +kernel⟩
  · exact ⟨38, 10, -6, by decide +kernel⟩
  · exact ⟨40, 6, 2, by decide +kernel⟩
  · exact ⟨40, 5, 5, by decide +kernel⟩
  · exact ⟨37, 9, 12, by decide +kernel⟩
  · exact ⟨38, 4, 14, by decide +kernel⟩
  · exact ⟨39, 4, 11, by decide +kernel⟩
  · exact ⟨40, 6, -3, by decide +kernel⟩
  · exact ⟨37, 12, 5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2496 (i : ℕ) (lo : 2496 ≤ i) (hi : i ≤ 2510) : Row i := by
  interval_cases i
  · exact ⟨40, 3, -8, by decide +kernel⟩
  · exact ⟨40, 6, 3, by decide +kernel⟩
  · exact ⟨39, 9, 1, by decide +kernel⟩
  · exact ⟨40, 1, -9, by decide +kernel⟩
  · exact ⟨38, 11, -1, by decide +kernel⟩
  · exact ⟨41, 0, 0, by decide +kernel⟩
  · exact ⟨41, 0, -1, by decide +kernel⟩
  · exact ⟨41, 1, 0, by decide +kernel⟩
  · exact ⟨41, 1, -1, by decide +kernel⟩
  · exact ⟨41, 1, 1, by decide +kernel⟩
  · exact ⟨41, 0, -2, by decide +kernel⟩
  · exact ⟨40, 5, 6, by decide +kernel⟩
  · exact ⟨41, 1, -2, by decide +kernel⟩
  · exact ⟨39, 6, -10, by decide +kernel⟩
  · exact ⟨41, 1, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2511 (i : ℕ) (lo : 2511 ≤ i) (hi : i ≤ 2525) : Row i := by
  interval_cases i
  · exact ⟨41, 2, 0, by decide +kernel⟩
  · exact ⟨41, 2, -1, by decide +kernel⟩
  · exact ⟨41, 2, 1, by decide +kernel⟩
  · exact ⟨38, 11, 3, by decide +kernel⟩
  · exact ⟨41, 1, -3, by decide +kernel⟩
  · exact ⟨41, 2, -2, by decide +kernel⟩
  · exact ⟨40, 6, -5, by decide +kernel⟩
  · exact ⟨41, 2, 2, by decide +kernel⟩
  · exact ⟨39, 7, -9, by decide +kernel⟩
  · exact ⟨40, 7, 0, by decide +kernel⟩
  · exact ⟨40, 7, -1, by decide +kernel⟩
  · exact ⟨40, 7, 1, by decide +kernel⟩
  · exact ⟨41, 2, -3, by decide +kernel⟩
  · exact ⟨40, 4, 8, by decide +kernel⟩
  · exact ⟨41, 3, 0, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2526 (i : ℕ) (lo : 2526 ≤ i) (hi : i ≤ 2540) : Row i := by
  interval_cases i
  · exact ⟨41, 3, -1, by decide +kernel⟩
  · exact ⟨41, 3, 1, by decide +kernel⟩
  · exact ⟨39, 7, 9, by decide +kernel⟩
  · exact ⟨41, 1, 4, by decide +kernel⟩
  · exact ⟨41, 3, -2, by decide +kernel⟩
  · exact ⟨39, 9, -5, by decide +kernel⟩
  · exact ⟨41, 3, 2, by decide +kernel⟩
  · exact ⟨41, 2, -4, by decide +kernel⟩
  · exact ⟨38, 11, -5, by decide +kernel⟩
  · exact ⟨40, 7, 3, by decide +kernel⟩
  · exact ⟨41, 0, -5, by decide +kernel⟩
  · exact ⟨41, 3, -3, by decide +kernel⟩
  · exact ⟨41, 1, -5, by decide +kernel⟩
  · exact ⟨40, 6, 6, by decide +kernel⟩
  · exact ⟨41, 3, 3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2541 (i : ℕ) (lo : 2541 ≤ i) (hi : i ≤ 2555) : Row i := by
  interval_cases i
  · exact ⟨41, 0, 5, by decide +kernel⟩
  · exact ⟨40, 7, -4, by decide +kernel⟩
  · exact ⟨41, 1, 5, by decide +kernel⟩
  · exact ⟨37, 13, 3, by decide +kernel⟩
  · exact ⟨41, 4, 0, by decide +kernel⟩
  · exact ⟨41, 4, -1, by decide +kernel⟩
  · exact ⟨41, 4, 1, by decide +kernel⟩
  · exact ⟨35, 11, -16, by decide +kernel⟩
  · exact ⟨40, 3, -10, by decide +kernel⟩
  · exact ⟨41, 4, -2, by decide +kernel⟩
  · exact ⟨41, 3, 4, by decide +kernel⟩
  · exact ⟨41, 4, 2, by decide +kernel⟩
  · exact ⟨39, 10, -1, by decide +kernel⟩
  · exact ⟨41, 1, -6, by decide +kernel⟩
  · exact ⟨40, 7, -5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2556 (i : ℕ) (lo : 2556 ≤ i) (hi : i ≤ 2570) : Row i := by
  interval_cases i
  · exact ⟨40, 0, -11, by decide +kernel⟩
  · exact ⟨41, 4, -3, by decide +kernel⟩
  · exact ⟨41, 0, 6, by decide +kernel⟩
  · exact ⟨40, 6, 7, by decide +kernel⟩
  · exact ⟨41, 4, 3, by decide +kernel⟩
  · exact ⟨36, 10, 15, by decide +kernel⟩
  · exact ⟨41, 2, -6, by decide +kernel⟩
  · exact ⟨39, 8, -9, by decide +kernel⟩
  · exact ⟨40, 8, 0, by decide +kernel⟩
  · exact ⟨41, 3, 5, by decide +kernel⟩
  · exact ⟨40, 8, 1, by decide +kernel⟩
  · exact ⟨41, 4, -4, by decide +kernel⟩
  · exact ⟨41, 2, 6, by decide +kernel⟩
  · exact ⟨40, 8, -2, by decide +kernel⟩
  · exact ⟨37, 9, 14, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2571 (i : ℕ) (lo : 2571 ≤ i) (hi : i ≤ 2585) : Row i := by
  interval_cases i
  · exact ⟨41, 5, 0, by decide +kernel⟩
  · exact ⟨41, 5, -1, by decide +kernel⟩
  · exact ⟨41, 5, 1, by decide +kernel⟩
  · exact ⟨40, 6, -8, by decide +kernel⟩
  · exact ⟨36, 13, 10, by decide +kernel⟩
  · exact ⟨41, 5, -2, by decide +kernel⟩
  · exact ⟨40, 7, 6, by decide +kernel⟩
  · exact ⟨41, 5, 2, by decide +kernel⟩
  · exact ⟨40, 8, 3, by decide +kernel⟩
  · exact ⟨41, 4, -5, by decide +kernel⟩
  · exact ⟨41, 2, -7, by decide +kernel⟩
  · exact ⟨41, 3, 6, by decide +kernel⟩
  · exact ⟨41, 5, -3, by decide +kernel⟩
  · exact ⟨35, 16, -3, by decide +kernel⟩
  · exact ⟨41, 4, 5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2586 (i : ℕ) (lo : 2586 ≤ i) (hi : i ≤ 2600) : Row i := by
  interval_cases i
  · exact ⟨41, 5, 3, by decide +kernel⟩
  · exact ⟨39, 10, -5, by decide +kernel⟩
  · exact ⟨41, 2, 7, by decide +kernel⟩
  · exact ⟨39, 7, 11, by decide +kernel⟩
  · exact ⟨40, 8, 4, by decide +kernel⟩
  · exact ⟨40, 3, 11, by decide +kernel⟩
  · exact ⟨40, 1, -12, by decide +kernel⟩
  · exact ⟨41, 5, -4, by decide +kernel⟩
  · exact ⟨39, 1, -15, by decide +kernel⟩
  · exact ⟨41, 3, -7, by decide +kernel⟩
  · exact ⟨41, 4, -6, by decide +kernel⟩
  · exact ⟨41, 5, 4, by decide +kernel⟩
  · exact ⟨36, 15, -3, by decide +kernel⟩
  · exact ⟨40, 8, -5, by decide +kernel⟩
  · exact ⟨40, 4, -11, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2601 (i : ℕ) (lo : 2601 ≤ i) (hi : i ≤ 2615) : Row i := by
  interval_cases i
  · exact ⟨41, 0, 8, by decide +kernel⟩
  · exact ⟨41, 4, 6, by decide +kernel⟩
  · exact ⟨41, 6, 0, by decide +kernel⟩
  · exact ⟨41, 6, -1, by decide +kernel⟩
  · exact ⟨41, 6, 1, by decide +kernel⟩
  · exact ⟨41, 5, -5, by decide +kernel⟩
  · exact ⟨39, 4, 14, by decide +kernel⟩
  · exact ⟨41, 6, -2, by decide +kernel⟩
  · exact ⟨39, 10, 6, by decide +kernel⟩
  · exact ⟨41, 6, 2, by decide +kernel⟩
  · exact ⟨41, 5, 5, by decide +kernel⟩
  · exact ⟨40, 7, -8, by decide +kernel⟩
  · exact ⟨39, 9, -9, by decide +kernel⟩
  · exact ⟨40, 9, 0, by decide +kernel⟩
  · exact ⟨41, 6, -3, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2616 (i : ℕ) (lo : 2616 ≤ i) (hi : i ≤ 2630) : Row i := by
  interval_cases i
  · exact ⟨40, 9, 1, by decide +kernel⟩
  · exact ⟨41, 3, -8, by decide +kernel⟩
  · exact ⟨41, 6, 3, by decide +kernel⟩
  · exact ⟨40, 9, -2, by decide +kernel⟩
  · exact ⟨41, 1, -9, by decide +kernel⟩
  · exact ⟨40, 9, 2, by decide +kernel⟩
  · exact ⟨41, 5, -6, by decide +kernel⟩
  · exact ⟨36, 11, 15, by decide +kernel⟩
  · exact ⟨39, 7, 12, by decide +kernel⟩
  · exact ⟨42, 0, 0, by decide +kernel⟩
  · exact ⟨42, 0, -1, by decide +kernel⟩
  · exact ⟨42, 1, 0, by decide +kernel⟩
  · exact ⟨42, 1, -1, by decide +kernel⟩
  · exact ⟨42, 1, 1, by decide +kernel⟩
  · exact ⟨42, 0, -2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2631 (i : ℕ) (lo : 2631 ≤ i) (hi : i ≤ 2645) : Row i := by
  interval_cases i
  · exact ⟨39, 3, 15, by decide +kernel⟩
  · exact ⟨42, 1, -2, by decide +kernel⟩
  · exact ⟨39, 8, 11, by decide +kernel⟩
  · exact ⟨42, 1, 2, by decide +kernel⟩
  · exact ⟨42, 2, 0, by decide +kernel⟩
  · exact ⟨42, 2, -1, by decide +kernel⟩
  · exact ⟨42, 2, 1, by decide +kernel⟩
  · exact ⟨41, 6, -5, by decide +kernel⟩
  · exact ⟨42, 1, -3, by decide +kernel⟩
  · exact ⟨42, 2, -2, by decide +kernel⟩
  · exact ⟨41, 7, 0, by decide +kernel⟩
  · exact ⟨42, 2, 2, by decide +kernel⟩
  · exact ⟨41, 7, 1, by decide +kernel⟩
  · exact ⟨39, 10, -8, by decide +kernel⟩
  · exact ⟨41, 4, 8, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2646 (i : ℕ) (lo : 2646 ≤ i) (hi : i ≤ 2660) : Row i := by
  interval_cases i
  · exact ⟨41, 7, -2, by decide +kernel⟩
  · exact ⟨42, 2, -3, by decide +kernel⟩
  · exact ⟨41, 7, 2, by decide +kernel⟩
  · exact ⟨42, 3, 0, by decide +kernel⟩
  · exact ⟨42, 3, -1, by decide +kernel⟩
  · exact ⟨42, 3, 1, by decide +kernel⟩
  · exact ⟨39, 10, 8, by decide +kernel⟩
  · exact ⟨42, 1, 4, by decide +kernel⟩
  · exact ⟨42, 3, -2, by decide +kernel⟩
  · exact ⟨37, 13, 9, by decide +kernel⟩
  · exact ⟨42, 3, 2, by decide +kernel⟩
  · exact ⟨42, 2, -4, by decide +kernel⟩
  · exact ⟨41, 1, 10, by decide +kernel⟩
  · exact ⟨38, 12, -8, by decide +kernel⟩
  · exact ⟨42, 0, -5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2661 (i : ℕ) (lo : 2661 ≤ i) (hi : i ≤ 2675) : Row i := by
  interval_cases i
  · exact ⟨42, 3, -3, by decide +kernel⟩
  · exact ⟨42, 1, -5, by decide +kernel⟩
  · exact ⟨41, 7, -4, by decide +kernel⟩
  · exact ⟨42, 3, 3, by decide +kernel⟩
  · exact ⟨42, 0, 5, by decide +kernel⟩
  · exact ⟨41, 2, 10, by decide +kernel⟩
  · exact ⟨42, 1, 5, by decide +kernel⟩
  · exact ⟨39, 8, 12, by decide +kernel⟩
  · exact ⟨42, 4, 0, by decide +kernel⟩
  · exact ⟨42, 4, -1, by decide +kernel⟩
  · exact ⟨42, 4, 1, by decide +kernel⟩
  · exact ⟨40, 10, 1, by decide +kernel⟩
  · exact ⟨41, 6, -7, by decide +kernel⟩
  · exact ⟨42, 4, -2, by decide +kernel⟩
  · exact ⟨42, 3, 4, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2676 (i : ℕ) (lo : 2676 ≤ i) (hi : i ≤ 2690) : Row i := by
  interval_cases i
  · exact ⟨42, 4, 2, by decide +kernel⟩
  · exact ⟨41, 0, -11, by decide +kernel⟩
  · exact ⟨42, 1, -6, by decide +kernel⟩
  · exact ⟨41, 1, -11, by decide +kernel⟩
  · exact ⟨41, 6, 7, by decide +kernel⟩
  · exact ⟨42, 4, -3, by decide +kernel⟩
  · exact ⟨42, 0, 6, by decide +kernel⟩
  · exact ⟨40, 1, 14, by decide +kernel⟩
  · exact ⟨42, 4, 3, by decide +kernel⟩
  · exact ⟨41, 8, 0, by decide +kernel⟩
  · exact ⟨42, 2, -6, by decide +kernel⟩
  · exact ⟨41, 8, 1, by decide +kernel⟩
  · exact ⟨41, 5, -9, by decide +kernel⟩
  · exact ⟨42, 3, 5, by decide +kernel⟩
  · exact ⟨41, 8, -2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2691 (i : ℕ) (lo : 2691 ≤ i) (hi : i ≤ 2705) : Row i := by
  interval_cases i
  · exact ⟨42, 4, -4, by decide +kernel⟩
  · exact ⟨42, 2, 6, by decide +kernel⟩
  · exact ⟨39, 8, -13, by decide +kernel⟩
  · exact ⟨39, 12, -3, by decide +kernel⟩
  · exact ⟨42, 5, 0, by decide +kernel⟩
  · exact ⟨42, 5, -1, by decide +kernel⟩
  · exact ⟨42, 5, 1, by decide +kernel⟩
  · exact ⟨41, 7, 6, by decide +kernel⟩
  · exact ⟨33, 16, -15, by decide +kernel⟩
  · exact ⟨42, 5, -2, by decide +kernel⟩
  · exact ⟨41, 3, -11, by decide +kernel⟩
  · exact ⟨42, 5, 2, by decide +kernel⟩
  · exact ⟨41, 6, 8, by decide +kernel⟩
  · exact ⟨42, 4, -5, by decide +kernel⟩
  · exact ⟨42, 2, -7, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2706 (i : ℕ) (lo : 2706 ≤ i) (hi : i ≤ 2720) : Row i := by
  interval_cases i
  · exact ⟨42, 3, 6, by decide +kernel⟩
  · exact ⟨42, 5, -3, by decide +kernel⟩
  · exact ⟨39, 12, 4, by decide +kernel⟩
  · exact ⟨42, 4, 5, by decide +kernel⟩
  · exact ⟨42, 5, 3, by decide +kernel⟩
  · exact ⟨41, 8, 4, by decide +kernel⟩
  · exact ⟨42, 2, 7, by decide +kernel⟩
  · exact ⟨41, 1, -12, by decide +kernel⟩
  · exact ⟨40, 9, 8, by decide +kernel⟩
  · exact ⟨37, 12, 13, by decide +kernel⟩
  · exact ⟨41, 5, -10, by decide +kernel⟩
  · exact ⟨42, 5, -4, by decide +kernel⟩
  · exact ⟨41, 7, 7, by decide +kernel⟩
  · exact ⟨42, 3, -7, by decide +kernel⟩
  · exact ⟨42, 4, -6, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2721 (i : ℕ) (lo : 2721 ≤ i) (hi : i ≤ 2735) : Row i := by
  interval_cases i
  · exact ⟨42, 5, 4, by decide +kernel⟩
  · exact ⟨39, 12, 5, by decide +kernel⟩
  · exact ⟨41, 0, 12, by decide +kernel⟩
  · exact ⟨39, 5, 16, by decide +kernel⟩
  · exact ⟨42, 0, 8, by decide +kernel⟩
  · exact ⟨42, 4, 6, by decide +kernel⟩
  · exact ⟨42, 6, 0, by decide +kernel⟩
  · exact ⟨42, 6, -1, by decide +kernel⟩
  · exact ⟨42, 6, 1, by decide +kernel⟩
  · exact ⟨42, 5, -5, by decide +kernel⟩
  · exact ⟨40, 9, -9, by decide +kernel⟩
  · exact ⟨42, 6, -2, by decide +kernel⟩
  · exact ⟨41, 7, -8, by decide +kernel⟩
  · exact ⟨42, 6, 2, by decide +kernel⟩
  · exact ⟨42, 5, 5, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2736 (i : ℕ) (lo : 2736 ≤ i) (hi : i ≤ 2750) : Row i := by
  interval_cases i
  · exact ⟨41, 9, -1, by decide +kernel⟩
  · exact ⟨41, 9, 1, by decide +kernel⟩
  · exact ⟨38, 10, 14, by decide +kernel⟩
  · exact ⟨42, 6, -3, by decide +kernel⟩
  · exact ⟨41, 9, -2, by decide +kernel⟩
  · exact ⟨42, 3, -8, by decide +kernel⟩
  · exact ⟨42, 6, 3, by decide +kernel⟩
  · exact ⟨39, 9, -13, by decide +kernel⟩
  · exact ⟨42, 1, -9, by decide +kernel⟩
  · exact ⟨35, 0, -25, by decide +kernel⟩
  · exact ⟨42, 5, -6, by decide +kernel⟩
  · exact ⟨41, 9, -3, by decide +kernel⟩
  · exact ⟨41, 6, -10, by decide +kernel⟩
  · exact ⟨42, 6, -4, by decide +kernel⟩
  · exact ⟨41, 9, 3, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2451 ≤ i) (hi : i ≤ 2750) : Row i := by
  by_cases hb2451 : i ≤ 2465
  · exact cases2451 i (by omega) hb2451
  by_cases hb2466 : i ≤ 2480
  · exact cases2466 i (by omega) hb2466
  by_cases hb2481 : i ≤ 2495
  · exact cases2481 i (by omega) hb2481
  by_cases hb2496 : i ≤ 2510
  · exact cases2496 i (by omega) hb2496
  by_cases hb2511 : i ≤ 2525
  · exact cases2511 i (by omega) hb2511
  by_cases hb2526 : i ≤ 2540
  · exact cases2526 i (by omega) hb2526
  by_cases hb2541 : i ≤ 2555
  · exact cases2541 i (by omega) hb2541
  by_cases hb2556 : i ≤ 2570
  · exact cases2556 i (by omega) hb2556
  by_cases hb2571 : i ≤ 2585
  · exact cases2571 i (by omega) hb2571
  by_cases hb2586 : i ≤ 2600
  · exact cases2586 i (by omega) hb2586
  by_cases hb2601 : i ≤ 2615
  · exact cases2601 i (by omega) hb2601
  by_cases hb2616 : i ≤ 2630
  · exact cases2616 i (by omega) hb2616
  by_cases hb2631 : i ≤ 2645
  · exact cases2631 i (by omega) hb2631
  by_cases hb2646 : i ≤ 2660
  · exact cases2646 i (by omega) hb2646
  by_cases hb2661 : i ≤ 2675
  · exact cases2661 i (by omega) hb2661
  by_cases hb2676 : i ≤ 2690
  · exact cases2676 i (by omega) hb2676
  by_cases hb2691 : i ≤ 2705
  · exact cases2691 i (by omega) hb2691
  by_cases hb2706 : i ≤ 2720
  · exact cases2706 i (by omega) hb2706
  by_cases hb2721 : i ≤ 2735
  · exact cases2721 i (by omega) hb2721
  exact cases2736 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a256855_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
