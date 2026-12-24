import OMAReductions.R_oeis_a152522_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hnp
  interval_cases k
  · exact absurd (by norm_num : Nat.Prime (6 * 1 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 2 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 3 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 4 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 5 - 1)) hnp
  · exact ⟨1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 7 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 8 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 9 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 10 - 1)) hnp
  · exact ⟨1, 10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 12 - 1)) hnp
  · exact ⟨1, 12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 14 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 15 - 1)) hnp
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 17 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 18 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 19 - 1)) hnp
  · exact ⟨2, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 22 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 23 - 1)) hnp
  · exact ⟨1, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 25 - 1)) hnp
  · exact ⟨1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 28 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 29 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 30 - 1)) hnp
  · exact ⟨1, 30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 32 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 33 - 1)) hnp
  · exact ⟨1, 33, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 38 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 39 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 40 - 1)) hnp
  · exact ⟨1, 40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 42 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 43 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 44 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 45 - 1)) hnp
  · exact ⟨1, 45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 47 - 1)) hnp
  · exact ⟨1, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 49 - 1)) hnp
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 52 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 53 - 1)) hnp
  · exact ⟨2, 52, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 55, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 58 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 59 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 60 - 1)) hnp
  · exact ⟨3, 58, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 64 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 65 - 1)) hnp
  · exact ⟨3, 63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 67 - 1)) hnp
  · exact ⟨2, 66, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 70 - 1)) hnp
  · exact ⟨1, 70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 72 - 1)) hnp
  · exact ⟨1, 72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 74 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 75 - 1)) hnp
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 77 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 78 - 1)) hnp
  · exact ⟨2, 77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 80 - 1)) hnp
  · exact ⟨5, 76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 82 - 1)) hnp
  · exact ⟨2, 81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 84 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 85 - 1)) hnp
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 87 - 1)) hnp
  · exact ⟨1, 87, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 87, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 90, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 93 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 94 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 95 - 1)) hnp
  · exact ⟨1, 95, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 98 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 99 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 100 - 1)) hnp
  · exact ⟨1, 100, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 103 - 1)) hnp
  · exact ⟨1, 103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 107 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 108 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 109 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 110 - 1)) hnp
  · exact ⟨1, 110, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 113 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 114 - 1)) hnp
  · exact ⟨3, 112, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 117 - 1)) hnp
  · exact ⟨3, 115, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 118, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 120 - 1)) hnp
  · exact ⟨3, 118, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 122, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 124 - 1)) hnp
  · exact ⟨2, 123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 127 - 1)) hnp
  · exact ⟨2, 126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 129 - 1)) hnp
  · exact ⟨2, 128, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 128, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 133 - 1)) hnp
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 135 - 1)) hnp
  · exact ⟨1, 135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 137 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 138 - 1)) hnp
  · exact ⟨1, 138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 140 - 1)) hnp
  · exact ⟨3, 138, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 143 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 144 - 1)) hnp
  · exact ⟨2, 143, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num : Nat.Prime (6 * 147 - 1)) hnp
  · exact absurd (by norm_num : Nat.Prime (6 * 148 - 1)) hnp
  · exact ⟨2, 147, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 147, by norm_num, by norm_num, by norm_num⟩
