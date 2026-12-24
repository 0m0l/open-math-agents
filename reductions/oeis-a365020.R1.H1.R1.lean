import OMAReductions.R_oeis_a365020_R1

/-
  Every integer k with 78 ≤ k ≤ 140 is a sum of seven positive fifth
  powers, by an explicit witness.  The leftover claims are that this
  continues through 250, and then for every k > 250.
-/

namespace OMA.R_oeis_a365020_R1_H1_R1

open OMA.S_oeis_a365020

private theorem isTerm_of (k : ℕ) (y : Fin 7 → ℕ)
    (hpos : ∀ i, 0 < y i) (hs : k ^ 5 = ∑ i, y i ^ 5) : IsTerm k :=
  ⟨y, hpos, hs⟩

private theorem mid {k : ℕ} (h1 : 78 ≤ k) (h2 : k ≤ 140) : IsTerm k := by
  interval_cases k
  · exact isTerm_of 78 ![9, 15, 15, 33, 57, 63, 66] (by decide) (by decide)
  · exact isTerm_of 79 ![12, 17, 31, 31, 40, 52, 76] (by decide) (by decide)
  · exact isTerm_of 80 ![1, 31, 36, 42, 46, 62, 72] (by decide) (by decide)
  · exact isTerm_of 81 ![2, 6, 14, 26, 49, 58, 76] (by decide) (by decide)
  · exact isTerm_of 82 ![3, 7, 9, 21, 53, 67, 72] (by decide) (by decide)
  · exact isTerm_of 83 ![2, 24, 28, 51, 53, 60, 75] (by decide) (by decide)
  · exact isTerm_of 84 ![1, 10, 28, 38, 46, 63, 78] (by decide) (by decide)
  · exact isTerm_of 85 ![2, 10, 14, 23, 39, 71, 76] (by decide) (by decide)
  · exact isTerm_of 86 ![3, 9, 9, 11, 62, 66, 76] (by decide) (by decide)
  · exact isTerm_of 87 ![2, 17, 35, 47, 48, 73, 75] (by decide) (by decide)
  · exact isTerm_of 88 ![5, 6, 31, 33, 50, 59, 84] (by decide) (by decide)
  · exact isTerm_of 89 ![4, 25, 37, 43, 46, 59, 85] (by decide) (by decide)
  · exact isTerm_of 90 ![3, 18, 18, 42, 45, 57, 87] (by decide) (by decide)
  · exact isTerm_of 91 ![1, 3, 7, 30, 31, 49, 90] (by decide) (by decide)
  · exact isTerm_of 92 ![1, 10, 27, 50, 63, 69, 82] (by decide) (by decide)
  · exact isTerm_of 93 ![8, 10, 14, 29, 56, 70, 86] (by decide) (by decide)
  · exact isTerm_of 94 ![8, 20, 34, 40, 42, 73, 87] (by decide) (by decide)
  · exact isTerm_of 95 ![2, 38, 47, 58, 65, 76, 79] (by decide) (by decide)
  · exact isTerm_of 96 ![3, 6, 25, 30, 37, 50, 95] (by decide) (by decide)
  · exact isTerm_of 97 ![4, 12, 19, 45, 65, 76, 86] (by decide) (by decide)
  · exact isTerm_of 98 ![3, 25, 39, 48, 61, 72, 90] (by decide) (by decide)
  · exact isTerm_of 99 ![20, 34, 35, 44, 50, 60, 96] (by decide) (by decide)
  · exact isTerm_of 100 ![5, 24, 31, 33, 37, 51, 99] (by decide) (by decide)
  · exact isTerm_of 101 ![3, 16, 39, 46, 72, 75, 90] (by decide) (by decide)
  · exact isTerm_of 102 ![3, 12, 15, 36, 39, 87, 90] (by decide) (by decide)
  · exact isTerm_of 103 ![13, 14, 15, 60, 75, 76, 90] (by decide) (by decide)
  · exact isTerm_of 104 ![1, 2, 5, 54, 59, 63, 100] (by decide) (by decide)
  · exact isTerm_of 105 ![2, 9, 26, 40, 64, 76, 98] (by decide) (by decide)
  · exact isTerm_of 106 ![1, 15, 19, 31, 76, 79, 95] (by decide) (by decide)
  · exact isTerm_of 107 ![1, 5, 18, 28, 46, 53, 106] (by decide) (by decide)
  · exact isTerm_of 108 ![4, 28, 30, 42, 60, 86, 98] (by decide) (by decide)
  · exact isTerm_of 109 ![4, 30, 61, 64, 74, 81, 95] (by decide) (by decide)
  · exact isTerm_of 110 ![6, 18, 26, 44, 74, 82, 100] (by decide) (by decide)
  · exact isTerm_of 111 ![9, 27, 35, 41, 53, 81, 105] (by decide) (by decide)
  · exact isTerm_of 112 ![4, 36, 52, 66, 66, 94, 94] (by decide) (by decide)
  · exact isTerm_of 113 ![1, 8, 59, 60, 68, 85, 102] (by decide) (by decide)
  · exact isTerm_of 114 ![3, 15, 15, 24, 54, 72, 111] (by decide) (by decide)
  · exact isTerm_of 115 ![3, 19, 22, 71, 85, 88, 97] (by decide) (by decide)
  · exact isTerm_of 116 ![1, 14, 46, 50, 82, 95, 98] (by decide) (by decide)
  · exact isTerm_of 117 ![1, 2, 9, 39, 41, 59, 116] (by decide) (by decide)
  · exact isTerm_of 118 ![1, 8, 32, 74, 78, 95, 100] (by decide) (by decide)
  · exact isTerm_of 119 ![1, 27, 39, 77, 84, 88, 103] (by decide) (by decide)
  · exact isTerm_of 120 ![3, 5, 31, 54, 57, 62, 118] (by decide) (by decide)
  · exact isTerm_of 121 ![18, 19, 32, 66, 91, 91, 104] (by decide) (by decide)
  · exact isTerm_of 122 ![2, 12, 18, 38, 90, 100, 102] (by decide) (by decide)
  · exact isTerm_of 123 ![27, 33, 33, 51, 54, 75, 120] (by decide) (by decide)
  · exact isTerm_of 124 ![3, 30, 37, 46, 69, 94, 115] (by decide) (by decide)
  · exact isTerm_of 125 ![9, 26, 39, 45, 64, 96, 116] (by decide) (by decide)
  · exact isTerm_of 126 ![2, 26, 35, 36, 54, 58, 125] (by decide) (by decide)
  · exact isTerm_of 127 ![3, 6, 7, 9, 31, 109, 112] (by decide) (by decide)
  · exact isTerm_of 128 ![1, 19, 46, 49, 63, 105, 115] (by decide) (by decide)
  · exact isTerm_of 129 ![2, 45, 72, 76, 82, 101, 111] (by decide) (by decide)
  · exact isTerm_of 130 ![3, 10, 62, 82, 93, 104, 106] (by decide) (by decide)
  · exact isTerm_of 131 ![2, 39, 69, 80, 87, 102, 112] (by decide) (by decide)
  · exact isTerm_of 132 ![2, 10, 31, 84, 91, 99, 115] (by decide) (by decide)
  · exact isTerm_of 133 ![4, 25, 49, 50, 86, 96, 123] (by decide) (by decide)
  · exact isTerm_of 134 ![6, 30, 64, 80, 98, 104, 112] (by decide) (by decide)
  · exact isTerm_of 135 ![4, 28, 31, 34, 46, 107, 125] (by decide) (by decide)
  · exact isTerm_of 136 ![3, 10, 12, 13, 81, 100, 127] (by decide) (by decide)
  · exact isTerm_of 137 ![1, 45, 60, 62, 73, 97, 129] (by decide) (by decide)
  · exact isTerm_of 138 ![6, 20, 30, 56, 94, 114, 118] (by decide) (by decide)
  · exact isTerm_of 139 ![2, 5, 18, 28, 59, 107, 130] (by decide) (by decide)
  · exact isTerm_of 140 ![1, 6, 24, 25, 53, 112, 129] (by decide) (by decide)

/-- Every integer k with 140 < k ≤ 250 is a term of A365020. -/
def H1 : Prop :=
  ∀ k : ℕ, 140 < k → k ≤ 250 → IsTerm k

/-- Every integer k > 250 is a term of A365020. -/
def H2 : Prop :=
  ∀ k : ℕ, 250 < k → IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a365020_R1.H1 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 140 k with hgt | hle
  · rcases Nat.lt_or_ge 250 k with hgt2 | hle2
    · exact h2 k hgt2
    · exact h1 k hgt hle2
  · exact mid hk hle

end OMA.R_oeis_a365020_R1_H1_R1
