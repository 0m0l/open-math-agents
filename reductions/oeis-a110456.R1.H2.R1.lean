import OMAReductions.R_oeis_a110456_R1

namespace OMA.R_oeis_a110456_R1_H2_R1

open OMA.S_oeis_a110456

/-- Verifies `a(n) ≠ 0` across all admissible `1 ≤ n ≤ 16` via explicit duplicate-free positive partitions with prime decimal concatenations (`[2], [3], [1,3], [2,3], [7], [5,3], [7,3], [11], [13], [11,3], [3,13]`) and an upper bound `concat l ≤ 10^(l.sum)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 16 → a n = 0 → (n = 1 ∨ (3 ∣ n ∧ 3 < n))

/-- Remaining open partition sums `16 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → a n = 0 → (n = 1 ∨ (3 ∣ n ∧ 3 < n))

theorem main : H1 → H2 → OMA.R_oeis_a110456_R1.H2 := by
  intro h1 h2 n hn ha0
  by_cases hle : n ≤ 16
  · exact h1 n hn hle ha0
  · exact h2 n (by omega) ha0

end OMA.R_oeis_a110456_R1_H2_R1
