import OMAReductions.R_oeis_a356379_R1

open OMA.S_oeis_a356379

-- The first expulsion moves 2 to the left edge. Every subsequent shuffle
-- keeps it there and reads every other position from a positive column.
private theorem two_at_edge (n i : ℕ) : row (n + 1) i = 2 ↔ i = 0 := by
  induction n generalizing i with
  | zero =>
    simp [row]
  | succ n ih =>
    rw [row]
    split
    · split
      · change row (n + 1) (i / 2) = 2 ↔ i = 0
        rw [ih]
        omega
      · change row (n + 1) (n + 1 + 1 + i / 2) = 2 ↔ i = 0
        rw [ih]
        omega
    · rw [ih]
      omega

theorem OMA.solution : OMA.R_oeis_a356379_R1.H2 := by
  intro n
  cases n with
  | zero => decide
  | succ n => exact fun h => (Nat.succ_ne_zero n) ((two_at_edge n (n + 1)).mp h)
