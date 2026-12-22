import OMAReductions.R_oeis_a320574_R1_H2_R1

/-!
# Reduction oeis-a320574.R1.H2.R1.H1.R1: board size 4 vs board size 5

The parent treats the two small board sizes `3 < n < 6` on which a half-turn-symmetric
placement need not produce four new distances. That two-point family splits into
exact size `n = 4` (H1) and exact size `n = 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a320574_R1_H2_R1_H1_R1

open OMA.S_oeis_a320574

/-- Half-turn-symmetric placements on a board of size exactly 4 are not optimal. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 4 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

/-- Half-turn-symmetric placements on a board of size exactly 5 are not optimal. -/
def H2 : Prop :=
  ∀ n : ℕ, n = 5 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H2_R1.H1 := by
  intro h4 h5 n hn3 hn6 σ hσ
  have : n = 4 ∨ n = 5 := by omega
  rcases this with h | h
  · exact h4 n h σ hσ
  · exact h5 n h σ hσ

end OMA.R_oeis_a320574_R1_H2_R1_H1_R1
