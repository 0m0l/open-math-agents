import OMAStatements.S_oeis_a335139

/-!
# Reduction of OEIS A335139

The target makes three independent claims about the partial sums:

1. `∀ N, ∃ n ≥ N, 0 < partialSum n` — the partial sums are positive **infinitely often**.
2. `∀ N, ∃ n ≥ N, partialSum n < 0` — and negative **infinitely often**.
3. `∀ n, 0 < n → |partialSum n| < Real.sqrt n` — a **sublinear growth bound** on every partial sum.

These are logically independent in each pairing: positivity infinitely often does not give negativity infinitely often
(and conversely); the oscillation statements say nothing about the magnitude bound; and the magnitude bound certainly
does not force sign changes. So the conjunction splits into three separately attackable statements — two oscillation
claims and one growth estimate — and `main` regroups them.
-/

namespace OMA.R_oeis_a335139_R1

open OMA.S_oeis_a335139

/-- The partial sums are positive infinitely often. -/
def H1 : Prop := ∀ N : ℕ, ∃ n ≥ N, 0 < partialSum n

/-- The partial sums are negative infinitely often. -/
def H2 : Prop := ∀ N : ℕ, ∃ n ≥ N, partialSum n < 0

/-- Every partial sum is bounded by `sqrt n` in absolute value. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → |(partialSum n : ℝ)| < Real.sqrt n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a335139.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a335139_R1
