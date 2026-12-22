import OMAReductions.R_oeis_a328078_R1

/-!
# Reduction oeis-a328078.R1.H3.R1 of step oeis-a328078.R1.H3

The step asks for Barker's order-12 linear recurrence for the number of regions `a n`
of Conant's dissection. We split it through the discrete Euler formula for the wall graph.

The walls of `grid n` form a plane graph whose vertices are lattice points and whose edges
are the drawn unit segments. Every drawn segment starts at an existing wall (the pen is
down from the boundary), so this graph is connected, and its bounded faces are exactly the
regions counted by `a n`. Euler's formula then gives `a n = E - V + 1`, where `E` counts
drawn unit edges and `V` counts lattice points on a drawn edge (`wallEdges` and
`wallVertices`; `eulerCount n := E - V + 1`). Only the hypotheses may be declared in a
reduction file, so these three counts are written inline with `let`.

* `H1`: for every `n`, `(a n : ℤ)` equals the Euler count of `grid n` (topology / graph theory).
* `H2`: the Euler count satisfies the order-12 recurrence for `n > 12` (pure combinatorics of
  the wall pattern, no connected components involved).

Both were checked numerically for `n ≤ 16` (the values 1, 2, 3, 5, 9, 15, 27, 48, 91, ...
agree with OEIS A328078). `main` rewrites every `a (n - k)` through `H1` and closes with `H2`.
-/

namespace OMA.R_oeis_a328078_R1_H3_R1

open OMA.S_oeis_a328078

/-- Discrete Euler formula: the number of regions after `n` generations equals
`wallEdges n - wallVertices n + 1`. -/
def H1 : Prop :=
  let eulerCount : ℕ → ℤ := fun n =>
    let wallEdges : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n)).filter
          (fun p => (grid n).vertical p.1 p.2 = true)).card +
        ((Finset.range (side n) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).horizontal p.1 p.2 = true)).card
    let wallVertices : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).vertical p.1 p.2 = true ∨
            (0 < p.2 ∧ (grid n).vertical p.1 (p.2 - 1) = true) ∨
            (grid n).horizontal p.1 p.2 = true ∨
            (0 < p.1 ∧ (grid n).horizontal (p.1 - 1) p.2 = true))).card
    (wallEdges : ℤ) - (wallVertices : ℤ) + 1
  ∀ n : ℕ, (a n : ℤ) = eulerCount n

/-- The Euler count of the wall graph satisfies Barker's order-12 recurrence beyond index 12. -/
def H2 : Prop :=
  let eulerCount : ℕ → ℤ := fun n =>
    let wallEdges : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n)).filter
          (fun p => (grid n).vertical p.1 p.2 = true)).card +
        ((Finset.range (side n) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).horizontal p.1 p.2 = true)).card
    let wallVertices : ℕ :=
      ((Finset.range (side n + 1) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).vertical p.1 p.2 = true ∨
            (0 < p.2 ∧ (grid n).vertical p.1 (p.2 - 1) = true) ∨
            (grid n).horizontal p.1 p.2 = true ∨
            (0 < p.1 ∧ (grid n).horizontal (p.1 - 1) p.2 = true))).card
    (wallEdges : ℤ) - (wallVertices : ℤ) + 1
  let eulerRecurrenceAt : ℕ → Prop := fun n =>
    eulerCount n = 2 * eulerCount (n-1) + 2 * eulerCount (n-2) - 6 * eulerCount (n-3)
      + 7 * eulerCount (n-4) - 4 * eulerCount (n-5) - 12 * eulerCount (n-6)
      + 20 * eulerCount (n-7) - 12 * eulerCount (n-8) + 12 * eulerCount (n-10)
      - 16 * eulerCount (n-11) + 8 * eulerCount (n-12)
  ∀ n : ℕ, 12 < n → eulerRecurrenceAt n

theorem main : H1 → H2 → OMA.R_oeis_a328078_R1.H3 := by
  intro h1 h2 n hn
  have e := h1
  have r := h2 n hn
  simp only [H1] at e
  simp only at r
  unfold recurrenceAt
  rw [e n, e (n-1), e (n-2), e (n-3), e (n-4), e (n-5), e (n-6), e (n-7), e (n-8),
    e (n-10), e (n-11), e (n-12)]
  exact r

end OMA.R_oeis_a328078_R1_H3_R1
