import Mathlib

/-!
# OEIS A078527: maximally two-constrained self-trapping walks

Source: https://oeis.org/A078527
Credit: Hugo Pfoertner

The walks start at `(0, 0)` with a fixed step to `(1, 0)` and never revisit a
vertex. Each decision before the final vertex has two or three unvisited neighbors,
and the final vertex has none. The conjecture gives the maximum number of
choices with exactly two unvisited neighbors among such walks of length `n`.
-/

namespace OMA.S_oeis_a078527

/-- The four nearest neighbors of a square-lattice vertex. -/
def neighbors (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)}

/-- The neighbors of the current vertex that the walk has yet to visit. -/
def free (walk : ℕ → ℤ × ℤ) (i : ℕ) : Finset (ℤ × ℤ) :=
  neighbors (walk i) \ ((Finset.range (i + 1)).image walk)

/-- A self-trapping walk starting east, with two or three choices at every later step. -/
def Admissible (n : ℕ) (walk : ℕ → ℤ × ℤ) : Prop :=
  walk 0 = (0, 0) ∧ walk 1 = (1, 0) ∧
  (∀ i < n, walk (i + 1) ∈ free walk i) ∧
  (∀ i : ℕ, 1 ≤ i → i < n → 2 ≤ (free walk i).card ∧ (free walk i).card ≤ 3) ∧
  free walk n = ∅

/-- Count the noninitial decisions with exactly two choices. -/
def constrained (n : ℕ) (walk : ℕ → ℤ × ℤ) : ℕ :=
  ((Finset.Ico 1 n).filter fun i => (free walk i).card = 2).card

/-- The square-root expression is the attained maximum. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    IsGreatest {m : ℕ | ∃ walk, Admissible n walk ∧ constrained n walk = m}
      (n - Nat.sqrt (4 * n + 1) - 2) := by
  sorry

end OMA.S_oeis_a078527
