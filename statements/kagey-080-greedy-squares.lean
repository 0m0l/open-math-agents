import Mathlib

/-!
LeftToSolve kagey-080-greedy-squares
Source: https://peterkagey.com/problems/080/
Credit: @asieke

A unit grid square is named by the integer coordinates of its lower left corner.
-/

namespace OMA.S_kagey_080_greedy_squares

/-- Two grid squares share a full edge. -/
def ShareEdge (p q : ℤ × ℤ) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

/-- The number of full edges that the square `c` shares with squares of `S`. -/
noncomputable def contacts (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : ℕ :=
  {p : ℤ × ℤ | p ∈ S ∧ ShareEdge c p}.ncard

/-- `T` is obtained from `S` by adding one new square whose number of shared edges with `S`
is the largest possible among all squares not in `S`. -/
def GreedyStep (S T : Finset (ℤ × ℤ)) : Prop :=
  ∃ c, c ∉ S ∧ (∀ d, d ∉ S → contacts S d ≤ contacts S c) ∧ T = insert c S

/-- Figures obtained from one unit square by finitely many greedy steps. -/
inductive Reachable : Finset (ℤ × ℤ) → Prop
  | start : Reachable {(0, 0)}
  | step {S T : Finset (ℤ × ℤ)} : Reachable S → GreedyStep S T → Reachable T

/-- Equality up to translation, rotation and reflection of the grid.  The eight linear parts
are the four signed diagonal maps and the four signed coordinate exchanges. -/
def Congruent (S T : Finset (ℤ × ℤ)) : Prop :=
  ∃ σ τ u v : ℤ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    (T = S.image (fun p => (σ * p.1 + u, τ * p.2 + v)) ∨
     T = S.image (fun p => (σ * p.2 + u, τ * p.1 + v)))

/-- The congruence classes of reachable figures with exactly `n` squares. -/
def figureClasses (n : ℕ) : Set (Set (Finset (ℤ × ℤ))) :=
  {C | ∃ S, Reachable S ∧ S.card = n ∧ C = {T | Congruent S T}}

/-- The explicit count: divisors `d` of `n` with `d ^ 2 ≤ n`, plus divisors `d ≥ 2` of `n + 1`
with `d ^ 2 ≤ n + 1`, plus the sum of `⌊(b - r) / 2⌋ + 1` over `3 ≤ b < n` for which the
remainder `r` of `n` modulo `b` satisfies `1 ≤ r ≤ b - 2`. -/
def formula (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => d ^ 2 ≤ n)).card +
  ((n + 1).divisors.filter (fun d => 2 ≤ d ∧ d ^ 2 ≤ n + 1)).card +
  ∑ b ∈ (Finset.Ico 3 n).filter (fun b => 1 ≤ n % b ∧ n % b + 2 ≤ b), ((b - n % b) / 2 + 1)

/-- For each positive `n`, the number of distinct greedy figures with exactly `n` squares,
up to translation, rotation and reflection, is `formula n`. -/
theorem main : ∀ (n : ℕ) (hn : 0 < n), (figureClasses n).encard = (formula n : ℕ∞) := by
  sorry

end OMA.S_kagey_080_greedy_squares
