import Mathlib

/-!
# OEIS A133575: Vertices of non-degenerate classical transportation polytopes

Source: https://oeis.org/A133575 (lefttosolve: https://lefttosolve.com/p/oeis-a133575)

Given positive real marginals `r : Fin m → ℝ` and `c : Fin n → ℝ` with `∑ i, r i = ∑ j, c j`,
the classical `m × n` transportation polytope is
`P(r, c) = { X : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ X i j ∧ ∀ i, ∑ j, X i j = r i ∧ ∀ j, ∑ i, X i j = c j }`.
It is non-degenerate if no proper nonempty subsets `I ⊂ Fin m`, `J ⊂ Fin n` satisfy
`∑ i ∈ I, r i = ∑ j ∈ J, c j` (equivalently, every vertex has `m + n - 1` positive entries).

As proved by De Loera, Kim, Onn, and Santos (2009), "Graphs of Transportation Polytopes",
the number of vertices (extreme points) of any non-degenerate `m × n` classical transportation
polytope is a multiple of `Nat.gcd m n`.
-/

namespace OMA.S_oeis_a133575

/-- The classical `m × n` transportation polytope with row sums `r` and column sums `c`. -/
def TransportationPolytope {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  { X | (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = r i) ∧ (∀ j, ∑ i, X i j = c j) }

/-- Marginals `(r, c)` define a non-degenerate classical transportation polytope if all row and
column sums are strictly positive, their totals agree, and no proper nonempty subsets
`I ⊂ Fin m`, `J ⊂ Fin n` have equal partial sums `∑ i ∈ I, r i = ∑ j ∈ J, c j`. -/
def IsNonDegenerate {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧
  (∀ j, 0 < c j) ∧
  (∑ i, r i = ∑ j, c j) ∧
  (∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
    I.Nonempty → I ≠ Finset.univ → J.Nonempty → J ≠ Finset.univ →
    ∑ i ∈ I, r i ≠ ∑ j ∈ J, c j)

/-- The set of vertices (extreme points) of any non-degenerate `m × n` classical transportation
polytope (`m, n > 0`) is finite and its cardinality is a multiple of `Nat.gcd m n`. -/
theorem main :
    ∀ {m n : ℕ}, 0 < m → 0 < n →
      ∀ (r : Fin m → ℝ) (c : Fin n → ℝ),
        IsNonDegenerate r c →
        ∃ V : Finset (Matrix (Fin m) (Fin n) ℝ),
          (V : Set (Matrix (Fin m) (Fin n) ℝ)) =
            (TransportationPolytope r c).extremePoints ℝ ∧
          Nat.gcd m n ∣ V.card := by
  sorry

end OMA.S_oeis_a133575
