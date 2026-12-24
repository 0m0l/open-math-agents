import Mathlib

namespace OMA.S_mo_257921

open MeasureTheory Filter
open scoped ENNReal

/-- The compatible classical Laver tables in backwards coordinates (B∞).
At level n, i in [0,2^n) denotes the original entry 2^n-i.
Reduction gives the bonding maps and ensures each finite square is closed.
The last two laws are the two cases of the original cyclic successor rule. -/
structure ClassicalTables where
  T : ℕ → ℕ → ℕ
  ld : ∀ x y z, T x (T y z) = T (T x y) (T x z)
  red : ∀ x y n, T x y % 2^n = T (x % 2^n) (y % 2^n)
  wrap : ∀ n : ℕ, T 0 (2^n-1) = 2^n-1
  pred : ∀ x n : ℕ, x+1 < 2^n → T (x+1) (2^n-1) = x

/-- The algebraic formulation in the question's Note. Coordinates are
x n = (-1 - originalCoordinate n) mod 2^n. Thus the original product
with column 2^m is non-top exactly when the reversed entry is nonzero.
The measure is carried on coherent sequences inside the product. -/
def inducedThreads (B : ClassicalTables) : Set (ℕ → ℕ) :=
  {x | ∀ m : ℕ, ∃ n : ℕ, m < n ∧ B.T (x n + 1) (2^n - 2^m) ≠ 0}

theorem main : ∀ (B : ClassicalTables) (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    (coh : ∀ᵐ x ∂μ, ∀ n m : ℕ, n ≤ m → x m % 2^n = x n)
    (unif : ∀ n i : ℕ, i < 2^n → μ {x | x n = i} = (2:ℝ≥0∞)⁻¹ ^ n),
    μ (inducedThreads B) = 0 := by sorry

end OMA.S_mo_257921
