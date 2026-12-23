import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section
namespace OMA.S_mo_184964
namespace RealZeros

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Supports (n : ℕ) := Fin n → Finset (Fin n → ℕ)
variable {n : ℕ}

abbrev Index (S : Supports n) := Σ i, ↥(S i)
abbrev Coeff (S : Supports n) := Index S → ℝ

def law (S : Supports n) (v : Index S → ℝ≥0) : Measure (Coeff S) :=
  Measure.pi (fun a : Index S => gaussianReal 0 (v a))

def system (S : Supports n) (c : Coeff S) (x : Point n) : Point n :=
  fun i => ∑ a : ↥(S i), c ⟨i,a⟩ * ∏ b : Fin n, x b ^ (a.val b)

def count (S : Supports n) (c : Coeff S) : ℕ∞ :=
  {x | system S c x = 0}.encard

def eps (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)

/-- A test on a fixed tuple. Its only coefficient constraints are linear slabs. -/
def test (S : Supports n) {k : ℕ} (x : Fin k → Point n) (m t : ℕ) : Set (Coeff S) :=
  {c | ‖x‖ < (m : ℝ) ∧
    (∀ i j, i ≠ j → eps m < dist (x i) (x j)) ∧
    ‖fun i => system S c (x i)‖ < eps t}

end RealZeros
open RealZeros

/-- Exact survival function for every number of equations, supports and variances.
The scan may use any dense enumeration, in particular all rational tuples.
The extended count also covers systems with infinitely many real zeros. -/
theorem main : ∀ (n : ℕ) (S : Supports n) (v : Index S → ℝ≥0)
    (k : ℕ) (q : ℕ → Fin k → Point n), DenseRange q →
    MeasurableSet {c | (k : ℕ∞) ≤ RealZeros.count S c} ∧
    law S v {c | (k : ℕ∞) ≤ RealZeros.count S c} =
      ⨆ m : ℕ, ⨅ t : ℕ, ⨆ l : ℕ, law S v (⋃ j ≤ l, test S (q j) m t) := by sorry

end OMA.S_mo_184964
