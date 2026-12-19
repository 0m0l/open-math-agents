import Mathlib

open MeasureTheory

namespace OMA.S_mo_195198

private def position (steps : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, steps j

/-- Paths whose first exit from the interval is on the indicated side. -/
private def exits (n : ℕ) (side : ℤ) : Set (ℕ → ℤ) :=
  {steps | ∃ t : ℕ, (n : ℤ) ≤ side * position steps t ∧
    ∀ s : ℕ, s < t → (position steps s).natAbs < n}

private noncomputable def walkLaw (p : PMF ℤ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

/-- MathOverflow 195198. One asymmetric step law has equal exit probabilities
at the two barriers for every sufficiently large barrier distance. -/
theorem main :
    ∃ p : PMF ℤ, p.support.Finite ∧ (∃ z : ℤ, p z ≠ p (-z)) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        walkLaw p (exits n 1) = walkLaw p (exits n (-1)) := by
  sorry

end OMA.S_mo_195198
