import OMAReductions.R_Erdos234_erdos_234_R1

-- Reduction Erdos234.erdos_234.R1.H2.R1 of step Erdos234.erdos_234.R1.H2
-- Credit: @EN1AK

/-!
# Separation of the rational Cauchy and local continuity cores

The two conjuncts in the parent step are independent analytic inputs.  The first
asserts Cauchy convergence of the empirical distribution function at every
nonnegative rational threshold.  The second gives the small-window bounds
needed for continuity at every nonnegative real threshold.  Keeping them as
separate steps does not change either assertion or the parent statement.
-/

namespace OMA.R_Erdos234_erdos_234_R1_H2_R1

open Real Set
open scoped NNReal Classical

/-- Cauchy convergence at all nonnegative rational thresholds. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
    |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
     (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
      1 / (k : ℝ)

/-- Eventual small-window bounds at every nonnegative real threshold. -/
def H2 : Prop :=
  ∀ c : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ) + 1 / (m : ℝ))).card : ℝ) / (N : ℝ) -
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < max 0 ((c : ℝ) - 1 / (m : ℝ)))).card : ℝ) / (N : ℝ) ≤
      1 / (k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos234_erdos_234_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos234_erdos_234_R1_H2_R1
