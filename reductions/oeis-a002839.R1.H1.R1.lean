import OMAReductions.R_oeis_a002839_R1

open Filter
open OMA.S_oeis_a002839
namespace OMA.R_oeis_a002839_R1_H1_R1

/-- Even case of `oeis-a002839.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n →
    (k : ℝ) * (4 : ℝ) ^ n ≤
      ((k : ℝ) + 1) * (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
        (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ))

/-- Odd case of `oeis-a002839.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n →
    (k : ℝ) * (4 : ℝ) ^ n ≤
      ((k : ℝ) + 1) * (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
        (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a002839_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_oeis_a002839_R1_H1_R1
