import OMAReductions.R_Erdos950_erdos_950_parts_i_R1

-- Reduction Erdos950.erdos_950.parts.i.R1.H2.R1 of step Erdos950.erdos_950.parts.i.R1.H2
-- Credit: @EN1AK

/-!
The two bounds have different quantifier shapes and require different prime-distribution
inputs.  We separate the eventual lower bound from the infinitely-often upper bound, so each
can be attacked independently without carrying the other as an assumption.
-/

namespace OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1

/-- The reciprocal prime-offset sum is eventually at least `1 - 1 / m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / (m : ℚ) ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ)

/-- The reciprocal prime-offset sum is at most `1 + 1 / m` along an unbounded subsequence. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) ≤ 1 + 1 / (m : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_i_R1.H2 := by
  intro lower upper
  exact ⟨lower, upper⟩

end OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1
