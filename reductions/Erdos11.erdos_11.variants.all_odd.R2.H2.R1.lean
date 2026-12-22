import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R2

-- Reduction Erdos11.erdos_11.variants.all_odd.R2.H2.R1 of step Erdos11.erdos_11.variants.all_odd.R2.H2
-- Credit: @EN1AK

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1

/-!
Hercher's published computation verifies the representation for every odd `n < 2 ^ 50`.
The first hypothesis isolates the portion of that known finite result needed here, while
the second is precisely the still-open tail beyond the computed range.
-/

/-- The published finite verification, restricted to the range not already covered by `H1`
of the parent reduction. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 24 ≤ n → n < 2 ^ 50 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- The open tail beyond Hercher's verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 50 ≤ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R2.H2 := by
  intro h1 h2 n hn h24
  by_cases h : n < 2 ^ 50
  · exact h1 n hn h24 h
  · exact h2 n hn (Nat.le_of_not_gt h)

end OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1
