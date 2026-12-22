import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3 of step Erdos677.erdos_677.R2.H2.R1.H2
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`6 ≤ k`): split into `k = 6`, `k = 7`, and `8 ≤ k`

Splits `Erdos677.erdos_677.R2.H2.R1.H2` (`6 ≤ k`, `m ≥ n + k`) into:
* `H1`: `k = 6`.
* `H2`: `k = 7`.
* `H3`: `8 ≤ k`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3

/-- Length `k = 6`. -/
def H1 : Prop :=
  ∀ m n : ℕ, m ≥ n + 6 → Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

/-- Length `k = 7`. -/
def H2 : Prop :=
  ∀ m n : ℕ, m ≥ n + 7 → Finset.lcmInterval m 7 ≠ Finset.lcmInterval n 7

/-- Lengths `8 ≤ k`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 8 ≤ k → m ≥ n + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1.H2 := by
  intro h1 h2 h3 m n k hk hmn
  by_cases hk6 : k = 6
  · subst hk6
    exact h1 m n hmn
  · by_cases hk7 : k = 7
    · subst hk7
      exact h2 m n hmn
    · exact h3 m n k (by omega) hmn

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3
