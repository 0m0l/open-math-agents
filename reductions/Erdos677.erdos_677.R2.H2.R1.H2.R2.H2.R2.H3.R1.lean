import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`8 ≤ k`): split into `k = 8`, `8016 ≤ k ∧ n ≤ 2 ^ 32`, and remaining `9 ≤ k`

Splits `Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3` (`8 ≤ k`, `m ≥ n + k`) into:
* `H1`: `k = 8`.
* `H2`: `8016 ≤ k ∧ n ≤ 2 ^ 32`.
* `H3`: `9 ≤ k ∧ (k < 8016 ∨ 2 ^ 32 < n)`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1

/-- Length `k = 8`. -/
def H1 : Prop :=
  ∀ m n : ℕ, m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

/-- Regime `8016 ≤ k` and `n ≤ 2 ^ 32`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 8016 ≤ k → n ≤ 2 ^ 32 → m ≥ n + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining `9 ≤ k` regime (`k < 8016 ∨ 2 ^ 32 < n`). -/
def H3 : Prop :=
  ∀ m n k : ℕ, 9 ≤ k → (k < 8016 ∨ 2 ^ 32 < n) → m ≥ n + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 m n k hk hmn
  by_cases hk8 : k = 8
  · subst hk8
    exact h1 m n hmn
  · by_cases hbox : 8016 ≤ k ∧ n ≤ 2 ^ 32
    · exact h2 m n k hbox.1 hbox.2 hmn
    · exact h3 m n k (by omega) (by omega) hmn

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1
