import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`9 ≤ k`, `k < 8016 ∨ 2 ^ 32 < n`): regime split (`erdos_677_rest_split`)

Splits `Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3` into:
* `H1`: `9 ≤ k < 8016` and `n ≤ 2 ^ 32`.
* `H2`: `9 ≤ k < 8016` and `2 ^ 32 < n`.
* `H3`: `8016 ≤ k` and `2 ^ 32 < n`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1

/-- Regime `9 ≤ k < 8016` and `n ≤ 2 ^ 32`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 9 ≤ k → k < 8016 → n ≤ 2 ^ 32 → m ≥ n + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Regime `9 ≤ k < 8016` and `2 ^ 32 < n`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 9 ≤ k → k < 8016 → 2 ^ 32 < n → m ≥ n + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Regime `8016 ≤ k` and `2 ^ 32 < n`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 8016 ≤ k → 2 ^ 32 < n → m ≥ n + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1.H3 := by
  intro h1 h2 h3 m n k hk9 hrest hmn
  by_cases hk : k < 8016
  · by_cases hn : n ≤ 2 ^ 32
    · exact h1 m n k hk9 hk hn hmn
    · exact h2 m n k hk9 hk (by omega) hmn
  · exact h3 m n k (by omega) (by omega) hmn

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1
