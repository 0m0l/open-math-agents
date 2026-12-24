import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1

-- Reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H4.R1 of step Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H4
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`29 ≤ k`, `324k ≤ m`, open interior): LinearShift-`C3`/`C4` split

Splits `Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H4` into:
* `H1`: LinearShift `C3` slice (`1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k`).
* `H2`: LinearShift `C4` slice (`16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k`).
* `H3`: Remaining complement.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-- LinearShift `C3` slice (`1720 ≤ k`, `m ≤ n + 3k`, `k ^ 10 < m + k`). -/
def H1 : Prop :=
  ∀ k m n : ℕ, 1720 ≤ k → n + k ≤ m → 324 * k ≤ m →
    5 * k < 4 * n → m + k < 3 * (n + k) → (k < 432 ∨ n + 2 * k < m) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    m ≤ n + 3 * k → k ^ 10 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- LinearShift `C4` slice (`16416 ≤ k`, `m ≤ n + 4k`, `k ^ 12 < m + k`). -/
def H2 : Prop :=
  ∀ k m n : ℕ, 16416 ≤ k → n + k ≤ m → 324 * k ≤ m →
    5 * k < 4 * n → m + k < 3 * (n + k) → (k < 432 ∨ n + 2 * k < m) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    m ≤ n + 4 * k → k ^ 12 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining complement after removing `C3` and `C4`. -/
def H3 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
    5 * k < 4 * n → m + k < 3 * (n + k) → (k < 432 ∨ n + 2 * k < m) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 k m n hk29 hmn hm324 hn5 hr3 hnotc2 hcrt
  by_cases hc3 : 1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k
  · exact h1 k m n hc3.1 hmn hm324 hn5 hr3 hnotc2 hcrt hc3.2.1 hc3.2.2
  · by_cases hc4 : 16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k
    · exact h2 k m n hc4.1 hmn hm324 hn5 hr3 hnotc2 hcrt hc4.2.1 hc4.2.2
    · exact h3 k m n hk29 hmn hm324 hn5 hr3 hnotc2 hcrt hc3 hc4

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1
