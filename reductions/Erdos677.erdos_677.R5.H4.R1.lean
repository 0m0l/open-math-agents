import OMAReductions.R_Erdos677_erdos_677_R5

-- Reduction Erdos677.erdos_677.R5.H4.R1 of step Erdos677.erdos_677.R5.H4
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`R5.H4`, open interior): LinearShift-`C2`/`C3`/`C4` split

Splits `Erdos677.erdos_677.R5.H4` into:
* `H1`: LinearShift `C2` slice (`432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k`).
* `H2`: LinearShift `C3` slice (`1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k`).
* `H3`: LinearShift `C4` slice (`16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k`).
* `H4`: Remaining complement.
-/

namespace OMA.R_Erdos677_erdos_677_R5_H4_R1

/-- LinearShift `C2` slice (`432 ≤ k`, `m ≤ n + 2k`, `k ^ 8 < m + k`). -/
def H1 : Prop :=
  ∀ m n k : ℕ, 432 ≤ k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    m ≤ n + 2 * k → k ^ 8 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- LinearShift `C3` slice (`1720 ≤ k`, `m ≤ n + 3k`, `k ^ 10 < m + k`). -/
def H2 : Prop :=
  ∀ m n k : ℕ, 1720 ≤ k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    m ≤ n + 3 * k → k ^ 10 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- LinearShift `C4` slice (`16416 ≤ k`, `m ≤ n + 4k`, `k ^ 12 < m + k`). -/
def H3 : Prop :=
  ∀ m n k : ℕ, 16416 ≤ k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    m ≤ n + 4 * k → k ^ 12 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining complement after removing `C2`, `C3`, and `C4`. -/
def H4 : Prop :=
  ∀ m n k : ℕ, 0 < k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R5.H4 := by
  intro h1 h2 h3 h4 m n k hk hmn hm5 hn5 hr3 hcrt
  by_cases hc2 : 432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k
  · exact h1 m n k hc2.1 hmn hm5 hn5 hr3 hcrt hc2.2.1 hc2.2.2
  · by_cases hc3 : 1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k
    · exact h2 m n k hc3.1 hmn hm5 hn5 hr3 hcrt hc3.2.1 hc3.2.2
    · by_cases hc4 : 16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k
      · exact h3 m n k hc4.1 hmn hm5 hn5 hr3 hcrt hc4.2.1 hc4.2.2
      · exact h4 m n k hk hmn hm5 hn5 hr3 hcrt hc2 hc3 hc4

end OMA.R_Erdos677_erdos_677_R5_H4_R1
