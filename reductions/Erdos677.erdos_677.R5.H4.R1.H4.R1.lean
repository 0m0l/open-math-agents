import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1

-- Reduction Erdos677.erdos_677.R5.H4.R1.H4.R1 of step Erdos677.erdos_677.R5.H4.R1.H4
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`R5.H4.R1.H4`, open interior): single-prime cubic corridor split

Splits `Erdos677.erdos_677.R5.H4.R1.H4` into:
* `H1`: Single-prime cubic corridor slice (`26 ≤ k`, `n + k ≤ k ^ 3`, and
  `∃ p, p.Prime ∧ p ≤ k ∧ Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)`).
* `H2`: Remaining complement.
-/

namespace OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1

/-- Single-prime cubic corridor slice for `single_prime_corridor_kill_cubic`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 0 < k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    26 ≤ k → n + k ≤ k ^ 3 →
    (∃ p : ℕ, p.Prime ∧ p ≤ k ∧ Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining open interior after removing the single-prime cubic corridor slice. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 0 < k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    ¬ (26 ≤ k ∧ n + k ≤ k ^ 3 ∧
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R5_H4_R1.H4 := by
  intro h1 h2 m n k hk hmn hm5 hn5 hr3 hcrt hc2 hc3 hc4
  by_cases hcor : 26 ≤ k ∧ n + k ≤ k ^ 3 ∧
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)
  · exact h1 m n k hk hmn hm5 hn5 hr3 hcrt hc2 hc3 hc4 hcor.1 hcor.2.1 hcor.2.2
  · exact h2 m n k hk hmn hm5 hn5 hr3 hcrt hc2 hc3 hc4 hcor

end OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1
