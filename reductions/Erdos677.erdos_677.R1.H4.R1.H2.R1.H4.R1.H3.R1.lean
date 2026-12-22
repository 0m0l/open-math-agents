import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1

-- Reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H3.R1 of step Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H3
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`432 ≤ k`, `m ≤ n + 2k`): LinearShift-`C2` split

Splits `Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H3` into:
* `H1`: `k ^ 8 < m + k` (direct `LinearShift` `C2` target).
* `H2`: `m + k ≤ k ^ 8`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-- LinearShift `C2` regime (`432 ≤ k`, `m ≤ n + 2k`, `k ^ 8 < m + k`). -/
def H1 : Prop :=
  ∀ k m n : ℕ, 432 ≤ k → n + k ≤ m → 324 * k ≤ m → m ≤ n + 2 * k → k ^ 8 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Complement (`m + k ≤ k ^ 8`). -/
def H2 : Prop :=
  ∀ k m n : ℕ, 432 ≤ k → n + k ≤ m → 324 * k ≤ m → m ≤ n + 2 * k → m + k ≤ k ^ 8 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 k m n hk hmn hm324 hle
  by_cases hgt : k ^ 8 < m + k
  · exact h1 k m n hk hmn hm324 hle hgt
  · exact h2 k m n hk hmn hm324 hle (by omega)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H3_R1
