import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1

-- Reduction Erdos208.erdos_208.parts.i.R1.H2.R1.H2.R1 of step Erdos208.erdos_208.parts.i.R1.H2.R1.H2
-- Credit: @EN1AK

/-!
# The literature frontier for the squarefree power-gap core

If `x = t * m` in the block statement, then `x` has order `m ^ k` and the request `d ≤ m`
has order `x ^ (1 / k)`.  Classical squarefree-gap estimates with exponent `1 / 5` therefore
cover exactly the finite initial range `k ≤ 5`; improving the statement for any `k ≥ 6` is part of
the open Erdős problem.  This reduction records that genuine mathematical division without
claiming any of the open exponents.

`H1` is the known-exponent range and `H2` is the remaining open range.  The main proof is an
exhaustive split on `k`; no numerical bound or squarefree-gap estimate is hidden in `main`.
-/

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1

/-- The range covered by squarefree gap bounds with exponent at most `1 / 5`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
          ∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d

/-- The open range, requiring arbitrarily small power gaps. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
          ∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H2 := by
  intro known hopen k hk
  by_cases hk5 : k ≤ 5
  · exact known k hk hk5
  · exact hopen k (by omega)

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1
