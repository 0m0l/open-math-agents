import OMAReductions.R_Erdos1052_erdos_1052_R48
import Mathlib

/-!
# Bounded prime support from the exponent of 2

The 2-adic balance in Maciejewski, arXiv:2605.20475v2, §1.1,
gives at least one unit of valuation for each odd component.
-/

namespace OMA.R_Erdos1052_erdos_1052_R48_H2_R1

/-- The exact 2-adic budget and the resulting bound on total prime count. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 ∧
    n.primeFactors.card ≤ n.factorization 2 + 2

/-- A uniform bound on the exponent of 2 in a unitary perfect number. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R48.H2 := by
  intro hbudget ⟨A, hA⟩
  exact ⟨A + 2, fun n hn => (hbudget n hn).2.trans (Nat.add_le_add_right (hA n hn) 2)⟩

end OMA.R_Erdos1052_erdos_1052_R48_H2_R1
