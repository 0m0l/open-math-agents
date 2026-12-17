import OMAReductions.R_oeis_a285797_R1
import Mathlib

open OMA.S_oeis_a285797

private instance (a : ℕ) : Decidable (IsOddDistinctPrimeProduct a) := by
  unfold IsOddDistinctPrimeProduct
  infer_instance

/-- Search for one eligible summand and test its complement for each integer from 58 to 300. -/
private theorem boundedDecomposition :
    ∀ n : Fin 301, 57 < n.val → ∃ a : Fin 301,
      a.val ≤ n.val ∧ IsOddDistinctPrimeProduct a.val ∧
        IsOddDistinctPrimeProduct (n.val - a.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a285797_R1.H1 := by
  intro n hn h57
  obtain ⟨a, ha, h₁, h₂⟩ := boundedDecomposition ⟨n, by omega⟩ h57
  exact ⟨a.val, n - a.val, h₁, h₂, (Nat.add_sub_of_le ha).symm⟩
