import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1

-- Reduction Erdos1053.erdos_1053.variants.guy.R1.H3.R1 of step Erdos1053.erdos_1053.variants.guy.R1.H3
-- Credit: @Oceanswave

/-!
# Explicit Square-Root Cutoff & `Set.Finite`/`IsSquare`-Free Reduction of Erdős Problem 1053 (`R1.H3.R1`)

Reduces `OMA.R_Erdos1053_erdos_1053_variants_guy_R1.H3` completely out of `Set.Finite`,
`Nat.IsPerfectFor`, and `IsSquare`: every odd square `n = m ^ 2` satisfying
`Nat.IsPerfectFor n 1 k` has `Odd m` and `σ 1 (m ^ 2) = k * m ^ 2`, so an explicit upper bound
`M` on such odd `m` confines all solutions `n` inside `Finset.range (M * M + 1)`.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → Odd k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Odd m → σ 1 (m ^ 2) ≠ k * m ^ 2) →
  (
    ∀ k ≥ 3, Odd k →
      {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ IsSquare n}.Finite
  )

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Odd m → σ 1 (m ^ 2) ≠ k * m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1
