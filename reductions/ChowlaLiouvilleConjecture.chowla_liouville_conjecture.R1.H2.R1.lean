import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℤ` Cleared-Denominator Reduction of Two-Point Chowla's Conjecture

Reduces `OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H2`
(`(1 / N) * ∑_{n=1}^N λ(n) λ(n + d) → 0` for every `d ≥ 1`) completely out of `Filter.Tendsto`,
`nhds 0`, `ℝ`, and division into a pure integer inequality: for every `d ≥ 1` and `m ≥ 1`,
eventually `m * |∑ n ∈ Icc 1 N, λ(n) * λ(n + d)| ≤ N`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (m : ℤ) * |∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d)| ≤ (N : ℤ)) →
  (
    ∀ d : ℕ, 1 ≤ d →
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d) : ℝ)) / (N : ℝ))
        Filter.atTop (nhds 0)
  )

def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (m : ℤ) * |∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d)| ≤ (N : ℤ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1
