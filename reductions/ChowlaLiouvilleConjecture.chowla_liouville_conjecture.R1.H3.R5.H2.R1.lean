import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H2

/-!
# Bertrand Weighted-Average Contraction from Window Smoothing to Single-Prime Scale Invariance

Reduces the open prime-window smoothing conjecture
`ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H2` to single-prime scale
invariance of odd-order Cesàro Liouville correlations, eliminating the double-window quantifiers
`L, H₁, L', H₂` and `1/p`-weighted prime sums:

* `H1`: for any sequence `F : ℕ → ℝ` and any Bertrand-length prime window `(H₁, H₂]`
  (`1 ≤ H₁`, `2 * H₁ ≤ H₂`), eventual `ε`-stability `|F N - F (N / p)| ≤ ε` at each prime
  `p ∈ (H₁, H₂]` implies eventual `ε`-closeness of `F N` to its `1/p`-weighted average over
  `p ∈ (H₁, H₂]`.
* `H2`: single-prime scale invariance `|A(N) - A(N / p)| ≤ ε` eventually for every even `k`,
  strictly increasing positive shift tuple `g : Fin k → ℕ`, and prime `p`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R1

/-- Bertrand weighted-average contraction: pointwise eventual `ε`-stability across a nonempty prime
window `(H₁, H₂]` (`1 ≤ H₁`, `2 * H₁ ≤ H₂`) transfers to the `1/p`-weighted prime average. -/
def H1 : Prop :=
  ∀ (F : ℕ → ℝ) (H₁ H₂ : ℕ) (ε : ℝ),
    1 ≤ H₁ → 2 * H₁ ≤ H₂ →
    (∀ p : ℕ, p.Prime → H₁ < p → p ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |F N - F (N / p)| ≤ ε) →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |F N -
        (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, F (N / p) / (p : ℝ)) /
          (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ))| ≤ ε

/-- Single-prime scale invariance of odd-order Cesàro Liouville correlations. -/
def H2 : Prop :=
  ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ p : ℕ, p.Prime → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ) -
          (∑ n ∈ Finset.Icc 1 (N / p), (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / ((N / p : ℕ) : ℝ)| ≤ ε

theorem main :
    H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.H2 := by
  intro h1 h2 k hk g hg hpos ε hε
  refine ⟨1, fun H₁ hH₁ => ⟨2 * H₁, fun H₂ hH₂ => ?_⟩⟩
  let F : ℕ → ℝ := fun N =>
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ)
  exact h1 F H₁ H₂ ε hH₁ hH₂ (fun p hp _ _ => h2 k hk g hg hpos p hp ε hε)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R1
