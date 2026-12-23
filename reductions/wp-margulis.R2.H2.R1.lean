import OMAReductions.R_wp_margulis_R2

/-!
Splits `wp-margulis.R2.H2` (diffuse Cartan-ergodic probability measures on `SL_k(ℝ) / SL_k(ℤ)`,
`3 ≤ k`) into the rank-two base case `k = 3` (`SL_3`) and higher rank `4 ≤ k`.
-/

open MeasureTheory OMA.S_wp_margulis Set

namespace OMA.R_wp_margulis_R2_H2_R1

/-- Diffuse Cartan-ergodic measure classification for `SL_3(ℝ) / SL_3(ℤ)` (`k = 3`). -/
def H1 : Prop :=
  ∀ μ : @Measure (LatticeSpace 3) (borel _),
    IsProbabilityMeasure μ →
    (∀ a : SL 3, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ x : LatticeSpace 3, μ {y | ∃ a : SL 3, IsPositiveDiagonal a ∧ a • x = y} = 0) →
    IsHomogeneous μ

/-- Diffuse Cartan-ergodic measure classification for `SL_k(ℝ) / SL_k(ℤ)` (`4 ≤ k`). -/
def H2 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ μ : @Measure (LatticeSpace k) (borel _),
    IsProbabilityMeasure μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ x : LatticeSpace k, μ {y | ∃ a : SL k, IsPositiveDiagonal a ∧ a • x = y} = 0) →
    IsHomogeneous μ

theorem main : H1 → H2 → OMA.R_wp_margulis_R2.H2 := by
  intro h1 h2 k hk μ hprob hinv herg hdiff
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 μ hprob hinv herg hdiff
  · exact h2 k (by omega) μ hprob hinv herg hdiff

end OMA.R_wp_margulis_R2_H2_R1
