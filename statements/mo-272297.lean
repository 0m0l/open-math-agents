import Mathlib

/-!
Source: https://mathoverflow.net/questions/272297
Credit: @Kay0k1

Conditional lower bound k2 >= k1 for a configuration action factoring through the level-k1 Johnson quotient on a generating set. Proves propagation to the generated group; does not establish geometric factorization.
-/

namespace OMA.S_mo_272297

theorem main :
  ∀ (G Q H : Type) [Group G] [Group Q] [Group H] (q : G →* Q)
    (ρ : ℕ → G →* H) (k₁ k₂ : ℕ) (φ : G) (S : Set G),
    Subgroup.closure S = ⊤ → (∃ t : Q →* H,
      ∀ y ∈ S, ρ k₁ y = t (q y)) → q φ = 1 →
    (∀ n, ρ n φ = 1 → n ≤ k₂) → k₁ ≤ k₂ := by
  sorry

end OMA.S_mo_272297
