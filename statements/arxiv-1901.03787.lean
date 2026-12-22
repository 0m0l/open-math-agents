import Mathlib.Data.Finsupp.Order

namespace OMA.S_arxiv_1901_03787

/-- Admissible bracket exponents from Section 4.1. Index zero here denotes ξ₂. -/
def Admissible (p : ℕ) (w : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) : Prop :=
  ∀ i, w.1 i ≤ p - 1

/-- The monomial u lies above v when moving exponents from left to right takes u to v. -/
def Above (u v : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) : Prop :=
  ∃ moved : ℕ →₀ ℕ, (∀ i, moved i ≤ u.1 i) ∧ v.1 = u.1 - moved ∧
    v.2 = u.2 + moved

/-- Lemma 4.13. Fill each left exponent up to p - 1, conserving the total at each index. -/
theorem main : ∀ (p : ℕ) (w : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)), Admissible p w →
    let c := (w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _)
    let top := (c, w.2 - (c - w.1))
    Admissible p top ∧ Above top w ∧
      ∀ x, Admissible p x → Above x w → Above top x := by sorry

end OMA.S_arxiv_1901_03787
