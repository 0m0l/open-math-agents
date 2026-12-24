import Mathlib.Algebra.Ring.Basic

namespace OMA.S_arxiv_2103_10117

-- Section 4.1, the six identities immediately preceding Lemma 4.2.
-- The inverse g₂inv is taken in the e₂ corner.
theorem main :
    ∀ {R : Type*} [Ring R] (e₁ e₂ v₁₂ v₂₁ w₁₂ w₂₁ g₁ g₂ g₂inv : R),
    v₁₂ * e₂ = v₁₂ → e₂ * v₂₁ = v₂₁ →
    g₂inv * g₂ = e₂ → g₂ * g₂inv = e₂ →
    g₂ = e₂ + v₂₁ * v₁₂ → w₁₂ = v₁₂ * g₂inv → w₂₁ = g₂inv * v₂₁ →
    g₁ = e₁ - w₁₂ * g₂ * w₂₁ →
    w₁₂ * g₂ * w₂₁ = e₁ - g₁ ∧
    v₁₂ * w₂₁ = e₁ - g₁ ∧
    w₁₂ * v₂₁ = e₁ - g₁ ∧
    v₂₁ * v₁₂ = g₂ - e₂ ∧
    g₂ * w₂₁ * v₁₂ = g₂ - e₂ ∧
    v₂₁ * w₁₂ * g₂ = g₂ - e₂ := by sorry

end OMA.S_arxiv_2103_10117
