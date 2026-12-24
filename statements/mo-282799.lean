import Mathlib

namespace OMA.S_mo_282799

open Matrix

/-- On a finite-dimensional real symplectic vector space `(ℝⁿ, Ω)` with a linear symplectic
action of a finite group `K`, there always exists a `K`-invariant `Ω`-compatible complex
structure `J`, i.e., `J² = -1`, `J` commutes with the `K`-action, `Jᵀ Ω J = Ω`, and
`Ω J` is symmetric positive definite. -/
theorem main : ∀ (n : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ),
    Ωᵀ = -Ω → IsUnit Ω.det →
    ∀ (K : Type) [Group K] [Fintype K] (ρ : K →* Matrix (Fin n) (Fin n) ℝ),
    (∀ k : K, (ρ k)ᵀ * Ω * ρ k = Ω) →
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J * J = -1 ∧
      (∀ k : K, J * ρ k = ρ k * J) ∧
      Jᵀ * Ω * J = Ω ∧
      (Ω * J).PosDef := by
  sorry

end OMA.S_mo_282799
