import Mathlib.Topology.Homotopy.Path

/-!
# Equality of the Robbin-Salamon pair Maslov index and the concatenated-loop Maslov index

Source: https://mathoverflow.net/questions/326980

Given the Robbin-Salamon Maslov index `μ(λ₀, λ₁)` for a pair of paths in the Lagrangian
Grassmannian `L(2n)` and the McDuff-Salamon loop Maslov index `μ'(γ)` (agreeing via
`μ'(γ) = μ(γ, const_p)` for loops `γ` based at `p`), the asker asks whether two paths
`λ₀, λ₁` sharing both endpoints (`λ₀(a) = λ₁(a) = p` and `λ₀(b) = λ₁(b) = q`) satisfy
`μ(λ₀, λ₁) = μ'(λ₀ * λ₁⁻¹)`.

This statement formalizes the affirmative proof from the Robbin-Salamon axioms (homotopy
invariance relative to endpoints, catenation additivity, vanishing on the diagonal `μ(γ, γ) = 0`,
and agreement with the loop Maslov index `μ'(γ) = μ(γ, Path.refl p)`):
1. `μ(λ₀, λ₁) = μ'(λ₀.trans λ₁.symm)`.
2. Reversal / antisymmetry: `μ(λ₀.symm, λ₁.symm) = -μ(λ₀, λ₁)` and `μ'(λ₀.trans λ₁.symm) = -μ'(λ₁.trans λ₀.symm)` (and `μ(λ₁, λ₀) = -μ(λ₀, λ₁)`).

Credit: @yhay81

Not stated: explicit construction of the Robbin-Salamon crossing form or verification of the
axioms on the Lagrangian Grassmannian `L(2n)`.
-/

namespace OMA.S_mo_326980

/-- Axioms of a Robbin-Salamon pair Maslov index on a topological space `X`. -/
structure RobbinSalamonIndex (X : Type*) [TopologicalSpace X] where
  mu : ∀ {p q : X}, Path p q → Path p q → ℤ
  homotopic : ∀ {p q : X} {α₀ α₁ β₀ β₁ : Path p q},
    α₀.Homotopic α₁ → β₀.Homotopic β₁ → mu α₀ β₀ = mu α₁ β₁
  trans : ∀ {p q r : X} (α₁ β₁ : Path p q) (α₂ β₂ : Path q r),
    mu (α₁.trans α₂) (β₁.trans β₂) = mu α₁ β₁ + mu α₂ β₂
  diag : ∀ {p q : X} (γ : Path p q), mu γ γ = 0

theorem main :
    ∀ (X : Type) [TopologicalSpace X] (M : RobbinSalamonIndex X)
      (muLoop : ∀ {p : X}, Path p p → ℤ),
      (∀ {p : X} (γ : Path p p), muLoop γ = M.mu γ (Path.refl p)) →
      ∀ (p q : X) (γ₀ γ₁ : Path p q),
        M.mu γ₀ γ₁ = muLoop (γ₀.trans γ₁.symm) ∧
        M.mu γ₀.symm γ₁.symm = -M.mu γ₀ γ₁ ∧
        M.mu γ₁ γ₀ = -M.mu γ₀ γ₁ := by
  sorry

end OMA.S_mo_326980
