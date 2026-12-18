import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Obstructions for finding a volume form for a given flow

Source: https://mathoverflow.net/questions/327765

Given a smooth (C¹) vector field X on ℝⁿ and a reference positive volume density ρ₀ > 0
(representing the volume form Ω₀ = ρ₀ dx₁ ∧ ⋯ ∧ dxₙ), the Ω₀-divergence of X is
  div_{Ω₀}(X)(x) = (Dρ₀(x)(X x)) / ρ₀(x) + ∑ i, ∂ᵢ(Xᵢ)(x).

For any C¹ function u : ℝⁿ → ℝ, the rescaled volume form Ω = e^{-u} Ω₀ is invariant under
the flow of X (i.e. div(e^{-u} ρ₀ X) = 0) if and only if u solves the cohomological equation
  Du(x)(X x) = div_{Ω₀}(X)(x)   for all x ∈ ℝⁿ.
Consequently, X admits a C¹ positive invariant volume density ρ > 0 on ℝⁿ if and only if
the cohomological equation Du(X) = div_{Ω₀}(X) has a C¹ solution u : ℝⁿ → ℝ.
-/

open scoped BigOperators

namespace OMA.S_mo_327765

/-- Euclidean divergence of a vector field X : ℝⁿ → ℝⁿ at x. -/
noncomputable def euclidDiv {n : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y => X y i) x (Pi.single i 1)

/-- The Ω₀-divergence of a vector field X with respect to a positive volume density ρ₀. -/
noncomputable def volDiv {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (X : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ ρ₀ x (X x) / ρ₀ x + euclidDiv X x

/-- Invariance of a volume density ρ > 0 under the flow of X: the Lie derivative
ℒ_X(ρ dx) = (Dρ(X) + ρ div X) dx vanishes identically. -/
def IsInvariantDensity {n : ℕ} (ρ : (Fin n → ℝ) → ℝ)
    (X : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x : Fin n → ℝ, fderiv ℝ ρ x (X x) + ρ x * euclidDiv X x = 0

/-- Equivalence between X-invariance of Ω = e^{-u} Ω₀ and the cohomological equation
Xu = div_{Ω₀}(X), and existence of a C¹ positive invariant volume density. -/
theorem main :
    ∀ {n : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (ρ₀ : (Fin n → ℝ) → ℝ),
      (∀ x, DifferentiableAt ℝ ρ₀ x) →
      (∀ x, 0 < ρ₀ x) →
      (∀ u : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ u x) →
        (IsInvariantDensity (fun x => Real.exp (-u x) * ρ₀ x) X ↔
          ∀ x, fderiv ℝ u x (X x) = volDiv ρ₀ X x)) ∧
      ((∃ ρ : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ ρ x) ∧ (∀ x, 0 < ρ x) ∧
          IsInvariantDensity ρ X) ↔
        (∃ u : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ u x) ∧
          ∀ x, fderiv ℝ u x (X x) = volDiv ρ₀ X x)) := by
  sorry

end OMA.S_mo_327765
