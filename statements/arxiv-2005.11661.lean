import Mathlib.Analysis.Complex.Basic

/-!
# Eigenvalue bounds for the linearised Boussinesq system with temperature damping

Source: arXiv:2005.11661 (Lai, Wu and Zhong, on the stabilizing effect of temperature on
buoyancy-driven fluids), the proposition on the roots of the characteristic equation
`λ² + aλ + b = 0` with `a = ηξ₁² + νξ₂²` and `b = νηξ₁²ξ₂² + ξ₁²/|ξ|²`, parts (a) and (b):
in the region `S₁ = {b ≥ (3/16)a²}` both roots have real part at most `-a/4`, and in the region
`S₂ = {b < (3/16)a²}` the roots are real, one at most `-(3/4)a` and the other in
`[-a/2, -b/a]`.
Credit: @yhay81

Conventions. `ν, η > 0` are the viscosity and thermal diffusivity, `ξ = (ξ₁, ξ₂) ≠ 0` is the
frequency variable and `|ξ|² = ξ₁² + ξ₂²`; `λ` is a complex root.

Stated here: (a) if `b ≥ (3/16)a²`, every root `λ` has `Re λ ≤ -a/4`; (b) if `b < (3/16)a²`,
every root is real and satisfies `Re λ ≤ -(3/4)a` or `-a/2 ≤ Re λ ≤ -b/a`.

Not stated: the sharper bound `Re λ₁ ≤ -a/2` for the root `λ₁` in part (a), the remaining
parts of the proposition, and the decay estimates and main theorems of the paper.
-/

namespace OMA.S_arxiv_2005_11661

/-- Bounds on the roots of `λ² + aλ + b = 0` in the regions `S₁` and `S₂`. -/
theorem main : ∀ (ν η ξ₁ ξ₂ : ℝ), 0 < ν → 0 < η → (ξ₁, ξ₂) ≠ (0, 0) → ∀ lam : ℂ,
    lam ^ 2 + ((η * ξ₁ ^ 2 + ν * ξ₂ ^ 2 : ℝ) : ℂ) * lam +
      ((ν * η * ξ₁ ^ 2 * ξ₂ ^ 2 + ξ₁ ^ 2 / (ξ₁ ^ 2 + ξ₂ ^ 2) : ℝ) : ℂ) = 0 →
    (3 / 16 * (η * ξ₁ ^ 2 + ν * ξ₂ ^ 2) ^ 2 ≤ ν * η * ξ₁ ^ 2 * ξ₂ ^ 2 + ξ₁ ^ 2 / (ξ₁ ^ 2 + ξ₂ ^ 2) →
      lam.re ≤ -(η * ξ₁ ^ 2 + ν * ξ₂ ^ 2) / 4) ∧
    (ν * η * ξ₁ ^ 2 * ξ₂ ^ 2 + ξ₁ ^ 2 / (ξ₁ ^ 2 + ξ₂ ^ 2) < 3 / 16 * (η * ξ₁ ^ 2 + ν * ξ₂ ^ 2) ^ 2 →
      lam.im = 0 ∧
      (lam.re ≤ -(3 / 4) * (η * ξ₁ ^ 2 + ν * ξ₂ ^ 2) ∨
        (-(η * ξ₁ ^ 2 + ν * ξ₂ ^ 2) / 2 ≤ lam.re ∧
          lam.re ≤ -(ν * η * ξ₁ ^ 2 * ξ₂ ^ 2 + ξ₁ ^ 2 / (ξ₁ ^ 2 + ξ₂ ^ 2)) /
            (η * ξ₁ ^ 2 + ν * ξ₂ ^ 2)))) := by
  sorry

end OMA.S_arxiv_2005_11661
