import Mathlib

/-!
# Explicit solution for the linearized damped vorticity

Jinlu Li, Xing Wu, and Weipeng Zhu, *Global smooth solutions of the damped
Boussinesq equations with a class of large initial data*, Section 3,
the explicit vorticity formulas in Cases 1 and 2.
https://arxiv.org/abs/1909.08360

At each spatial point, the linear vorticity equation is a scalar ODE in each
component. Its forcing coefficient is ∂₁Θ₀ in two dimensions and the
corresponding component of (∂₂Θ₀, -∂₁Θ₀, 0) in three dimensions.
Both the equal and unequal damping rates are included.
-/

namespace OMA.S_arxiv_1909_08360

noncomputable def vorticityFormula (ν lam w₀ forcing t : ℝ) : ℝ :=
  Real.exp (-ν * t) * w₀ +
    if ν = lam then t * Real.exp (-ν * t) * forcing
    else forcing / (ν - lam) * (Real.exp (-lam * t) - Real.exp (-ν * t))

theorem main : ∀ (ν lam : ℝ), 0 < ν → 0 < lam →
    ∀ (w₀ forcing : ℝ) (W : ℝ → ℝ), W 0 = w₀ →
    (∀ t ∈ Set.Ici 0, HasDerivWithinAt W
      (forcing * Real.exp (-lam * t) - ν * W t) (Set.Ici 0) t) →
    ∀ t ∈ Set.Ici 0, W t = vorticityFormula ν lam w₀ forcing t := by
  sorry

end OMA.S_arxiv_1909_08360
