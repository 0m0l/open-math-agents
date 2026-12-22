import Mathlib

/-!
# First integrals of the external magnetic trajectory

Katherine Zhiyuan Zhang, *Magnetic confinement at a boundary approximates specular reflection*,
conservation of the squared speed and equation (4.4) in the proof of Lemma 4.1.
https://arxiv.org/abs/2002.04804

For the external-field-only trajectory (4.1) at the left boundary, the magnetic potential is
Ψ(NX). The squared speed and the sum of this potential with the second velocity component
are constant on the trajectory interval.
-/

namespace OMA.S_arxiv_2002_04804

noncomputable def gamma (v₁ v₂ : ℝ) : ℝ := Real.sqrt (1 + v₁ ^ 2 + v₂ ^ 2)

theorem main : ∀ (a b N : ℝ) (X V₁ V₂ Ψ : ℝ → ℝ),
    (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ Ψ (N * X s)) →
    (∀ s ∈ Set.Icc a b,
      HasDerivAt X (V₁ s / gamma (V₁ s) (V₂ s)) s) →
    (∀ s ∈ Set.Icc a b,
      HasDerivAt V₁ (V₂ s / gamma (V₁ s) (V₂ s) * (N * deriv Ψ (N * X s))) s) →
    (∀ s ∈ Set.Icc a b,
      HasDerivAt V₂ (-(V₁ s / gamma (V₁ s) (V₂ s)) * (N * deriv Ψ (N * X s))) s) →
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      V₁ s ^ 2 + V₂ s ^ 2 = V₁ t ^ 2 + V₂ t ^ 2 ∧
      Ψ (N * X s) - Ψ (N * X t) = V₂ t - V₂ s := by
  sorry

end OMA.S_arxiv_2002_04804
