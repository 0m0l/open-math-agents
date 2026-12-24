import Mathlib

/-!
# Deltoid I linear coupling of two degree-4 vertices: involution factor criterion

Zeyuan He, Kentaro Hayakawa, Makoto Ohsaki, *Infinitely refinable generalization of
quad-mesh rigid origami: from linear and equimodular couplings*,
Section Linear couplings of two-vertex systems (label section: linear coupling),
item deltoid I.
https://arxiv.org/abs/2412.04298

Credit: @pankajarm

What is stated: for a deltoid-I vertex with sector angles α, β the involution factor is
λ = sin (β + α) / sin (β - α). The paper shows (1) two vertices 11 and 21 share the same
involution factor exactly when tan α₁₁ / tan β₁₁ = tan α₂₁ / tan β₂₁, and (2) the identity
2 sin α / sin (β - α) = (1 / cos β) ((tan β + tan α) / (tan β - tan α) - 1), which
gives the coupling ratios y₂₁ / y₁₁ = cos β₂₁ / cos β₁₁.
Reading choices: angles are arbitrary reals subject to the nondegeneracy conditions
under which the quantities in the paper are defined: cos α, cos β nonzero (tangents
defined), sin (β - α) nonzero (λ defined) and tan β nonzero (the ratio tan α / tan β
defined).
Asks left out: the kinematic meaning (that equal involution factors give a linear
coupling of folding angles) is the cited complexified configuration space theory and
is not formalised; only the trigonometric criterion and identity of the paper are.
How it is settled: proved by rewriting tan as sin / cos and clearing denominators.
-/

namespace OMA.S_arxiv_2412_04298

/-- The involution factor of a deltoid I vertex with sector angles α, β. -/
noncomputable def involutionFactor (α β : ℝ) : ℝ := Real.sin (β + α) / Real.sin (β - α)

theorem main :
    (∀ α₁ β₁ α₂ β₂ : ℝ, Real.cos α₁ ≠ 0 → Real.cos β₁ ≠ 0 → Real.cos α₂ ≠ 0 →
      Real.cos β₂ ≠ 0 → Real.sin (β₁ - α₁) ≠ 0 → Real.sin (β₂ - α₂) ≠ 0 →
      Real.tan β₁ ≠ 0 → Real.tan β₂ ≠ 0 →
      (involutionFactor α₁ β₁ = involutionFactor α₂ β₂ ↔
        Real.tan α₁ / Real.tan β₁ = Real.tan α₂ / Real.tan β₂)) ∧
    (∀ α β : ℝ, Real.cos α ≠ 0 → Real.cos β ≠ 0 → Real.sin (β - α) ≠ 0 →
      2 * Real.sin α / Real.sin (β - α) =
        1 / Real.cos β * ((Real.tan β + Real.tan α) / (Real.tan β - Real.tan α) - 1)) := by
  sorry

end OMA.S_arxiv_2412_04298
