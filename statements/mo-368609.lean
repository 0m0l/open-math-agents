import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-!
# An obstruction to deducing smooth dependence from existence
Source: https://mathoverflow.net/questions/368609
The author clarifies that the power nonlinearity is a stand-in for a
general argument. We address that general question.

For a concrete variant take the first positive radial Dirichlet mode g
on the ball with eigenvalue λ, and the smooth nonlinearity
f(x,u)=(λ+1)u-(u-g(x))³. For each t>0 there are positive bounded radial
solutions by the sub/supersolution theorem: zero and a sufficiently
large constant are barriers. One may iterate radially and the forcing
at u=0 is strictly positive in the interior. This existence input does
not supply a differentiable selection.

Write the equation F(u)+(t-1)M u=0 between Banach spaces, e.g. Dirichlet
C^{2,α} to Cᵅ with M the inclusion. Here F=(-Δ-λ)(u-g)+(u-g)³. E(u) pairs
F(u) against u-g, so by Rayleigh it dominates J(u)=∫(u-g)⁴. Thus the
only possible value at 1 is g. Pair with φ(v)=∫g v, which annihilates
F'(g) but not M g. We prove that no differentiable selection is
possible, even locally. The estimate quantifies the obstruction when
|φ(F(u))| ≤ K ‖u-g‖³, as in this example. This does not claim
degeneracy for the special pure-power equation.
-/

open Filter
open scoped Topology
namespace OMA.S_mo_368609

theorem main : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (M L : X →L[ℝ] Y)
    (g : X) (φ : Y →L[ℝ] ℝ) (E J : X → ℝ) (K : ℝ),
    (∀ x, F x = 0 → E x = 0) → (∀ x, J x ≤ E x) →
    (∀ x, x ≠ g → 0 < J x) → HasFDerivAt F L g →
    (∀ x, φ (L x) = 0) → φ (M g) ≠ 0 →
    (∀ x, |φ (F x)| ≤ K * ‖x-g‖^3) →
    (∀ u : ℝ → X, (∀ᶠ t in 𝓝 1, F (u t) + (t-1) • M (u t) = 0) →
      u 1 = g ∧ ¬ DifferentiableAt ℝ u 1) ∧
    (∀ (t : ℝ) x, F x + (t-1) • M x = 0 →
      |t-1| * |φ (M x)| ≤ K * ‖x-g‖^3) := by
  sorry

end OMA.S_mo_368609
