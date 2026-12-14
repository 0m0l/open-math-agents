import Mathlib

/-!
# A singular boundary image of a holomorphic curve

Source: https://mathoverflow.net/questions/439385

This answers the first bullet, which asks about the regularity of the boundary
image. An injective holomorphic curve can have a boundary image that admits no
regular differentiable parametrization at a point, even with the smooth totally
real boundary condition ℝ² in ℂ². The parametrized map itself is smooth.

We use the closed upper half-plane, punctured at `I` in the interior and at `1`
on the boundary. Its manifold boundary consists of its points with imaginary
part zero. The two components of `realPlane` have imaginary part zero, and its
tangent spaces are this same real vector plane. The condition on `I • w`
states total reality in the standard complex structure. A regular local `C¹`
chart of the boundary image at zero would have a nonzero derivative there.
-/

namespace OMA.S_mo_439385

open Filter
open scoped ContDiff Topology

def puncturedHalfPlane : Set ℂ :=
  {z | 0 ≤ z.im ∧ z ≠ 1 ∧ z ≠ Complex.I}

def boundary : Set ℂ :=
  {z | z ∈ puncturedHalfPlane ∧ z.im = 0}

def realPlane : Set (ℂ × ℂ) :=
  {w | w.1.im = 0 ∧ w.2.im = 0}

theorem main :
    ∃ u : ℂ → ℂ × ℂ,
      ContDiff ℂ ∞ u ∧ Function.Injective u ∧ Set.MapsTo u boundary realPlane ∧
      (∀ w : ℂ × ℂ, w ∈ realPlane → Complex.I • w ∈ realPlane → w = 0) ∧
      (0 : ℂ × ℂ) ∈ u '' boundary ∧
      ∀ (γ : ℝ → ℂ × ℂ) (v : ℂ × ℂ),
        γ 0 = 0 → HasDerivAt γ v 0 → (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ u '' boundary) →
        v = 0 := by
  sorry

end OMA.S_mo_439385
