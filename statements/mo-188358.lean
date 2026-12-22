import Mathlib

/-!
# Radon-type transform along translated circles is not injective
Source: https://mathoverflow.net/questions/188358

The asker considers a one-parameter family of maps `F_t : R^n -> R` and the data
`I(t, z) = integral of f over the fibre F_t^{-1}{z}` for all `t >= 0`, `z`, and asks under which
conditions on the family `(F_t)` the density `f` (smooth, compactly supported) is determined.

We show that curvature of the fibres together with a full one-parameter family of levels is not
enough: for `n = 2` and `F_t(p) = |p - t e_1|` (so the fibres are all circles centred on the
`x`-axis, with every centre `t e_1`, `t >= 0`), there is a smooth compactly supported, nonzero
density `f` all of whose fibre integrals (with respect to one-dimensional Hausdorff measure, i.e.
arc length) vanish. Hence `f` is not determined by `I`. (The obstruction: every circle is
symmetric under reflection in the `x`-axis and `f` is odd under that reflection.)
-/

namespace OMA.S_mo_188358

open MeasureTheory

theorem main : ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
    (∃ p, f p ≠ 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ,
      ∫ p in (fun p : EuclideanSpace ℝ (Fin 2) => ‖p - t • EuclideanSpace.single 0 (1 : ℝ)‖) ⁻¹' {z},
        f p ∂μH[1] = 0 := by
  sorry

end OMA.S_mo_188358
