import Mathlib

/-!
# Asymptotic comparison for negative-feedback biological ODEs and failure in 3D

Source: https://mathoverflow.net/questions/330432
Credit: @dr-jun

What is stated: for the two-dimensional biological negative-feedback system
`x1' = a - f(x2) x1`, `x2' = b x1 - c x2` with `a, b, c > 0` and continuous strictly
increasing positive `f` on `(0, ∞)`, any positive equilibrium `(x1s, x2s)` is unique and
globally attracting for all positive solutions on `[0, ∞)`, matching the global limit of
the quasi-steady-state scalar surrogate `u' = a - f((b / c) u) u`. In contrast, in three
dimensions, matching positive equilibria with positive strictly increasing `f, g` (`g' > 0`)
and continuous auxiliary vector field `(P, Q)` on the positive orthant does not imply that
convergence of the scalar surrogate `u` forces convergence of `x`.

How it is settled: proved in `proofs/mo-330432.lean`.
-/

namespace OMA.S_mo_330432

open Filter
open scoped Topology

/-- Global asymptotic equivalence of the 2D negative-feedback ODE with its QSSA scalar
surrogate, paired with a smooth 3D counterexample where fixed-point matching fails. -/
theorem main :
    (∀ (a b c : ℝ) (f : ℝ → ℝ) (x1s x2s : ℝ),
      0 < a → 0 < b → 0 < c → 0 < x1s → 0 < x2s →
      ContinuousOn f (Set.Ioi 0) → StrictMonoOn f (Set.Ioi 0) → (∀ r > 0, 0 < f r) →
      a - f x2s * x1s = 0 → b * x1s - c * x2s = 0 →
      (∀ y1 y2 : ℝ, 0 < y1 → 0 < y2 → a - f y2 * y1 = 0 → b * y1 - c * y2 = 0 →
        y1 = x1s ∧ y2 = x2s) ∧
      (∀ x1 x2 : ℝ → ℝ,
        (∀ t ≥ 0, 0 < x1 t ∧ 0 < x2 t ∧
          HasDerivAt x1 (a - f (x2 t) * x1 t) t ∧
          HasDerivAt x2 (b * x1 t - c * x2 t) t) →
        Tendsto x1 atTop (𝓝 x1s) ∧ Tendsto x2 atTop (𝓝 x2s)) ∧
      (∀ u : ℝ → ℝ,
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (a - f (b / c * u t) * u t) t) →
        Tendsto u atTop (𝓝 x1s))) ∧
    (∃ (a : ℝ) (f g : ℝ → ℝ) (P Q : ℝ → ℝ → ℝ → ℝ) (x y z u : ℝ → ℝ) (L : ℝ),
      0 < a ∧
      ContinuousOn f (Set.Ioi 0) ∧ StrictMonoOn f (Set.Ioi 0) ∧
      (∀ r > 0, 0 < f r ∧ 0 < g r ∧ 0 < deriv g r) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => Q p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} ∧
      (∀ r > 0, (a - g r * r = 0 ↔
        ∃ y0 > 0, ∃ z0 > 0, a - f y0 * r = 0 ∧ P r y0 z0 = 0 ∧ Q r y0 z0 = 0)) ∧
      x 0 = u 0 ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 < y t ∧ 0 < z t ∧ 0 < u t ∧
        HasDerivAt x (a - f (y t) * x t) t ∧
        HasDerivAt y (P (x t) (y t) (z t)) t ∧
        HasDerivAt z (Q (x t) (y t) (z t)) t ∧
        HasDerivAt u (a - g (u t) * u t) t) ∧
      Tendsto u atTop (𝓝 L) ∧ ¬ Tendsto x atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_330432
