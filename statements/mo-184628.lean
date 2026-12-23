import Mathlib

namespace OMA.S_mo_184628

/-- Generalized warped-product Lorentzian metric on a spacetime `ℝ × ℝⁿ` with
    lapse function `a : ℝ → ℝ` and spatial scale factor `b : ℝ → ℝ`:
    `g_t((u₀, u), (v₀, v)) = -a(t)² u₀ v₀ + b(t)² ⟨u, v⟩`.
    This unifies Minkowski (`a = 1, b = 1`), Einstein static (`a = 1, b = R`),
    and FLRW / de Sitter (`a = 1, b = cosh`) spacetime metrics. -/
noncomputable def warpedMetric (n : ℕ) (a b : ℝ → ℝ) (t : ℝ)
    (u v : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(a t) ^ 2 * (u.1 * v.1) + (b t) ^ 2 * inner ℝ u.2 v.2

/-- For any dimension `n` and any nonvanishing warping functions `a, b : ℝ → ℝ`,
    the generalized warped-product metric `warpedMetric n a b t` is symmetric,
    nondegenerate, timelike on the time axis, spacelike on the spatial slice,
    and specializes to the Minkowski metric when `a = 1` and `b = 1`
    (MathOverflow 184628). -/
theorem main :
    ∀ (n : ℕ) (a b : ℝ → ℝ) (_ha : ∀ t, a t ≠ 0) (_hb : ∀ t, b t ≠ 0) (t : ℝ),
      (∀ u v, warpedMetric n a b t u v = warpedMetric n a b t v u) ∧
      (∀ u, (∀ v, warpedMetric n a b t u v = 0) → u = 0) ∧
      (∀ s : ℝ, s ≠ 0 → warpedMetric n a b t (s, 0) (s, 0) < 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < warpedMetric n a b t (0, x) (0, x)) ∧
      (∀ u v, warpedMetric n (fun _ => 1) (fun _ => 1) t u v = -(u.1 * v.1) + inner ℝ u.2 v.2) := by
  sorry

end OMA.S_mo_184628
