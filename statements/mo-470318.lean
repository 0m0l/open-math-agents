import Mathlib

/-!
# Brownian bridge drift as the limit of the conditioned drifts
Source: https://mathoverflow.net/questions/470318

For Brownian motion conditioned on `B_1 ∈ (-ε, ε)` the density process is `F_ε(B_t, t)` with
`F_ε(x,t) = (∫_{-ε}^{ε} (1-t)^{-1/2} exp(-(y-x)^2 / (2(1-t))) dy) / ∫_{-ε}^{ε} exp(-y^2/2) dy`,
and by Girsanov the conditioned process solves `dB = dW + G_ε(B_t,t) dt` with the (Doob h-transform) drift
`G_ε = ∂_x F_ε / F_ε = ∂_x log F_ε`.  The asker wants to recover the Brownian bridge SDE
`dB = dW - B/(1-t) dt` as `ε → 0`.  The key analytic input is the convergence of the drifts: we prove
that for every `T < 1`, `G_ε(x,t) → -x/(1-t)` as `ε → 0+`, uniformly in `x ∈ ℝ` and `t ∈ [0,T]`, with the
explicit rate `|G_ε(x,t) + x/(1-t)| ≤ ε/(1-t)`.  (Uniform convergence of the drifts, which are globally
Lipschitz in `x` with constant `1/(1-t)`, is exactly the input the standard SDE stability results need.)
-/

namespace OMA.S_mo_470318

open Filter Topology

/-- The density `F_ε(x,t)` of the conditioning, as in the question. -/
noncomputable def F (ε x t : ℝ) : ℝ :=
  (∫ y in (-ε)..ε, 1 / Real.sqrt (1 - t) * Real.exp (-(y - x) ^ 2 / (2 * (1 - t)))) /
    ∫ y in (-ε)..ε, Real.exp (-y ^ 2 / 2)

/-- The drift `G_ε = ∂_x F_ε / F_ε` of the conditioned process. -/
noncomputable def G (ε x t : ℝ) : ℝ := deriv (fun z => F ε z t) x / F ε x t

theorem main : ∀ T : ℝ, T < 1 →
    (∀ ε : ℝ, 0 < ε → ∀ x t : ℝ, 0 ≤ t → t ≤ T → |G ε x t + x / (1 - t)| ≤ ε / (1 - t)) ∧
    TendstoUniformlyOn (fun ε (p : ℝ × ℝ) => G ε p.1 p.2) (fun p : ℝ × ℝ => -p.1 / (1 - p.2))
      (nhdsWithin 0 (Set.Ioi 0)) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ T} := by
  sorry

end OMA.S_mo_470318
