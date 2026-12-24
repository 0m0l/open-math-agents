import Mathlib

/-!
# Gaussian Curvature Decay of 2D Gradient Ricci Expanders and Product Obstruction

Source: https://mathoverflow.net/q/304308 (question body citing the exponential curvature
decay in the 2-dimensional case from Chow–Lu–Ni's *Hamilton's Ricci Flow*, p. 164–167,
and the product example `ℝ × M` where normal-to-radial curvature does not decay to 0).

We formalize the exact 1D ODE analysis of a complete rotationally symmetric 2D gradient
Ricci expander `g = dr² + ψ(r)² dθ²` with potential `f(r)` and scalar curvature
`R(r) = 2 K(r) = -2 ψ''(r) / ψ(r)` solving `Ric + Hess f = -(1/2) g`:
1. **Exact conservation laws:** if `f, R : ℝ → ℝ` satisfy the contracted Bianchi /
   soliton system `R' = R f'` and `f'' = -(1 + R) / 2` on `[0, ∞)` with `f(0) = 0`,
   `f'(0) = 0`, and `R(0) = R₀ > 0`, then for all `r ≥ 0`:
   - `R(r) = R₀ exp(f(r)) > 0` (exact first integral of `R' = R f'`),
   - `R(r) + (f'(r))² + f(r) = R₀` (Hamilton's soliton conservation law).
2. **Sharp two-sided Gaussian exponential decay (2D case):** from the same system on
   `[0, ∞)`, we have `f(r) ≤ -r² / 4` and `-(1 + R₀) r² / 4 ≤ f(r)`, hence
   `R₀ exp(-(1 + R₀) r² / 4) ≤ R(r) ≤ R₀ exp(-r² / 4)` for all `r ≥ 0` (in particular,
   `R(r) → 0` super-exponentially as `r → ∞`).
3. **Warping-function concavity and radial-vs-angular soliton identity:** for a
   warped-product metric `g = dr² + ψ(r)² dθ²` with `ψ(0) = 0`, `ψ'(0) = 1`, `ψ > 0`
   on `(0, ∞)`, and `-2 ψ'' / ψ = R ≥ 0`, we have `ψ'' ≤ 0`, `ψ'(r) ≤ 1`, and
   `ψ(r) ≤ r` on `[0, ∞)`; if moreover `f'' = (ψ' / ψ) f'` on `(0, ∞)`, then
   `f' / ψ` is constant on `(0, ∞)`.
4. **Conical limit angle:** if `ψ > 0`, `ψ' > 0`, and `ψ'' = -(R/2) ψ` with `R ≥ 0`
   and `∫_0^∞ (R(s) / 2) s ds < 1`, then `ψ'(r)` converges as `r → ∞` to a strictly
   positive cone angle `α ∈ (0, 1]` (so `ψ` is asymptotically linear with slope `α`).
5. **Product obstruction (`ℝ × S²(a)`):** on the product of `ℝ` with a round 2-sphere
   of radius `a > 0`, the sectional curvature in a tangent plane containing the radial
   direction `∂_r` vanishes identically (`0`), while the normal-to-radial sectional
   curvature is constant `1 / a² > 0` and does not tend to `0` as `r → ∞`.

Not stated here: curvature decay of general higher-dimensional (`n ≥ 3`) gradient Ricci
expanders, or existence of smooth expanding solitons for prescribed asymptotic cones.

Credit: @yhay81
-/

namespace OMA.S_mo_304308

theorem main :
    (∀ (f R : ℝ → ℝ) (R0 : ℝ),
      0 < R0 →
      f 0 = 0 → deriv f 0 = 0 → R 0 = R0 →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ f r) →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ R r) →
      (∀ r : ℝ, 0 ≤ r → deriv R r = R r * deriv f r) →
      (∀ r : ℝ, 0 ≤ r → deriv (deriv f) r = -(1 + R r) / 2) →
      (∀ r : ℝ, 0 ≤ r →
        R r = R0 * Real.exp (f r) ∧
        0 < R r ∧
        R r + (deriv f r) ^ 2 + f r = R0 ∧
        -(1 + R0) * r ^ 2 / 4 ≤ f r ∧
        f r ≤ -r ^ 2 / 4 ∧
        R0 * Real.exp (-(1 + R0) * r ^ 2 / 4) ≤ R r ∧
        R r ≤ R0 * Real.exp (-r ^ 2 / 4)) ∧
      Filter.Tendsto R Filter.atTop (nhds 0)) ∧
    (∀ (psi f R : ℝ → ℝ),
      psi 0 = 0 → deriv psi 0 = 1 →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ psi r) →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ (deriv psi) r) →
      (∀ r : ℝ, 0 < r → 0 < psi r) →
      (∀ r : ℝ, 0 ≤ r → 0 ≤ R r) →
      (∀ r : ℝ, 0 < r → -2 * deriv (deriv psi) r / psi r = R r) →
      (∀ r : ℝ, 0 ≤ r → deriv psi r ≤ 1 ∧ psi r ≤ r) ∧
      ((∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv f) r) →
        (∀ r : ℝ, 0 < r → deriv (deriv f) r = deriv psi r / psi r * deriv f r) →
        ∀ r s : ℝ, 0 < r → 0 < s → deriv f r / psi r = deriv f s / psi s)) ∧
    (∀ (psi R : ℝ → ℝ) (B : ℝ),
      psi 0 = 0 → deriv psi 0 = 1 → 0 ≤ B → B < 1 →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ psi r) →
      (∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ (deriv psi) r) →
      (∀ r : ℝ, 0 ≤ r → 0 ≤ R r) →
      (∀ r : ℝ, 0 ≤ r → deriv (deriv psi) r = -(R r / 2) * psi r) →
      (∀ r : ℝ, 0 ≤ r → ContinuousOn (fun s => R s / 2 * s) (Set.Icc 0 r)) →
      (∀ r : ℝ, 0 ≤ r → (∫ s in (0 : ℝ)..r, R s / 2 * s) ≤ B) →
      (∀ r : ℝ, 0 ≤ r → 1 - B ≤ deriv psi r ∧ deriv psi r ≤ 1) ∧
      ∃ alpha : ℝ, 1 - B ≤ alpha ∧ alpha ≤ 1 ∧
        Filter.Tendsto (deriv psi) Filter.atTop (nhds alpha)) ∧
    (∀ (a : ℝ), 0 < a →
      let K_rad : ℝ → ℝ := fun _ => 0
      let K_norm : ℝ → ℝ := fun _ => 1 / a ^ 2
      (∀ r : ℝ, K_rad r = 0 ∧ 0 < K_norm r) ∧
      ¬ Filter.Tendsto K_norm Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_304308
