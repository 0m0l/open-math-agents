import Mathlib

/-!
# Hyperbolic Cusp Geometry, Weighted Sobolev Coercivity, and Spectral Gap on Punctured Surfaces

Source: https://mathoverflow.net/questions/380901
(Question body: global analysis on a surface `S_{g,n}` of finite genus and finitely many punctures,
complete finite-volume hyperbolic metrics, failure of standard unweighted Sobolev decay at the cusp;
comment [0]: Eichhorn's weighted Sobolev spaces for cusp manifolds.)

What is formalized here (exact cusp-end model `[T, infty) x S^1` with metric `dt^2 + e^{-2t} dtheta^2`
and punctured-disk / upper-half-plane coordinates):
1. Hyperbolic cusp metric `cuspMetric t = diag(1, e^{-2t})`:
   - Positive definite with determinant `e^{-2t}`, area density `sqrt(det) = e^{-t}`, and inverse
     component `g^{theta,theta}(t) = e^{2t} -> +infty` as `t -> +infty` (while `g_{tt} = 1`).
   - Warped-product Gaussian curvature `K(t) = -a''(t) / a(t) = -1` for `a(t) = e^{-t}`.
   - Finite cusp area `int_{Ioi T} 2*pi*e^{-t} dt = 2*pi*e^{-T}` (equals `2*pi` at `T = 0`), while the
     radial length `int_0^T 1 dt = T -> +infty` as `T -> +infty` (complete end of finite volume).
2. Exact coordinate realizations:
   - Upper half-plane map `uhpMap(t, theta) = (theta, e^t)` pulls back `(dx^2 + dy^2)/y^2` to
     `dt^2 + e^{-2t} dtheta^2`.
   - Punctured unit disk map `diskMap(t, theta) = (e^{-t} cos theta, e^{-t} sin theta)` satisfies
     `|diskMap|^2 = e^{-2t}`, orthogonality `<partial_t z, partial_theta z> = 0`, conformality
     `|partial_t z|^2 = |partial_theta z|^2 = e^{-2t}`, and pulls back the Poincare punctured-disk
     metric `|dz|^2 / (|z| log |z|)^2` to `(dt^2 + dtheta^2) / t^2` for `t > 0`.
3. Weighted `L^2` dichotomy and unweighted failure:
   - `int_T^R 1 dt = R - T -> +infty` as `R -> +infty` (constant functions fail unweighted `L^2`).
   - Cusp-volume weighted integral `int_{Ioi T} e^{alpha*t} * e^{-t} dt` converges to
     `e^{(alpha - 1)*T} / (1 - alpha)` iff `alpha < 1`, and fails to be `IntegrableOn` for `alpha >= 1`.
4. Weighted Hardy and cusp-Poincare inequalities (1D integration by parts on `[a, b]`):
   - Hardy inequality: for `C^1` `u` on `[a, b]` with `0 < a <= b` and `u a = 0`,
     `int_a^b (u t / t)^2 dt = -(u b)^2 / b + 2 int_a^b (u t / t) u'(t) dt` and
     `int_a^b (u t / t)^2 dt <= 4 int_a^b (u'(t))^2 dt`.
   - Cusp-Poincare inequality (bottom of essential spectrum `lambda_1 >= 1/4`): for `C^1` `u` on
     `[a, b]` with `u a = 0`,
     `int_a^b e^{-t} u(t)^2 dt = -e^{-b} u(b)^2 + 2 int_a^b e^{-t} u(t) u'(t) dt` and
     `int_a^b e^{-t} u(t)^2 dt <= 4 int_a^b e^{-t} (u'(t))^2 dt`.
5. Radial cusp Laplacian `cuspLap u t = -u''(t) + u'(t)`:
   - Acts on exponential modes by `cuspLap (fun t => e^{r*t}) t = (1/4 - (r - 1/2)^2) * e^{r*t}`.
   - Acts on generalized continuous-spectrum eigenfunctions `e^{t/2} cos(xi * t)` with eigenvalue
     `1/4 + xi^2 >= 1/4`.
   - Mode `e^{r*t}` is in cusp-weighted `L^2(Ioi T, e^{-t} dt)` iff `r < 1/2`, failing precisely at
     the threshold `r = 1/2`.

What is NOT formalized:
- The open global-analysis question of constructing a tame Frechet or Banach manifold structure
  for all complete finite-volume metrics on a general punctured surface `S_{g,n}`.

Credit: @yhay81
-/

namespace OMA.S_mo_380901

noncomputable def cuspMetric (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, Real.exp (-2 * t)]]

noncomputable def uhpMap (t θ : ℝ) : ℝ × ℝ := (θ, Real.exp t)

noncomputable def diskMap (t θ : ℝ) : ℝ × ℝ :=
  (Real.exp (-t) * Real.cos θ, Real.exp (-t) * Real.sin θ)

noncomputable def cuspLap (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv u) t + deriv u t

theorem main : (∀ (t θ : ℝ), (0 < (cuspMetric t).det ∧ Real.sqrt (cuspMetric t).det = Real.exp (-t) ∧ cuspMetric t 0 0 = 1 ∧ (cuspMetric t 1 1)⁻¹ = Real.exp (2 * t)) ∧ Filter.Tendsto (fun s : ℝ => (cuspMetric s 1 1)⁻¹) Filter.atTop Filter.atTop ∧ -deriv (deriv (fun s => Real.exp (-s))) t / Real.exp (-t) = -1 ∧ MeasureTheory.IntegrableOn (fun s => 2 * Real.pi * Real.exp (-s)) (Set.Ioi t) MeasureTheory.volume ∧ ∫ s in Set.Ioi t, 2 * Real.pi * Real.exp (-s) = 2 * Real.pi * Real.exp (-t) ∧ Filter.Tendsto (fun R : ℝ => ∫ _ in (0 : ℝ)..R, (1 : ℝ)) Filter.atTop Filter.atTop) ∧ (∀ (t θ : ℝ), (deriv (fun s => (uhpMap s θ).1) t ^ 2 + deriv (fun s => (uhpMap s θ).2) t ^ 2) / (uhpMap t θ).2 ^ 2 = 1 ∧ (deriv (fun φ => (uhpMap t φ).1) θ ^ 2 + deriv (fun φ => (uhpMap t φ).2) θ ^ 2) / (uhpMap t θ).2 ^ 2 = Real.exp (-2 * t) ∧ deriv (fun s => (uhpMap s θ).1) t * deriv (fun φ => (uhpMap t φ).1) θ + deriv (fun s => (uhpMap s θ).2) t * deriv (fun φ => (uhpMap t φ).2) θ = 0 ∧ (diskMap t θ).1 ^ 2 + (diskMap t θ).2 ^ 2 = Real.exp (-2 * t) ∧ deriv (fun s => (diskMap s θ).1) t ^ 2 + deriv (fun s => (diskMap s θ).2) t ^ 2 = Real.exp (-2 * t) ∧ deriv (fun φ => (diskMap t φ).1) θ ^ 2 + deriv (fun φ => (diskMap t φ).2) θ ^ 2 = Real.exp (-2 * t) ∧ deriv (fun s => (diskMap s θ).1) t * deriv (fun φ => (diskMap t φ).1) θ + deriv (fun s => (diskMap s θ).2) t * deriv (fun φ => (diskMap t φ).2) θ = 0 ∧ (0 < t → (deriv (fun s => (diskMap s θ).1) t ^ 2 + deriv (fun s => (diskMap s θ).2) t ^ 2) / (((diskMap t θ).1 ^ 2 + (diskMap t θ).2 ^ 2) * (Real.log (Real.sqrt ((diskMap t θ).1 ^ 2 + (diskMap t θ).2 ^ 2))) ^ 2) = t⁻¹ ^ 2)) ∧ (∀ (T α : ℝ), Filter.Tendsto (fun R : ℝ => ∫ _ in T..R, (1 : ℝ)) Filter.atTop Filter.atTop ∧ (α < 1 → MeasureTheory.IntegrableOn (fun s => Real.exp (α * s) * Real.exp (-s)) (Set.Ioi T) MeasureTheory.volume ∧ ∫ s in Set.Ioi T, Real.exp (α * s) * Real.exp (-s) = Real.exp ((α - 1) * T) / (1 - α)) ∧ (1 ≤ α → ¬ MeasureTheory.IntegrableOn (fun s => Real.exp (α * s) * Real.exp (-s)) (Set.Ioi T) MeasureTheory.volume)) ∧ (∀ (u : ℝ → ℝ) (a b : ℝ), ContDiff ℝ 1 u → a ≤ b → u a = 0 → (0 < a → (∫ s in a..b, (u s / s) ^ 2 = -(u b) ^ 2 / b + 2 * ∫ s in a..b, (u s / s) * deriv u s) ∧ (∫ s in a..b, (u s / s) ^ 2 ≤ 4 * ∫ s in a..b, (deriv u s) ^ 2)) ∧ (∫ s in a..b, Real.exp (-s) * (u s) ^ 2 = -Real.exp (-b) * (u b) ^ 2 + 2 * ∫ s in a..b, Real.exp (-s) * u s * deriv u s) ∧ (∫ s in a..b, Real.exp (-s) * (u s) ^ 2 ≤ 4 * ∫ s in a..b, Real.exp (-s) * (deriv u s) ^ 2)) ∧ (∀ (T r ξ t : ℝ), cuspLap (fun s => Real.exp (r * s)) t = ((1 : ℝ) / 4 - (r - 1 / 2) ^ 2) * Real.exp (r * t) ∧ cuspLap (fun s => Real.exp (s / 2) * Real.cos (ξ * s)) t = ((1 : ℝ) / 4 + ξ ^ 2) * (Real.exp (t / 2) * Real.cos (ξ * t)) ∧ (MeasureTheory.IntegrableOn (fun s => Real.exp (-s) * (Real.exp (r * s)) ^ 2) (Set.Ioi T) MeasureTheory.volume ↔ r < 1 / 2) ∧ (r < 1 / 2 → ∫ s in Set.Ioi T, Real.exp (-s) * (Real.exp (r * s)) ^ 2 = Real.exp ((2 * r - 1) * T) / (1 - 2 * r))) := by sorry

end OMA.S_mo_380901
