import Mathlib

/-!
# Calabi–Yau Ricci-flatness, pluriharmonicity of `log|f|^2`, and Fubini–Study contrast

Source: https://mathoverflow.net/q/328253 (question body: Calabi–Yau Ricci-flat
Kähler metrics `Ric(g) = -i ∂ ∂̄ log det(g) = 0`, factorization
`det(g) = ω̄(x) ω(x)`, Kähler potential `g = i ∂ ∂̄ K`, and metric-independence
`δ/δg ⟨O⟩ = 0` for Schwarz-type topological field theories).

Formalized results (exact 1-complex-dimensional Kähler models on `ℝ^2 ≅ ℂ`):
1. Pluriharmonicity of `log |z|^2 = log(x^2 + y^2)` away from `0`:
   `∂_{xx} log(x^2 + y^2) + ∂_{yy} log(x^2 + y^2) = 0` for every `(x, y) ≠ (0, 0)`.
2. Flat Euclidean and flat-cone Calabi–Yau metrics via Kähler potential
   `K_α(x, y) = (x^2 + y^2)^α / (4 α^2)` (`α > 0`):
   - Exact Kähler metric `g_α(x, y) = (1 / 4) Δ K_α = (1 / 4) (x^2 + y^2)^{α - 1}`.
   - Exact Ricci-flatness `-(1 / 2) Δ(log g_α) = 0` away from `0` for ALL `α > 0`
     (including the flat Euclidean metric `α = 1`).
3. Positive-curvature contrast — the Fubini–Study metric on `ℂℙ^1`:
   for the Kähler potential `K_FS(x, y) = log(1 + x^2 + y^2)`:
   - Exact Kähler metric `g_FS = (1 / 4) Δ K_FS = 1 / (1 + x^2 + y^2)^2`.
   - Exact strictly positive Ricci curvature `-(1 / 2) Δ(log g_FS) = 4 g_FS > 0`
     (constant Gaussian/Ricci curvature — NOT Ricci-flat, matching `c_1(ℂℙ^1) > 0`!).
4. Metric-independence covariance identity for finite Boltzmann expectations
   `E_g[O] = (∑ O_i e^{-S_i(g)}) / (∑ e^{-S_i(g)})`:
   `d/dt E_{g(t)}[O] = -Cov_{g(t)}(O, dS/dt)`, so `d/dt E_{g(t)}[O] = 0` iff
   `O` and `dS/dt` are uncorrelated under the Boltzmann measure!

Not formalized: Yau's proof of the Calabi conjecture on compact Kähler
manifolds with `c_1 = 0` or infinite-dimensional path-integral TQFTs.

Credit: @yhay81
-/

namespace OMA.S_mo_328253

/-- 2D Euclidean Laplacian `∂_{xx} f + ∂_{yy} f`. -/
noncomputable def lap2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f t y) s) x + deriv (fun s => deriv (fun t => f x t) s) y

/-- Kähler potential `K_α(x, y) = (x^2 + y^2)^α / (4 α^2)` for flat-cone metrics. -/
noncomputable def conePot (α x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) ^ α / (4 * α ^ 2)

/-- Fubini–Study Kähler potential `log(1 + x^2 + y^2)` on `ℂℙ^1`. -/
noncomputable def fsPot (x y : ℝ) : ℝ :=
  Real.log (1 + x ^ 2 + y ^ 2)

/-- Finite Boltzmann expectation `(∑ O_i e^{-S_i}) / (∑ e^{-S_i})`. -/
noncomputable def boltzExp (m : ℕ) (O S : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, O i * Real.exp (-S i)) / (∑ i : Fin m, Real.exp (-S i))

/-- Harmonicity of `log(x^2 + y^2)`, Ricci-flatness of flat-cone Kähler potentials, positive Ricci curvature of Fubini–Study `ℂℙ^1`, and Boltzmann covariance identity for metric-independent observables. -/
theorem main : (∀ x y : ℝ, x ^ 2 + y ^ 2 ≠ 0 → lap2 (fun a b => Real.log (a ^ 2 + b ^ 2)) x y = 0) ∧ (∀ α x y : ℝ, 0 < α → 0 < x ^ 2 + y ^ 2 → let g := fun a b => lap2 (conePot α) a b / 4; g x y = (x ^ 2 + y ^ 2) ^ (α - 1) / 4 ∧ lap2 (fun a b => Real.log (g a b)) x y = 0) ∧ (∀ x y : ℝ, let g := fun a b => lap2 fsPot a b / 4; g x y = 1 / (1 + x ^ 2 + y ^ 2) ^ 2 ∧ -(lap2 (fun a b => Real.log (g a b)) x y) / 2 = 4 * g x y ∧ 0 < 4 * g x y) ∧ (∀ (m : ℕ) (O : Fin m → ℝ) (S : ℝ → Fin m → ℝ) (dS : Fin m → ℝ) (t₀ : ℝ), 0 < m → (∀ i, HasDerivAt (fun t => S t i) (dS i) t₀) → HasDerivAt (fun t => boltzExp m O (S t)) (-(boltzExp m (fun i => O i * dS i) (S t₀) - boltzExp m O (S t₀) * boltzExp m dS (S t₀))) t₀) := by sorry

end OMA.S_mo_328253
