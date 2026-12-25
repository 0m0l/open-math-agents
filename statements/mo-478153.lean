import Mathlib

/-!
# Hitchin rank-2 self-dual Higgs bundle equations and Teichmüller hyperbolic metric

Source: https://mathoverflow.net/q/478153 (question body: Hitchin's self-dual
Yang–Mills equations, rank-2 stable Higgs bundles parameterized by holomorphic
quadratic differentials `q`, and relation to constant negative curvature
hyperbolic metrics / Teichmüller space).

Formalized results:
1. Exact `2 × 2` Hitchin Teichmüller Higgs field `Φ(q, u) = [[0, q e^{-u}], [e^u, 0]]`:
   - `tr(Φ) = 0` (`sl(2, ℂ)`-valued) and Hitchin fibration map `det(Φ) = -q`
     (recovering the quadratic differential `q`).
   - Exact commutator `[Φ, Φᴴ] = (|q|^2 e^{-2u} - e^{2u}) diag(1, -1)`, so
     Hitchin's self-duality equation `(Δ u) diag(1, -1) + [Φ, Φᴴ] = 0` is
     IDENTICALLY equivalent to the Hitchin–Liouville PDE
     `Δ u = e^{2u} - |q|^2 e^{-2u}`!
2. Exact hyperbolic Poincaré-disk solution at `q = 0`:
   `u_P(x, y) = -log((1 - (x^2 + y^2)) / 2)` on `𝔻 = {x^2 + y^2 < 1}` satisfies
   the exact 2D Liouville PDE `∂_{xx} u_P + ∂_{yy} u_P = e^{2 u_P}` everywhere
   on `𝔻`, yielding exact constant Gaussian curvature `K = -(Δ u_P) e^{-2 u_P} = -1`!
3. Curvature pinching for general Hitchin solutions `Δ u = e^{2u} - |q|^2 e^{-2u}`:
   the conformal metric `g = e^{2u} |dz|^2` has Gaussian curvature
   `K = -1 + |q|^2 e^{-4u} ≥ -1` everywhere, with `K = -1 ↔ q = 0` and
   `K < 0 ↔ ‖q‖ < e^{2u}`.
4. Flat-torus constant solution for `q ≠ 0`: `u = (1 / 2) log ‖q‖` satisfies
   `Δ u = 0 = e^{2u} - |q|^2 e^{-2u}` and yields flat curvature `K = 0`!

Not formalized: global existence/uniqueness theorem for Hitchin's equations on
closed Riemann surfaces of genus `g ≥ 2` or higher-dimensional Simpson
uniformization.

Credit: @yhay81
-/

namespace OMA.S_mo_478153

/-- Hitchin rank-2 Teichmüller Higgs field `[[0, q e^{-u}], [e^u, 0]]`. -/
noncomputable def hitchinPhi (q : ℂ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, q * (Real.exp (-u) : ℂ)], ![(Real.exp u : ℂ), 0]]

/-- Poincaré-disk conformal factor `u_P(x, y) = -log((1 - x^2 - y^2) / 2)`. -/
noncomputable def poincareU (x y : ℝ) : ℝ :=
  -Real.log ((1 - (x ^ 2 + y ^ 2)) / 2)

/-- Hitchin rank-2 commutator reduction to `Δu = e^{2u} - |q|^2 e^{-2u}`, Poincaré-disk Liouville solution with `K = -1`, curvature pinching `K = -1 + |q|^2 e^{-4u} ≥ -1`, and flat constant solution `u = (1/2) log ‖q‖`. -/
theorem main : (∀ (q : ℂ) (u Δu : ℝ), (hitchinPhi q u).trace = 0 ∧ (hitchinPhi q u).det = -q ∧ (hitchinPhi q u * (hitchinPhi q u).conjTranspose - (hitchinPhi q u).conjTranspose * hitchinPhi q u) = Matrix.diagonal ![(Complex.normSq q * Real.exp (-2 * u) - Real.exp (2 * u) : ℂ), -((Complex.normSq q * Real.exp (-2 * u) - Real.exp (2 * u) : ℝ) : ℂ)] ∧ ((Matrix.diagonal ![(Δu : ℂ), -(Δu : ℂ)] + (hitchinPhi q u * (hitchinPhi q u).conjTranspose - (hitchinPhi q u).conjTranspose * hitchinPhi q u) = 0) ↔ Δu = Real.exp (2 * u) - Complex.normSq q * Real.exp (-2 * u))) ∧ (∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → let Δu := deriv (fun s => deriv (fun t => poincareU t y) s) x + deriv (fun s => deriv (fun t => poincareU x t) s) y; Δu = Real.exp (2 * poincareU x y) ∧ -Δu * Real.exp (-2 * poincareU x y) = -1) ∧ (∀ (q : ℂ) (u : ℝ), let Δu := Real.exp (2 * u) - Complex.normSq q * Real.exp (-2 * u); let K := -Δu * Real.exp (-2 * u); K = -1 + Complex.normSq q * Real.exp (-4 * u) ∧ -1 ≤ K ∧ (K = -1 ↔ q = 0) ∧ (K < 0 ↔ ‖q‖ < Real.exp (2 * u))) ∧ (∀ q : ℂ, q ≠ 0 → let u := Real.log ‖q‖ / 2; Real.exp (2 * u) - Complex.normSq q * Real.exp (-2 * u) = 0) := by sorry

end OMA.S_mo_478153
