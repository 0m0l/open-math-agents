import Mathlib

/-!
# Yamabe flow energy monotonicity, volume conservation, and scaling invariance

Source: https://mathoverflow.net/q/303827 (question body: R. Hamilton's
Yamabe flow and whether there exists a Perelman-like monotone entropy
functional for the Yamabe flow).

Formalized results:
1. Conformal scaling invariance of the Yamabe energy
   `Y(V, R) = (∑ R_i V_i) / (∑ V_i)^{(n-2)/n}` under `V ↦ λ^{n/2} V`,
   `R ↦ λ^{-1} R` for every `n ≥ 3` and `λ > 0`.
2. Exact discrete normalized Yamabe flow (`∂_t V_i = -(n/2)(R_i - r̄) V_i`,
   `∂_t R_i = R_i (R_i - r̄) + D_i` with divergence-free diffusion term
   `∑ V_i D_i = 0` modeling `(n-1) Δ R`):
   - Exact volume conservation `d/dt (∑ V_i) = 0`.
   - Exact Hamilton–Yamabe Lyapunov/entropy dissipation formula
     `d/dt Y(V, R) = -((n - 2) / 2) * (∑ (R_i - r̄)^2 V_i) / (∑ V_i)^{(n-2)/n} ≤ 0`
     for all `n ≥ 3` and `V_i ≥ 0`, with equality iff `R_i = r̄` at every point
     with `V_i > 0` (constant scalar curvature rigidity).
   - Gauss–Bonnet conservation `d/dt Y(V, R) = 0` in dimension `n = 2`.
3. Exact closed-form solution of the homogeneous normalized scalar-curvature
   ODE `R'(t) = R(t) (R(t) - r̄)` (`R_0 > 0`, `r̄ > 0`):
   `R(t) = r̄ / (1 + (r̄ / R_0 - 1) exp(r̄ t))`, with `R(0) = R_0` and
   constancy when `R_0 = r̄`.
4. Conformal scaling invariance of the discrete Yamabe quotient
   `Q(u) = (∑ a_i u_i^2 + ∑ c_{ij} (u_i - u_j)^2) / (∑ w_i |u_i|^{2n/(n-2)})^{(n-2)/n}`
   for `n ≥ 3` and all `t > 0`.

Not formalized: smooth PDE long-time existence / convergence of normalized
Yamabe flow or existence of a Perelman-type `W`-entropy.

Credit: @yhay81
-/

namespace OMA.S_mo_303827

/-- Total volume of a discrete weighted manifold state. -/
noncomputable def volTotal (m : ℕ) (V : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, V i

/-- Volume-weighted average scalar curvature `r̄ = (∑ R_i V_i) / (∑ V_i)`. -/
noncomputable def avgScal (m : ℕ) (V R : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, R i * V i) / volTotal m V

/-- Normalized Yamabe energy functional `(∑ R_i V_i) / (∑ V_i)^{(n-2)/n}`. -/
noncomputable def yamabeEnergy (n m : ℕ) (V R : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, R i * V i) / (volTotal m V) ^ (((n : ℝ) - 2) / (n : ℝ))

/-- Discrete Yamabe quotient with Sobolev exponent `2n/(n-2)`. -/
noncomputable def yamabeQuot (n m : ℕ) (a w : Fin m → ℝ) (c : Fin m → Fin m → ℝ)
    (u : Fin m → ℝ) : ℝ :=
  ((∑ i : Fin m, a i * u i ^ 2) + ∑ i : Fin m, ∑ j : Fin m, c i j * (u i - u j) ^ 2) /
    (∑ i : Fin m, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) ^ (((n : ℝ) - 2) / (n : ℝ))

/-- Scaling invariance of Yamabe energy and quotient, exact volume conservation and monotone Yamabe-energy dissipation (with CSC rigidity and `n = 2` Gauss–Bonnet conservation), and the homogeneous scalar-curvature ODE solution. -/
theorem main : (∀ (n m : ℕ) (V R : Fin m → ℝ) (lam : ℝ), 3 ≤ n → 0 < volTotal m V → 0 < lam → yamabeEnergy n m (fun i => lam ^ ((n : ℝ) / 2) * V i) (fun i => lam⁻¹ * R i) = yamabeEnergy n m V R) ∧ (∀ (n m : ℕ) (V R : ℝ → Fin m → ℝ) (D : Fin m → ℝ) (t₀ : ℝ), 2 ≤ n → 0 < volTotal m (V t₀) → (∀ i, 0 ≤ V t₀ i) → (∑ i : Fin m, V t₀ i * D i) = 0 → (∀ i, HasDerivAt (fun t => V t i) (-((n : ℝ) / 2) * (R t₀ i - avgScal m (V t₀) (R t₀)) * V t₀ i) t₀) → (∀ i, HasDerivAt (fun t => R t i) (R t₀ i * (R t₀ i - avgScal m (V t₀) (R t₀)) + D i) t₀) → let rb := avgScal m (V t₀) (R t₀); let diss := -(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) / (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)); HasDerivAt (fun t => volTotal m (V t)) 0 t₀ ∧ HasDerivAt (fun t => yamabeEnergy n m (V t) (R t)) diss t₀ ∧ diss ≤ 0 ∧ (3 ≤ n → (diss = 0 ↔ ∀ i, 0 < V t₀ i → R t₀ i = rb)) ∧ (n = 2 → diss = 0)) ∧ (∀ (R₀ rb t : ℝ), 0 < R₀ → 0 < rb → 0 < 1 + (rb / R₀ - 1) * Real.exp (rb * t) → let y := fun s : ℝ => rb / (1 + (rb / R₀ - 1) * Real.exp (rb * s)); y 0 = R₀ ∧ HasDerivAt y (y t * (y t - rb)) t ∧ (R₀ = rb → y t = rb)) ∧ (∀ (n m : ℕ) (a w : Fin m → ℝ) (c : Fin m → Fin m → ℝ) (u : Fin m → ℝ) (t : ℝ), 3 ≤ n → (∀ i, 0 ≤ w i) → 0 < t → yamabeQuot n m a w c (fun i => t * u i) = yamabeQuot n m a w c u) := by sorry

end OMA.S_mo_303827
