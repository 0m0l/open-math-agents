import Mathlib

/-!
# Hamilton-Jacobi equation, Hopf-Cole duality, and Ricci flow on spheres

Source: https://mathoverflow.net/q/510778 (question body: comparing the
Hamilton-Jacobi equation `∂_t S + H(q, ∂_q S, t) = 0` with Lagrangian gradient
graph `L_t = {(q, ∇S(q, t))}` and conservative flow against Hamilton's Ricci
flow `∂_t g_{ij} + 2 Ric_{ij} = 0` as a dissipative heat-like flow).

Formalized results:
1. Lagrangian gradient graph condition: for any symmetric Hessian matrix
   `H ∈ M_n(ℝ)` (`Hᵀ = H`), the graph subspace `{(u, H u) | u ∈ ℝ^n}` inside
   `T*ℝ^n = ℝ^n × ℝ^n` is isotropic for the canonical symplectic form
   `ω((u₁,v₁),(u₂,v₂)) = v₁ ⬝ᵥ u₂ - v₂ ⬝ᵥ u₁`, and maximally isotropic
   (if `ω((u, H u), (w, v)) = 0` for all `u`, then `v = H w`).
2. Free-particle Hopf-Lax fundamental solution: on `ℝ^n × (0, ∞)`,
   `S(q, t) = (∑ q_i^2) / (2 t)` solves the nonlinear Hamilton-Jacobi PDE
   `∂_t S + (1/2) ∑ (∂_{q_i} S)^2 = 0` identically.
3. Exact Hopf-Cole transformation linking viscous Hamilton-Jacobi to the 1D
   heat equation: for the heat kernel `u(x, t) = (4 π ν t)^{-1/2} exp(-x^2 / (4 ν t))`
   (`ν > 0, t > 0`), `u` solves `u_t = ν u_xx`, and `S = -2 ν log u` solves
   the viscous Hamilton-Jacobi equation `S_t + (1/2) (S_x)^2 = ν S_xx`
   identically on `ℝ × (0, ∞)`.
4. Finite-time shrinking round sphere solution to Ricci flow: for `n ≥ 2` and
   `r_0 > 0`, the conformal factor `g(t) = r_0^2 - 2 (n - 1) t` satisfies the
   Ricci flow ODE `g'(t) = -2 (n - 1)` on `[0, r_0^2 / (2 (n - 1)))`, stays
   strictly positive there, and vanishes (pinches off) at the exact extinction
   time `T = r_0^2 / (2 (n - 1))`.
5. Conservative vs dissipative contrast: along a 1D harmonic oscillator orbit
   `q(t) = A cos t + B sin t`, `p(t) = -A sin t + B cos t`, the Hamiltonian
   `H(q, p) = (p^2 + q^2)/2` has zero time derivative identically; along a 1D
   Dirichlet heat mode `u(x, t) = exp(-ν k^2 t) sin(k x)` (`ν > 0, k ≠ 0`),
   the `L^2` energy `∫_0^π u^2` has strictly negative derivative for all `t`.

Not formalized: general Riemannian Ricci flow entropy (Perelman's `W`-entropy)
or the Hamilton-Jacobi-Einstein equation referenced in the footnote.

Credit: @yhay81
-/

namespace OMA.S_mo_510778

/-- Canonical symplectic form on `T*ℝ^n = ℝ^n × ℝ^n`. -/
def sympForm (n : ℕ) (u₁ v₁ u₂ v₂ : Fin n → ℝ) : ℝ :=
  dotProduct v₁ u₂ - dotProduct v₂ u₁

/-- Free-particle Hopf-Lax fundamental solution `S(q, t) = ‖q‖^2 / (2 t)`. -/
noncomputable def freeHJ (n : ℕ) (q : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin n, (q i) ^ 2) / (2 * t)

/-- 1D heat kernel with diffusivity `ν > 0`. -/
noncomputable def heatKern (ν x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * ν * t))⁻¹ * Real.exp (-(x ^ 2) / (4 * ν * t))

/-- Viscous Hamilton-Jacobi solution via Hopf-Cole transform `S = -2 ν log u`. -/
noncomputable def hopfCole (ν x t : ℝ) : ℝ :=
  -2 * ν * Real.log (heatKern ν x t)

/-- Lagrangian graph, free Hamilton-Jacobi, Hopf-Cole heat duality, round sphere
Ricci flow extinction, and conservative-vs-dissipative energy laws. -/
theorem main : (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ), Matrix.transpose H = H → (∀ u w : Fin n → ℝ, sympForm n u (Matrix.mulVec H u) w (Matrix.mulVec H w) = 0) ∧ (∀ w v : Fin n → ℝ, (∀ u : Fin n → ℝ, sympForm n u (Matrix.mulVec H u) w v = 0) → v = Matrix.mulVec H w)) ∧ (∀ (n : ℕ) (q : Fin n → ℝ) (t : ℝ), 0 < t → deriv (fun τ : ℝ => freeHJ n q τ) t + (1 / 2) * (∑ i : Fin n, (deriv (fun s : ℝ => freeHJ n (Function.update q i s) t) (q i)) ^ 2) = 0) ∧ (∀ (ν x t : ℝ), 0 < ν → 0 < t → 0 < heatKern ν x t ∧ deriv (fun τ : ℝ => heatKern ν x τ) t = ν * deriv (fun s : ℝ => deriv (fun u : ℝ => heatKern ν u t) s) x ∧ deriv (fun τ : ℝ => hopfCole ν x τ) t + (1 / 2) * (deriv (fun u : ℝ => hopfCole ν u t) x) ^ 2 = ν * deriv (fun s : ℝ => deriv (fun u : ℝ => hopfCole ν u t) s) x) ∧ (∀ (n : ℕ) (r0 t : ℝ), 2 ≤ n → 0 < r0 → let g : ℝ → ℝ := fun τ => r0 ^ 2 - 2 * ((n : ℝ) - 1) * τ; let T : ℝ := r0 ^ 2 / (2 * ((n : ℝ) - 1)); 0 < T ∧ HasDerivAt g (-2 * ((n : ℝ) - 1)) t ∧ (t < T → 0 < g t) ∧ g T = 0) ∧ (∀ (A B ν t : ℝ) (k : ℕ), (HasDerivAt (fun τ : ℝ => (( -A * Real.sin τ + B * Real.cos τ) ^ 2 + (A * Real.cos τ + B * Real.sin τ) ^ 2) / 2) 0 t) ∧ (0 < ν → 1 ≤ k → deriv (fun τ : ℝ => ∫ x in (0 : ℝ)..Real.pi, (Real.exp (-ν * (k : ℝ) ^ 2 * τ) * Real.sin ((k : ℝ) * x)) ^ 2) t < 0)) := by sorry

end OMA.S_mo_510778
