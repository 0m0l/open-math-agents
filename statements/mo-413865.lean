import Mathlib

namespace OMA.S_mo_413865

/-!
# Yang-Mills-Chern-Simons gradient flow energy dissipation and phase shift

Source: https://mathoverflow.net/q/413865 (question body asks how adding a Chern-Simons term
alters solutions of the Yang-Mills heat / gradient flow).

Formalized here are the exact variational, monotonicity, and finite-dimensional linear model
phenomena illustrating the effect of adding kappa * CS to the Yang-Mills gradient flow:
(1) for the coupled energy E_kappa(t) = YM(t) + kappa * CS(t) along a gradient flow
    A'(t) = -(gYM(t) + kappa * gCS(t)) in R^n, E_kappa is monotonically nonincreasing with
    d/dt E_kappa = -||gYM + kappa * gCS||^2 <= 0 (zero iff at a YM-CS critical point), whereas
    d/dt YM = -||gYM||^2 - kappa * <gYM, gCS> can be strictly positive (witnessed explicitly);
(2) for the 1D linear model a'(t) = -(lam + kappa * mu) * a(t) with a(0) = a0, the unique solution
    is a(t) = a0 * exp(-(lam + kappa * mu) * t), which decays to 0 when lam + kappa * mu > 0,
    stays constant when lam + kappa * mu = 0, and diverges in magnitude when lam + kappa * mu < 0
    and a0 != 0 (mass/damping shift by kappa * mu);
(3) for a parity-odd skew-symmetric Chern-Simons term z'(t) = (-lam + i * kappa) * z(t) on C with
    z(0) = z0, the unique solution is z(t) = z0 * exp((-lam + i * kappa) * t), whose modulus
    ||z(t)|| = ||z0|| * exp(-lam * t) is completely independent of kappa while adding pure
    oscillatory phase exp(i * kappa * t).

Not formalized: infinite-dimensional H^(1/2) local well-posedness or gauge-quotient path-integral
measures for 3D Yang-Mills-Chern-Simons heat flow (the open question discussed in the post).

Credit: @yhay81
-/

def rDot (n : ℕ) (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

theorem main : (∀ (n : ℕ) (gYM gCS : Fin n → ℝ) (κ : ℝ), -rDot n (fun i => gYM i + κ * gCS i) (fun i => gYM i + κ * gCS i) ≤ 0 ∧ (-rDot n (fun i => gYM i + κ * gCS i) (fun i => gYM i + κ * gCS i) = 0 ↔ ∀ i, gYM i + κ * gCS i = 0) ∧ -rDot n gYM (fun i => gYM i + κ * gCS i) = -rDot n gYM gYM - κ * rDot n gYM gCS) ∧ (∃ (gYM gCS : Fin 1 → ℝ) (κ : ℝ), 0 < -rDot 1 gYM (fun i => gYM i + κ * gCS i) ∧ -rDot 1 (fun i => gYM i + κ * gCS i) (fun i => gYM i + κ * gCS i) < 0) ∧ (∀ (lam μ κ a0 : ℝ) (a : ℝ → ℝ), (∀ t : ℝ, HasDerivAt a (-(lam + κ * μ) * a t) t) → a 0 = a0 → (∀ t : ℝ, a t = a0 * Real.exp (-(lam + κ * μ) * t)) ∧ (0 < lam + κ * μ → Filter.Tendsto a Filter.atTop (nhds 0)) ∧ (lam + κ * μ = 0 → ∀ t : ℝ, a t = a0) ∧ (lam + κ * μ < 0 → a0 ≠ 0 → Filter.Tendsto (fun t : ℝ => |a t|) Filter.atTop Filter.atTop)) ∧ (∀ (lam κ : ℝ) (z0 : ℂ) (z : ℝ → ℂ), (∀ t : ℝ, HasDerivAt z ((((-lam : ℝ) : ℂ) + Complex.I * (κ : ℂ)) * z t) t) → z 0 = z0 → ∀ t : ℝ, z t = z0 * Complex.exp ((((-lam : ℝ) : ℂ) + Complex.I * (κ : ℂ)) * (t : ℂ)) ∧ ‖z t‖ = ‖z0‖ * Real.exp (-lam * t)) := by sorry

end OMA.S_mo_413865
