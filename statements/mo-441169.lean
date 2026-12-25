import Mathlib

namespace OMA.S_mo_441169

/-!
# Fermat quartic surface, Fubini-Study symplectic form, and special Lagrangian calibrations

Source: https://mathoverflow.net/q/441169 (question body asks for explicit Lagrangian fibrations of
the Fermat quartic X = {[z0:z1:z2:z3] in CP^3 | sum z_i^4 = 0} with respect to the Fubini-Study
Kähler form, noting that special Lagrangians are stationary under mean curvature flow).

Formalized here are the exact algebraic and Hermitian-symplectic foundations underlying the question:
(1) the Fermat quartic polynomial f(z) = sum_{i<4} z_i^4 is homogeneous of degree 4, admits an
    explicit smooth point p = (1, exp(i pi/4), 0, 0) with f(p) = 0, and has nowhere-vanishing
    complex gradient on C^4 \ {0} (smoothness of X in CP^3);
(2) the standard Hermitian inner product h(u, v) = sum conj(u_i) v_i induces the Fubini-Study-model
    symplectic form omega(u, v) = Im h(u, v) and metric g(u, v) = Re h(u, v), which are unitary
    invariant, satisfy the Kähler compatibility omega(u, i v) = g(u, v) and omega(i u, i v) =
    omega(u, v), and omega is skew-symmetric and nondegenerate;
(3) no nonzero complex line C * v is Lagrangian (omega(v, i v) = g(v, v) > 0), while the real
    subspace R^n subset C^n is Lagrangian (omega vanishes identically);
(4) for any phase theta in R, the rotated real calibration alpha_theta(w) =
    Re(exp(-i theta) w) satisfies the comass bound alpha_theta(w) <= ||w|| with equality iff
    w = r exp(i theta) for some r >= 0 (special Lagrangian calibration bound).

Not formalized: existence or construction of explicit non-special Lagrangian fibrations of the
Fermat quartic X -> CP^1 for the induced Fubini-Study form (the open question asked in the post).

Credit: @yhay81
-/

def fermatQ (z : Fin 4 → ℂ) : ℂ := ∑ i : Fin 4, (z i) ^ 4

def hermH (n : ℕ) (u v : Fin n → ℂ) : ℂ := ∑ i : Fin n, star (u i) * v i

def stdOmega (n : ℕ) (u v : Fin n → ℂ) : ℝ := (hermH n u v).im

def stdG (n : ℕ) (u v : Fin n → ℂ) : ℝ := (hermH n u v).re

theorem main : (∀ (lam : ℂ) (z : Fin 4 → ℂ), fermatQ (fun i => lam * z i) = lam ^ 4 * fermatQ z) ∧ (∃ p : Fin 4 → ℂ, p ≠ 0 ∧ fermatQ p = 0) ∧ (∀ z : Fin 4 → ℂ, z ≠ 0 → (fun i => 4 * (z i) ^ 3) ≠ 0) ∧ (∀ (n : ℕ) (u v : Fin n → ℂ), stdOmega n v u = -stdOmega n u v ∧ stdOmega n u (fun i => Complex.I * v i) = stdG n u v ∧ stdOmega n (fun i => Complex.I * u i) (fun i => Complex.I * v i) = stdOmega n u v ∧ (u ≠ 0 → 0 < stdOmega n u (fun i => Complex.I * u i))) ∧ (∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ), U.conjTranspose * U = 1 → ∀ u v : Fin n → ℂ, hermH n (U.mulVec u) (U.mulVec v) = hermH n u v ∧ stdOmega n (U.mulVec u) (U.mulVec v) = stdOmega n u v) ∧ (∀ (n : ℕ) (x y : Fin n → ℝ), stdOmega n (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) = 0) ∧ (∀ (θ : ℝ) (w : ℂ), (Complex.exp (-(Complex.I * (θ : ℂ))) * w).re ≤ ‖w‖ ∧ ((Complex.exp (-(Complex.I * (θ : ℂ))) * w).re = ‖w‖ ↔ ∃ r : ℝ, 0 ≤ r ∧ w = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by sorry

end OMA.S_mo_441169
