import Mathlib

namespace OMA.S_mo_270161

/-!
# Gauduchon conformal condition, Bogomolny Yang-Mills bound, and positive Hermitian evolution

Source: https://mathoverflow.net/q/270161 (question body asks whether the Bando-Siu reflexive
extension theorem holds on non-Kähler Hermitian manifolds; comments [C0]-[C1] point to Gauduchon
metrics and preserving positivity of the Hermitian metric along Hermitian Yang-Mills flow).

Formalized here are the exact analytic and matrix-positivity facts referenced in the thread:
(1) for a conformal factor exp(f) on a flat slice, d^2/dx^2(exp(f(x))) = (f''(x) + (f'(x))^2) *
    exp(f(x)), so the 1D Gauduchon harmonicity condition d^2/dx^2(exp(f)) = 0 holds iff
    f'' + (f')^2 = 0 (exemplified by f(x) = log(a x + b) on a x + b > 0);
(2) the exact self-dual / anti-self-dual Bogomolny bound: for any two vectors fp, fm : Fin n -> R,
    |(sum fp_i^2) - (sum fm_i^2)| <= (sum fp_i^2) + (sum fm_i^2), with equality iff fp = 0 or
    fm = 0 (instantons / anti-instantons minimize Yang-Mills energy in a topological sector);
(3) congruence preserves Hermitian symmetry and strict positive definiteness: for any invertible
    matrix g in GL_n(C) and positive definite Hermitian H, g^* H g is Hermitian and strictly
    positive definite;
(4) the scalar Hermitian Yang-Mills model ODE h'(t) = -lam * h(t) with initial value h(0) = h0 > 0
    has the unique solution h(t) = h0 * exp(-lam * t), which remains strictly positive for all t.

Not formalized: the Bando-Siu reflexive sheaf extension theorem across codimension-4 Hausdorff
singular sets on general Kähler or Gauduchon manifolds.

Credit: @yhay81
-/

def isPosDefH (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) : Prop := H.conjTranspose = H ∧ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (H.mulVec v)).re

theorem main : (∀ (f : ℝ → ℝ) (x : ℝ), (∀ᶠ s in nhds x, DifferentiableAt ℝ f s) → DifferentiableAt ℝ (deriv f) x → deriv (deriv (fun s => Real.exp (f s))) x = (deriv (deriv f) x + (deriv f x) ^ 2) * Real.exp (f x) ∧ (deriv (deriv (fun s => Real.exp (f s))) x = 0 ↔ deriv (deriv f) x + (deriv f x) ^ 2 = 0)) ∧ (∀ (a b x : ℝ), 0 < a * x + b → deriv (deriv (fun s => Real.exp (Real.log (a * s + b)))) x = 0) ∧ (∀ (n : ℕ) (fp fm : Fin n → ℝ), let sp := ∑ i : Fin n, (fp i) ^ 2; let sm := ∑ i : Fin n, (fm i) ^ 2; |sp - sm| ≤ sp + sm ∧ (|sp - sm| = sp + sm ↔ fp = 0 ∨ fm = 0)) ∧ (∀ (n : ℕ) (H g : Matrix (Fin n) (Fin n) ℂ), isPosDefH n H → IsUnit g.det → isPosDefH n (g.conjTranspose * H * g)) ∧ (∀ (lam h0 : ℝ) (h : ℝ → ℝ), 0 < h0 → (∀ t : ℝ, HasDerivAt h (-lam * h t) t) → h 0 = h0 → ∀ t : ℝ, h t = h0 * Real.exp (-lam * t) ∧ 0 < h t) := by sorry

end OMA.S_mo_270161
