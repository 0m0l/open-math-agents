import Mathlib

namespace OMA.S_mo_511195

/-!
# Parabolic fixed point at the Mandelbrot cardioid cusp c = 1/4 and Fatou dynamics

Source: https://mathoverflow.net/q/511195 (question body highlights the real cardioid cusp
c = 1/4 of quadratic polynomials f_c(z) = z^2 + c as a parabolic fixed point of multiplier 1).

Formalized here are the exact algebraic and dynamical properties of this parabolic bifurcation:
(1) uniqueness of the multiplier-1 parabolic cusp: for any complex parameters (c, z0),
    f_c(z0) = z0 and deriv f_c z0 = 1 if and only if z0 = 1/2 and c = 1/4;
(2) exact conjugacy to the Fatou normal form: setting w = z - 1/2 conjugates f_{1/4}(z) = z^2 + 1/4
    to g(w) = w + w^2, which satisfies g(0) = 0 and g'(0) = 1;
(3) repelling direction (w0 > 0): the orbit g^[n](w0) is strictly increasing and escapes to +infty;
(4) attracting Fatou petal (-1 < w0 < 0): the orbit g^[n](w0) remains in (-1, 0), is strictly
    increasing, satisfies the sharp quantitative attraction rate 0 < -g^[n](w0) <= 1 / (n + 1/(-w0)),
    and converges to 0 as n -> infinity;
(5) beyond the cusp (real c > 1/4): f_c has no real fixed points and every real orbit escapes
    to +infty.

Not formalized: the Petersen-Roesch homeomorphism M_1 ~= M or Cartan parabolic geometries
(background context mentioned in the post).

Credit: @yhay81
-/

def quadF (c z : ℂ) : ℂ := z ^ 2 + c

def quadR (c x : ℝ) : ℝ := x ^ 2 + c

def fatouG (w : ℝ) : ℝ := w + w ^ 2

theorem main : (∀ c z0 : ℂ, (quadF c z0 = z0 ∧ deriv (quadF c) z0 = 1) ↔ (z0 = 1 / 2 ∧ c = 1 / 4)) ∧ (∀ w : ℝ, quadR (1 / 4) (w + 1 / 2) - 1 / 2 = fatouG w ∧ fatouG 0 = 0 ∧ deriv fatouG 0 = 1) ∧ (∀ w0 : ℝ, 0 < w0 → StrictMono (fun n : ℕ => fatouG^[n] w0) ∧ Filter.Tendsto (fun n : ℕ => fatouG^[n] w0) Filter.atTop Filter.atTop) ∧ (∀ w0 : ℝ, -1 < w0 → w0 < 0 → (∀ n : ℕ, -1 < fatouG^[n] w0 ∧ fatouG^[n] w0 < 0 ∧ -fatouG^[n] w0 ≤ 1 / ((n : ℝ) + 1 / (-w0))) ∧ StrictMono (fun n : ℕ => fatouG^[n] w0) ∧ Filter.Tendsto (fun n : ℕ => fatouG^[n] w0) Filter.atTop (nhds 0)) ∧ (∀ c : ℝ, 1 / 4 < c → (∀ x : ℝ, quadR c x ≠ x) ∧ ∀ x0 : ℝ, Filter.Tendsto (fun n : ℕ => (quadR c)^[n] x0) Filter.atTop Filter.atTop) := by sorry

end OMA.S_mo_511195
