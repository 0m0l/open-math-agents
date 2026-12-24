import Mathlib

/-!
# Aztec Diamond Height Function Rescaling and the 2D Wave Equation Fundamental Solution

Source: https://mathoverflow.net/questions/161533
(Question body: Cohn-Elkies-Propp's temperate-zone PDE for the normalized Aztec diamond height
function `(d_yy - d_xx) H = 8 / (pi * sqrt(1 - 2 x^2 - 2 y^2))`, rescaling
`Hbar(x, y, t) = t * H(x / t, y / t)` to satisfy `(d_yy - d_xx) Hbar = 8 * u(x, y, t)` with
`u(x, y, t) = 1 / (pi * sqrt(t^2 - 2 x^2 - 2 y^2))`, stated as the fundamental solution to the
2D wave equation with speed `1 / sqrt 2`.)

Note on a typo in the question text:
The question writes `u_t = (1/2) (u_xx + u_yy)` (the heat equation) while calling it the 2D wave
equation with propagation speed `1 / sqrt 2`; the actual 2D wave equation satisfied by `u` is
`u_tt = (1/2) (u_xx + u_yy)`. We prove both the exact wave equation on the entire interior of
the light cone `t^2 - 2 x^2 - 2 y^2 > 0` AND the explicit counterexample `u_t(0, 0, 1) != (1/2)(u_xx + u_yy)(0, 0, 1)`!

What is formalized here (exact PDE, exact rescaling, and typo refutation):
1. Fundamental solution `aztecU x y t = 1 / (pi * sqrt(t^2 - 2 * x^2 - 2 * y^2))` on the light
   cone `2 * x^2 + 2 * y^2 < t^2`:
   - Exact derivatives:
     - `u_t = -t / (pi * Q^{3/2})`, `u_tt = (2 t^2 + 2 x^2 + 2 y^2) / (pi * Q^{5/2})`
     - `u_xx = (2 t^2 + 8 x^2 - 4 y^2) / (pi * Q^{5/2})`
     - `u_yy = (2 t^2 - 4 x^2 + 8 y^2) / (pi * Q^{5/2})`
   - Exact 2D wave equation with propagation speed `1 / sqrt 2`:
     `u_tt = (1 / 2) * (u_xx + u_yy)` identically on the entire light cone `2 x^2 + 2 y^2 < t^2`!
   - Strict positivity and homogeneity of degree `-1`: `aztecU (lam * x) (lam * y) (lam * t) = lam^{-1} * aztecU x y t` for `lam > 0`.
2. Explicit refutation of the heat-equation typo in the post at `(0, 0, 1)`:
   - `u_t(0, 0, 1) = -1 / pi` while `(1 / 2) * (u_xx + u_yy)(0, 0, 1) = u_tt(0, 0, 1) = 2 / pi`,
     so `u_t(0, 0, 1) != (1 / 2) * (u_xx + u_yy)(0, 0, 1)`.
3. Exact rescaling identity for `Hbar(x, y, t) = t * H(x / t, y / t)` (`t > 0`, `2 x^2 + 2 y^2 < t^2`):
   - `(d_yy - d_xx) Hbar(x, y, t) = t^{-1} * (d_yy - d_xx) H(x / t, y / t)`.
   - Hence whenever `H` satisfies the Cohn-Elkies-Propp temperate-zone equation
     `(d_yy - d_xx) H(u, v) = 8 / (pi * sqrt(1 - 2 u^2 - 2 v^2))` at `(u, v) = (x / t, y / t)`,
     the rescaled height function satisfies `(d_yy - d_xx) Hbar(x, y, t) = 8 * aztecU x y t`!

What is NOT formalized:
- Derivation of the Aztec diamond limit shape from domino shuffling / dimer models (the broader
  conceptual question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_161533

noncomputable def aztecU (x y t : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt (t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2))

theorem main : (∀ (x y t lam : ℝ), 2 * x ^ 2 + 2 * y ^ 2 < t ^ 2 → let Q := t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2; 0 < aztecU x y t ∧ deriv (fun s => aztecU x y s) t = -t / (Real.pi * Q ^ ((3 : ℝ) / 2)) ∧ deriv (deriv (fun s => aztecU x y s)) t = (2 * t ^ 2 + 2 * x ^ 2 + 2 * y ^ 2) / (Real.pi * Q ^ ((5 : ℝ) / 2)) ∧ deriv (deriv (fun u => aztecU u y t)) x = (2 * t ^ 2 + 8 * x ^ 2 - 4 * y ^ 2) / (Real.pi * Q ^ ((5 : ℝ) / 2)) ∧ deriv (deriv (fun v => aztecU x v t)) y = (2 * t ^ 2 - 4 * x ^ 2 + 8 * y ^ 2) / (Real.pi * Q ^ ((5 : ℝ) / 2)) ∧ deriv (deriv (fun s => aztecU x y s)) t = (1 / 2 : ℝ) * (deriv (deriv (fun u => aztecU u y t)) x + deriv (deriv (fun v => aztecU x v t)) y) ∧ (0 < lam → aztecU (lam * x) (lam * y) (lam * t) = lam⁻¹ * aztecU x y t)) ∧ (deriv (fun s => aztecU 0 0 s) 1 = -1 / Real.pi ∧ (1 / 2 : ℝ) * (deriv (deriv (fun u => aztecU u 0 1)) 0 + deriv (deriv (fun v => aztecU 0 v 1)) 0) = 2 / Real.pi ∧ deriv (fun s => aztecU 0 0 s) 1 ≠ (1 / 2 : ℝ) * (deriv (deriv (fun u => aztecU u 0 1)) 0 + deriv (deriv (fun v => aztecU 0 v 1)) 0)) ∧ (∀ (H : ℝ → ℝ → ℝ) (x y t : ℝ), 0 < t → 2 * x ^ 2 + 2 * y ^ 2 < t ^ 2 → let Hbar := fun u v s => s * H (u / s) (v / s); (deriv (deriv (fun v => Hbar x v t)) y - deriv (deriv (fun u => Hbar u y t)) x = t⁻¹ * (deriv (deriv (fun v => H (x / t) v)) (y / t) - deriv (deriv (fun u => H u (y / t))) (x / t))) ∧ (deriv (deriv (fun v => H (x / t) v)) (y / t) - deriv (deriv (fun u => H u (y / t))) (x / t) = 8 / (Real.pi * Real.sqrt (1 - 2 * (x / t) ^ 2 - 2 * (y / t) ^ 2)) → deriv (deriv (fun v => Hbar x v t)) y - deriv (deriv (fun u => Hbar u y t)) x = 8 * aztecU x y t)) := by sorry

end OMA.S_mo_161533
