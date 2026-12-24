import Mathlib

/-!
# 3D Biot-Savart Kernel, Cutoff Integrability, and Smooth Beltrami Navier-Stokes Flows

Source: https://mathoverflow.net/questions/420476
(Question body: 3D incompressible Navier-Stokes with smooth compactly supported vorticity
`omega_0`, splitting the Biot-Savart kernel `K` into `B_1(0)` and `B_1(0)^c` to bound
`u_0 = K * omega_0` in `L^p(R^3)`.)

What is formalized here:
1. 3D Biot-Savart vector kernel `bsK x = -(1 / (4 pi |x|^3)) x` (for `x != 0`):
   - Scaling homogeneity `bsK (lam • x) = lam^{-2} • bsK x` for `lam > 0`.
   - Exact divergence-free identity `sum_j partial_j (bsK x j) = 0` for `x != 0`.
   - Cross-product Biot-Savart integrand `bsCross x w = bsK x x w`: orthogonality to both
     `bsK x` and `w`, and pointwise bound `|bsCross x w|^2 <= |bsK x|^2 |w|^2`.
2. Exact radial cutoff integrals for `|K(r)| = r^{-2}` in `R^3` (volume element `r^2 dr`):
   - Near-field `L^q(B_1)` for `1 <= q < 3/2`:
     `integral_eps^1 r^{2 - 2q} dr = (1 - eps^{3 - 2q}) / (3 - 2q) -> 1 / (3 - 2q)` as `eps -> 0+`.
   - Critical endpoint `q = 3/2` failure (honestly correcting the question body's `L^{3/2}(B_1)`
     claim): `integral_eps^1 r^{-1} dr = -log eps -> +infinity` as `eps -> 0+` (so `K` is only
     in weak-`L^{3/2}`, not strong `L^{3/2}(B_1)`).
   - Far-field `L^q(B_1^c)` for `q > 3/2`:
     `integral_1^R r^{2 - 2q} dr = (1 - R^{3 - 2q}) / (2q - 3) -> 1 / (2q - 3)` as `R -> +infinity`
     (in particular, `1 / 3` at `q = 3`).
   - Young convolution exponent check: `1 + 1/p = 1/3 + 3/4` yields `p = 12`.
3. Exact smooth globally decaying 3D incompressible Navier-Stokes solutions from Beltrami
   (Arnold-Beltrami-Childress) flows:
   `abcU A B C nu t x = exp(-nu t) * (A sin x_2 + C cos x_1, B sin x_0 + A cos x_2, C sin x_1 + B cos x_0)`,
   with pressure `abcP A B C nu t x = -(1/2) |abcU(t, x)|^2`:
   - Divergence-free `div u = 0`.
   - Exact Beltrami vorticity `curl u = u`.
   - Exact Lamb vector vanishing `u x curl u = 0` and Bernoulli form `(u . grad) u = grad((1/2) |u|^2)`.
   - Solves the full 3D incompressible Navier-Stokes PDE `u_t + (u . grad) u + grad p = nu Delta u`.
   - Exact uniform energy/supremum decay `|u(t, x)|^2 <= exp(-2 nu t) * 4 (A^2 + B^2 + C^2)` for all `t, x`.
4. Curl of any `C^2` gradient vanishes identically (so pressure drops out of the 3D vorticity
   equation).

What is NOT formalized:
- Global regularity or weak-to-strong uniqueness of general 3D Navier-Stokes solutions from
  `L^1 cap L^infinity` initial vorticity.

Conventions:
- `pDeriv3 j f x = deriv (fun s => f (Function.update x j s)) (x j)`.
- `dot3 u v = sum_{j : Fin 3} u j * v j`, `cross3 u v` is the standard 3D cross product.

Credit: @yhay81
-/

namespace OMA.S_mo_420476

open Filter MeasureTheory

noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, u j * v j

noncomputable def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

noncomputable def pDeriv3 (j : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

noncomputable def bsK (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => -x j / (4 * Real.pi * (Real.sqrt (normSq3 x)) ^ 3)

noncomputable def abcU (A B C ν t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (-ν * t) * (A * Real.sin (x 2) + C * Real.cos (x 1)),
    Real.exp (-ν * t) * (B * Real.sin (x 0) + A * Real.cos (x 2)),
    Real.exp (-ν * t) * (C * Real.sin (x 1) + B * Real.cos (x 0))]

noncomputable def abcP (A B C ν t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * normSq3 (abcU A B C ν t x)

theorem main : (∀ (x w : Fin 3 → ℝ) (lam : ℝ), x ≠ 0 → 0 < lam → bsK (lam • x) = (lam ^ 2)⁻¹ • bsK x ∧ ∑ j : Fin 3, pDeriv3 j (fun y => bsK y j) x = 0 ∧ dot3 (bsK x) (cross3 (bsK x) w) = 0 ∧ dot3 w (cross3 (bsK x) w) = 0 ∧ normSq3 (cross3 (bsK x) w) ≤ normSq3 (bsK x) * normSq3 w) ∧ (∀ (q ε R : ℝ), (1 ≤ q → q < 3 / 2 → (0 < ε → ε ≤ 1 → ∫ r in ε..1, r ^ (2 - 2 * q) = (1 - ε ^ (3 - 2 * q)) / (3 - 2 * q)) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (2 - 2 * q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (3 - 2 * q)))) ∧ ((0 < ε → ε ≤ 1 → ∫ r in ε..1, r ^ (-(1 : ℝ)) = -Real.log ε) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (-(1 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧ (3 / 2 < q → (1 ≤ R → ∫ r in (1 : ℝ)..R, r ^ (2 - 2 * q) = (1 - R ^ (3 - 2 * q)) / (2 * q - 3)) ∧ Tendsto (fun L : ℝ => ∫ r in (1 : ℝ)..L, r ^ (2 - 2 * q)) atTop (nhds (1 / (2 * q - 3)))) ∧ (1 + (1 / 12 : ℝ) = 1 / 3 + 3 / 4)) ∧ (∀ (A B C ν t : ℝ) (x : Fin 3 → ℝ), ∑ j : Fin 3, pDeriv3 j (fun y => abcU A B C ν t y j) x = 0 ∧ (![pDeriv3 1 (fun y => abcU A B C ν t y 2) x - pDeriv3 2 (fun y => abcU A B C ν t y 1) x, pDeriv3 2 (fun y => abcU A B C ν t y 0) x - pDeriv3 0 (fun y => abcU A B C ν t y 2) x, pDeriv3 0 (fun y => abcU A B C ν t y 1) x - pDeriv3 1 (fun y => abcU A B C ν t y 0) x] = abcU A B C ν t x) ∧ (∀ j : Fin 3, deriv (fun s => abcU A B C ν s x j) t + (∑ i : Fin 3, abcU A B C ν t x i * pDeriv3 i (fun y => abcU A B C ν t y j) x) + pDeriv3 j (abcP A B C ν t) x = ν * ∑ i : Fin 3, pDeriv3 i (pDeriv3 i (fun y => abcU A B C ν t y j)) x) ∧ normSq3 (abcU A B C ν t x) ≤ Real.exp (-2 * ν * t) * (4 * (A ^ 2 + B ^ 2 + C ^ 2))) ∧ (∀ (p : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ), ContDiff ℝ 2 p → pDeriv3 1 (pDeriv3 2 p) x = pDeriv3 2 (pDeriv3 1 p) x ∧ pDeriv3 2 (pDeriv3 0 p) x = pDeriv3 0 (pDeriv3 2 p) x ∧ pDeriv3 0 (pDeriv3 1 p) x = pDeriv3 1 (pDeriv3 0 p) x) := by sorry

end OMA.S_mo_420476
