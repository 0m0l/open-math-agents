import Mathlib

/-!
# Singular Conformal Metrics |f(z)|^2 dz d(bar z) on Riemann Surfaces and Their Laplacians

Source: https://mathoverflow.net/questions/325284
(Question body: compact Riemann surface with metric locally `g = f(z) conj(f(z)) dz dzbar`,
where `f` is meromorphic with finite pole order `N`, asking about the spectrum of the
associated Laplacian on the smooth locus and whether it is bounded from below.)

What is formalized here (exact local differential geometry, spectral lower bound, and
monomial singularity classification):
1. Conformal flatness of `g = (u^2 + v^2)(dx^2 + dy^2)` for any `C^2` Cauchy-Riemann pair
   `(u, v)` (`u_x = v_y`, `u_y = -v_x`) away from zeros (`u^2 + v^2 > 0`):
   - Both `u` and `v` are harmonic (`Delta u = 0`, `Delta v = 0`).
   - `log(u^2 + v^2)` is harmonic (`Delta log(u^2 + v^2) = 0`), so the Gaussian curvature
     `K_g = -(1 / (2(u^2 + v^2))) Delta log(u^2 + v^2)` vanishes identically on the smooth
     locus `{f != 0}`!
2. Conformal Dirichlet energy invariance and Laplacian lower bound:
   - For any conformal factor `rho > 0`: pointwise `rho^{-1} |nabla h|^2 * rho = |nabla h|^2`
     and `-(Delta_g h) = -rho^{-1} Delta h`; hence the quadratic form `integral rho * (-Delta_g h) h`
     equals `integral |nabla h|^2 >= 0`, so every eigenvalue `lam` of `-Delta_g` with nonzero
     eigenfunction satisfies `0 <= lam`!
   - On the punctured cylinder `z = exp(-t + i theta)`, the flat cylinder operator
     `L = -d_t^2 - d_theta^2` has exact nonnegative eigenvalues `omega^2 + k^2 >= 0` on
     `sin(omega t) cos(k theta)`.
3. Exact monomial singularity model `f(z) = z^m` (`m : Z`), metric `g = r^{2m} (dr^2 + r^2 dtheta^2)`:
   - Radial distance integral `integral_eps^1 r^m dr`: finite limit `1 / (m + 1)` for `m >= 0`
     (incomplete at `z = 0`), logarithmic divergence `-log eps -> +infinity` for `m = -1`
     (complete cylindrical end), and power divergence `(eps^{m+1} - 1) / (-m - 1) -> +infinity`
     for `m <= -2` (complete end).
   - Area integral `integral_eps^1 r^{2m + 1} dr`: finite limit `1 / (2m + 2)` for `m >= 0`,
     and divergent (`-> +infinity`) for all `m <= -1`!

What is NOT formalized:
- Self-adjoint extensions, boundary conditions, and discreteness/essential spectrum of the
  Laplacian on the full punctured Riemann surface (as noted in the thread comments).

Conventions:
- `pDeriv2 j h p = deriv (fun s => h (Function.update p j s)) (p j)`.
- `lap2 h p = pDeriv2 0 (pDeriv2 0 h) p + pDeriv2 1 (pDeriv2 1 h) p`.

Credit: @yhay81
-/

namespace OMA.S_mo_325284

open Filter MeasureTheory

noncomputable def pDeriv2 (j : Fin 2) (h : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  deriv (fun s => h (Function.update p j s)) (p j)

noncomputable def lap2 (h : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  pDeriv2 0 (pDeriv2 0 h) p + pDeriv2 1 (pDeriv2 1 h) p

noncomputable def gaussCurvConf (ρ : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  -(1 / (2 * ρ p)) * lap2 (fun q => Real.log (ρ q)) p

theorem main : (∀ (u v : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 v → (∀ q, pDeriv2 0 u q = pDeriv2 1 v q) → (∀ q, pDeriv2 1 u q = -pDeriv2 0 v q) → 0 < u p ^ 2 + v p ^ 2 → lap2 u p = 0 ∧ lap2 v p = 0 ∧ lap2 (fun q => Real.log (u q ^ 2 + v q ^ 2)) p = 0 ∧ gaussCurvConf (fun q => u q ^ 2 + v q ^ 2) p = 0) ∧ (∀ (ρ gx gy lam E0 : ℝ) (ω k t θ : ℝ), (0 < ρ → (ρ⁻¹ * (gx ^ 2 + gy ^ 2)) * ρ = gx ^ 2 + gy ^ 2 ∧ 0 ≤ ρ⁻¹ * (gx ^ 2 + gy ^ 2)) ∧ (0 < E0 → lam * E0 = gx ^ 2 + gy ^ 2 → 0 ≤ lam) ∧ (let φ := fun (s : ℝ) (a : ℝ) => Real.sin (ω * s) * Real.cos (k * a); -(deriv (deriv (fun s => φ s θ)) t + deriv (deriv (fun a => φ t a)) θ) = (ω ^ 2 + k ^ 2) * φ t θ ∧ 0 ≤ ω ^ 2 + k ^ 2)) ∧ (∀ (m : ℤ) (ε : ℝ), (0 ≤ m → (0 < ε → ε ≤ 1 → ∫ r in ε..1, r ^ (m : ℝ) = (1 - ε ^ ((m : ℝ) + 1)) / ((m : ℝ) + 1)) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (m : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / ((m : ℝ) + 1)))) ∧ (m = -1 → (0 < ε → ε ≤ 1 → ∫ r in ε..1, r ^ (m : ℝ) = -Real.log ε) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (m : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧ (m ≤ -2 → (0 < ε → ε ≤ 1 → ∫ r in ε..1, r ^ (m : ℝ) = (ε ^ ((m : ℝ) + 1) - 1) / (-(m : ℝ) - 1)) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (m : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧ (0 ≤ m → Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (2 * (m : ℝ) + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * (m : ℝ) + 2)))) ∧ (m ≤ -1 → Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (2 * (m : ℝ) + 1)) (nhdsWithin 0 (Set.Ioi 0)) atTop)) := by sorry

end OMA.S_mo_325284
