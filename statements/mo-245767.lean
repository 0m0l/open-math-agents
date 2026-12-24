import Mathlib

/-!
# Poincare-Growth Singular Hermitian Metrics and Kawamata Metric Bounds

Source: https://mathoverflow.net/q/245767
(Question body: whether the curvature current `i Theta_h` of Kawamata's singular
Hermitian metric `h` has Poincare growth near the boundary divisor.)

What is formalized here (exact curvature, cusp area, growth domination, and
positivity/monotonicity foundations for Poincare-growth and Kawamata-type metrics):
1. Model Poincare-type Hermitian weight `poincWt ell m (x, y) = r^{2 ell} (-log r)^m`
   (`r = sqrt(x^2 + y^2)`, `0 < r < 1`, `m > 0`):
   the monomial factor `r^{2 ell}` is harmonic on the punctured disk, and the
   exact 2D Laplacian satisfies
   `Delta log(poincWt ell m (x, y)) = -m / (r^2 (-log r)^2)`,
   so the curvature coefficient `omega_P = -(1/4) Delta log(poincWt ell m) = m / (4 r^2 (-log r)^2)`
   is strictly positive and has constant Gaussian curvature
   `K = -(1 / (4 omega_P)) Delta log(omega_P) = -2 / m`.
2. Finite cusp area: exact antiderivative `d/dr (1 / (-log r)) = 1 / (r (-log r)^2)`
   gives `integral_eps^R 1 / (r (-log r)^2) dr = 1 / (-log R) - 1 / (-log eps)`,
   converging to the finite limit `1 / (-log R)` as `eps -> 0^+`.
3. Poincare growth vs. algebraic poles: for every `alpha > 0` and `m in R`,
   `r^alpha * (-log r)^m -> 0` as `r -> 0^+`, while `(-log r)^m -> +infty` for `m > 0`.
4. Kawamata fiber-integral model `kawMod k w f = (sum_j w_j |f_j|^{2/k})^k` (`k > 0`, `w_j >= 0`):
   non-negativity, Hermitian homogeneity `kawMod k w (c . f) = |c|^2 * kawMod k w f`,
   monotonicity under pointwise domination, and strict positivity when some `w_j f_j != 0`.
5. Log-sum-exp convexity (discrete Berndtsson/Griffiths curvature positivity):
   for `w_j >= 0` with `sum_j w_j > 0` and `C^2` functions `phi_j : R -> R`,
   `psi(t) = log (sum_j w_j exp(phi_j(t)))` satisfies
   `psi''(t) >= sum_j p_j(t) phi_j''(t)` (non-negative variance term), hence is convex
   whenever every `phi_j` is convex.
6. Monotonicity in `k = m!` for probability weights (`sum_j w_j = 1`, `w_j >= 0`):
   for `0 < k1 <= k2` and `a_j >= 0`, `(sum_j w_j a_j^{2/k2})^{k2} <= (sum_j w_j a_j^{2/k1})^{k1}`
   by Jensen's inequality.

What is NOT formalized:
- The global complex-analytic answer to MO 245767 on higher-dimensional algebraic
  families of canonical/log-canonical varieties (Poincare growth of `i Theta_h` for
  arbitrary Kawamata metrics).

Conventions:
- `lap2 f (x, y) = d_x^2 f(x, y) + d_y^2 f(x, y)`.
- `poincWt ell m (x, y) = (x^2 + y^2)^ell * (-Real.log (sqrt (x^2 + y^2)))^m`.

Credit: @yhay81
-/

namespace OMA.S_mo_245767

open Filter MeasureTheory

noncomputable def lap2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun x => f (x, p.2))) p.1 + deriv (deriv (fun y => f (p.1, y))) p.2

noncomputable def poincWt (ℓ m : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2) ^ ℓ * (-Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ^ m

noncomputable def poincOmega (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  m / (4 * (p.1 ^ 2 + p.2 ^ 2) * (-Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ^ 2)

noncomputable def kawMod (n : ℕ) (k : ℝ) (w : Fin n → ℝ) (f : Fin n → ℂ) : ℝ :=
  (∑ j : Fin n, w j * ‖f j‖ ^ ((2 : ℝ) / k)) ^ k

noncomputable def logSumExp (n : ℕ) (w : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ j : Fin n, w j * Real.exp (φ j t))

theorem main : (∀ (ℓ m : ℝ) (p : ℝ × ℝ), 0 < m → 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < 1 → lap2 (fun q => Real.log (q.1 ^ 2 + q.2 ^ 2)) p = 0 ∧ lap2 (fun q => Real.log (poincWt ℓ m q)) p = -m / ((p.1 ^ 2 + p.2 ^ 2) * (-Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ^ 2) ∧ -(1 / 4 : ℝ) * lap2 (fun q => Real.log (poincWt ℓ m q)) p = poincOmega m p ∧ 0 < poincOmega m p ∧ -(1 / (4 * poincOmega m p)) * lap2 (fun q => Real.log (poincOmega m q)) p = -2 / m) ∧ (∀ (ε R : ℝ), 0 < ε → ε ≤ R → R < 1 → (∫ r in ε..R, 1 / (r * (-Real.log r) ^ 2)) = 1 / (-Real.log R) - 1 / (-Real.log ε)) ∧ (∀ (R : ℝ), 0 < R → R < 1 → Tendsto (fun ε : ℝ => ∫ r in ε..R, 1 / (r * (-Real.log r) ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (-Real.log R)))) ∧ (∀ (α m : ℝ), 0 < α → Tendsto (fun r : ℝ => r ^ α * (-Real.log r) ^ m) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ (0 < m → Tendsto (fun r : ℝ => (-Real.log r) ^ m) (nhdsWithin 0 (Set.Ioi 0)) atTop)) ∧ (∀ (n : ℕ) (k : ℝ) (w : Fin n → ℝ) (f g : Fin n → ℂ) (c : ℂ), 0 < k → (∀ j, 0 ≤ w j) → 0 ≤ kawMod n k w f ∧ kawMod n k w (fun j => c * f j) = ‖c‖ ^ 2 * kawMod n k w f ∧ ((∀ j, ‖f j‖ ≤ ‖g j‖) → kawMod n k w f ≤ kawMod n k w g) ∧ ((∃ j, 0 < w j ∧ f j ≠ 0) → 0 < kawMod n k w f)) ∧ (∀ (n : ℕ) (w : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (t : ℝ), (∀ j, 0 ≤ w j) → (∃ j, 0 < w j) → (∀ j, ContDiff ℝ 2 (φ j)) → (∑ j : Fin n, w j * Real.exp (φ j t) * deriv (deriv (φ j)) t) / (∑ j : Fin n, w j * Real.exp (φ j t)) ≤ deriv (deriv (logSumExp n w φ)) t ∧ ((∀ j s, 0 ≤ deriv (deriv (φ j)) s) → ConvexOn ℝ Set.univ (logSumExp n w φ))) ∧ (∀ (n : ℕ) (k1 k2 : ℝ) (w a : Fin n → ℝ), 0 < k1 → k1 ≤ k2 → (∀ j, 0 ≤ w j) → (∑ j : Fin n, w j) = 1 → (∀ j, 0 ≤ a j) → (∑ j : Fin n, w j * a j ^ ((2 : ℝ) / k2)) ^ k2 ≤ (∑ j : Fin n, w j * a j ^ ((2 : ℝ) / k1)) ^ k1) := by sorry

end OMA.S_mo_245767
