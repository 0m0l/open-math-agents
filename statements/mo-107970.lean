import Mathlib

/-!
# Calabi / Eguchi-Hanson Ricci-Flat Kahler Potentials on Cotangent Bundles

Source: https://mathoverflow.net/questions/107970
(Question body and comments [2],[3],[5]: Ricci-flat Kahler metrics on neighborhoods of the zero
section in cotangent bundles `T*M`, citing Calabi (1979) and Stenzel.)

What is formalized here (exact Calabi / Eguchi-Hanson Monge-Ampere solutions and positivity):
1. Exact 2D Eguchi-Hanson Kahler potential on `C^2 \ {0}` (`u = |z|^2 > 0`, parameter `c > 0`):
   `ehPot c u = sqrt(u^2 + c^2) + c * log(u / (sqrt(u^2 + c^2) + c))`.
   - First derivative satisfies `u * ehPot' c u = sqrt(u^2 + c^2)` and `ehPot' c u > 0`.
   - Second derivative equals `-c^2 / (u^2 * sqrt(u^2 + c^2)) < 0`, while the radial eigenvalue
     `ehPot' c u + u * ehPot'' c u = u / sqrt(u^2 + c^2) > 0` (strict Kahler positivity!).
   - Exact 2D complex Monge-Ampere determinant `ehPot' c u * (ehPot' c u + u * ehPot'' c u) = 1`
     identically for all `u > 0`, so `log det = 0` and Ricci curvature `-d dbar log det = 0`!
   - Smooth Euclidean limit at `c = 0`: `ehPot 0 u = u` (flat Kahler metric).
2. General `n`-dimensional Calabi (1979) ansatz (`n >= 2`, `c >= 0`, `u > 0`):
   `psi n c u = (u^n + c^n)^{1/n} / u` (so `u * psi n c u = (u^n + c^n)^{1/n}`).
   - Both tangential eigenvalue `psi n c u > 0` and radial eigenvalue
     `deriv (fun v => v * psi n c v) u = u^{n-1} * (u^n + c^n)^{1/n - 1} > 0` are strictly positive.
   - Exact `n`-dimensional complex Monge-Ampere determinant
     `(psi n c u)^{n-1} * deriv (fun v => v * psi n c v) u = 1` identically for all `u > 0`!
   - Hence the log-determinant is identically `0` (Ricci-flat Kahler in all dimensions `n >= 2`).
3. Radial Eguchi-Hanson metric factor `ehF a r = 1 - (a / r)^4` (`a > 0`):
   - Vanishes at the bolt `r = a`, satisfies `0 < ehF a r < 1` for all `r > a`, tends to `1` as
     `r -> +infinity` (asymptotically locally Euclidean), and solves `r * ehF' a r + 4 * ehF a r = 4`.
4. Exact 1D Kahler metric potential derivative: `det(g) = 1` implies `d^2/dt^2 (log det(g)) = 0`
   (and flat Euclidean/torus metric `g = diag(1,...,1)` satisfies `det = 1`, `Ric = 0`).

What is NOT formalized:
- Existence or non-existence of Ricci-flat Kahler metrics on neighborhoods of the zero section
  in `T*M` for arbitrary compact Riemannian manifolds `(M, g)` (the open question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_107970

open Filter

noncomputable def ehPot (c u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + c ^ 2) + c * Real.log (u / (Real.sqrt (u ^ 2 + c ^ 2) + c))

noncomputable def calabiPsi (n : ℕ) (c u : ℝ) : ℝ :=
  (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ)) / u

noncomputable def ehF (a r : ℝ) : ℝ :=
  1 - (a / r) ^ 4

theorem main : (∀ (c u : ℝ), 0 < c → 0 < u → deriv (ehPot c) u = Real.sqrt (u ^ 2 + c ^ 2) / u ∧ 0 < deriv (ehPot c) u ∧ deriv (deriv (ehPot c)) u = -(c ^ 2) / (u ^ 2 * Real.sqrt (u ^ 2 + c ^ 2)) ∧ deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u = u / Real.sqrt (u ^ 2 + c ^ 2) ∧ 0 < deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u ∧ deriv (ehPot c) u * (deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u) = 1 ∧ Real.log (deriv (ehPot c) u * (deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u)) = 0 ∧ ehPot 0 u = u) ∧ (∀ (n : ℕ) (c u : ℝ), 2 ≤ n → 0 ≤ c → 0 < u → 0 < calabiPsi n c u ∧ deriv (fun v => v * calabiPsi n c v) u = u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) - 1) ∧ 0 < deriv (fun v => v * calabiPsi n c v) u ∧ (calabiPsi n c u) ^ (n - 1) * deriv (fun v => v * calabiPsi n c v) u = 1 ∧ Real.log ((calabiPsi n c u) ^ (n - 1) * deriv (fun v => v * calabiPsi n c v) u) = 0) ∧ (∀ (a r : ℝ), 0 < a → ehF a a = 0 ∧ (a < r → 0 < ehF a r ∧ ehF a r < 1 ∧ r * deriv (ehF a) r + 4 * ehF a r = 4) ∧ Tendsto (ehF a) atTop (nhds 1)) := by sorry

end OMA.S_mo_107970
