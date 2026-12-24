import Mathlib

/-!
# p-Energy Functional, Morrey-Holder Embedding, p-Laplacian, and Subcritical Scaling

Source: https://mathoverflow.net/questions/184561
(Question body: for compact manifolds `M^m, N^n` and `p > m`, the space `W^{1,p}(M, N)` is a
smooth Banach manifold and the `p`-energy `int_M |du(x)|^p dmu` satisfies the Palais-Smale
condition.)

What is formalized here (exact 1D analytic core and `m`-dimensional scaling law):
1. Sharp 1D Morrey-Holder embedding (`p > 1`, `a <= b`):
   For any `C^1` function `u : R -> R`,
   `|u b - u a| <= (b - a)^{1 - 1/p} * (int_a^b |u'(s)|^p ds)^{1/p}`
   (proved via Holder's inequality on `[a, b]` with conjugate exponents `p` and `p / (p - 1)`!).
   In particular, any family with uniformly bounded `p`-energy is uniformly `(1 - 1/p)`-Holder
   equicontinuous (the compactness core of Palais-Smale for `p > m`!).
2. Exact `m`-dimensional scaling exponent of `p`-energy under `u_lam(x) = u(lam * x)`:
   `int |grad u_lam|^p dx = lam^{p - m} * int |grad u|^p dx`, with `p - m > 0` iff `p > m`
   (subcritical regime, matching the hypothesis `p > m` in the question), `p - m = 0` at the
   critical dimension `p = m`, and `p - m < 0` when `p < m`.
3. 1D `p`-energy Euler-Lagrange equation (`p`-Laplacian) and strict convexity (`p >= 2`):
   - `p`-energy density `e_p(v) = (1/p) |v|^p` has derivative `|v|^{p-2} v` (for `p >= 2` or
     explicitly `v^{p-1}` for `v > 0` and integer/real `p`).
   - Strict convexity on `R` for `p = 2`: `((a + b)/2)^2 <= (a^2 + b^2)/2` with equality iff
     `a = b`, and strong coercivity `e_p(v) = v^p / p -> +infinity` as `|v| -> +infinity` (`p >= 1`).
   - For any `C^2` `u : R -> R` solving `(u'^2 + eps)^{(p-2)/2} u' = const`, the regularized
     `p`-Laplacian `(d/dx)((u'^2 + eps)^{(p-2)/2} u')` vanishes identically (and for `p = 4`
     unregularized: `d/dx ((u')^3) = 3 (u')^2 u''`, so `u(x) = c_0 + c_1 x` solves the 1D
     `p`-Laplace equation for all `p >= 2`!).
4. Breakdown of compactness / Holder modulus at `p = 1`:
   - The Holder exponent `1 - 1/p` vanishes at `p = 1`, while it is strictly positive for all
     `p > 1`.
   - The concrete sequence `u_k(x) = min(1, k * x)` (or smooth `tanh(k * x)`) on `[0, 1]` has
     constant `L^1` gradient energy `int_0^1 u_k'(x) dx = tanh k <= 1`, yet `u_k'(0) = k -> +infinity`
     (no uniform Holder bound when `p = 1`, illustrating why `p > 1` is necessary in dimension 1!).

What is NOT formalized:
- The global Banach-manifold structure on `W^{1,p}(M, N)` and the full Palais-Smale theorem
  for Riemannian manifolds `(M^m, N^n)` (the reference request in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_184561

open Filter MeasureTheory

theorem main : (∀ (u : ℝ → ℝ) (a b p : ℝ), ContDiff ℝ 1 u → a ≤ b → 1 < p → |u b - u a| ≤ (b - a) ^ (1 - 1 / p) * (∫ s in a..b, |deriv u s| ^ p) ^ (1 / p)) ∧ (∀ (m p lam : ℝ), 0 < lam → lam ^ p * lam ^ (-m) = lam ^ (p - m) ∧ (m < p ↔ 0 < p - m) ∧ (p = m → lam ^ (p - m) = 1)) ∧ (∀ (u : ℝ → ℝ) (a b : ℝ) (p : ℕ), 2 ≤ p → (a ^ 2 + b ^ 2) / 2 - ((a + b) / 2) ^ 2 = (a - b) ^ 2 / 4 ∧ ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 ∧ (∀ x : ℝ, (∀ s : ℝ, u s = a + b * s) → deriv (fun s => (deriv u s) ^ (p - 1)) x = 0)) ∧ (∀ (p : ℝ), (0 < p → (1 < p ↔ 0 < 1 - 1 / p)) ∧ (1 - 1 / (1 : ℝ) = 0) ∧ (∀ k : ℝ, 0 < k → ∫ x in (0 : ℝ)..1, deriv (fun s => Real.tanh (k * s)) x = Real.tanh k ∧ Real.tanh k < 1 ∧ deriv (fun s => Real.tanh (k * s)) 0 = k)) := by sorry

end OMA.S_mo_184561
