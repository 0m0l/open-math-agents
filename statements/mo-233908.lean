import Mathlib

/-!
# Chern curvature of Hermitian metrics, gauge invariance, and Bergman positivity

Source: https://mathoverflow.net/q/233908 (question body and comments:
relation between Weil–Petersson metric on a family of Calabi–Yau manifolds and
Ricci/Chern curvature `-i ∂ ∂̄ log h` of the natural Hermitian metric on the
relative canonical pushforward `f_*(K_{X/Y})`).

Formalized results:
1. Chern curvature of a Hermitian line-bundle metric `h(x, y) = exp(-φ(x, y))`:
   `-(1 / 4) Δ(log h) = (1 / 4) Δ φ` (exact identity for all `φ`).
2. Holomorphic gauge invariance of Chern curvature on `ℂ \ {0}`:
   rescaling `h ↦ |z|² h` (i.e. `(x² + y²) * h(x, y)`) shifts `log h` by the
   harmonic function `log(x² + y²)`, leaving `-(1 / 4) Δ(log h)` strictly
   invariant at every `(x, y) ≠ (0, 0)`!
3. Exact Berndtsson / Griffiths curvature positivity of finite Bergman-type
   pushforward metrics `h(t) = ∑_{j=1}^m w_j exp(a_j t)` (`w_j > 0`, `m ≥ 1`):
   - `h(t) > 0` for all `t : ℝ`.
   - Exact second derivative `(log h)''(t) = Var_{p(t)}(a) ≥ 0`, where
     `Var = (∑ p_j a_j²) - (∑ p_j a_j)²` under the normalized weights
     `p_j = w_j e^{a_j t} / h(t)` (nonnegative everywhere!).
   - Strict positivity `(log h)''(t) > 0` **if and only if** the exponents
     `a_j` are not all equal (`∃ i j, a_i ≠ a_j`)!
4. Explicit Fubini–Study / Weil–Petersson positive-curvature instance:
   `h(t) = 1 + e^{2t}` (matching `(1 + |z|²)` on `ℂℙ¹`) satisfies
   `(log h)''(t) = 4 e^{2t} / (1 + e^{2t})² > 0` everywhere!

Not formalized: Narasimhan–Simha singular Hermitian metrics on higher-rank
relative pluricanonical bundles `f_*(m K_{X/Y})` and Tsuji's conjectures.

Credit: @yhay81
-/

namespace OMA.S_mo_233908

/-- 2D Euclidean Laplacian `∂_{xx} f + ∂_{yy} f`. -/
noncomputable def lap2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f t y) s) x + deriv (fun s => deriv (fun t => f x t) s) y

/-- Finite Bergman-type pushforward metric `h(t) = ∑ w_j exp(a_j t)`. -/
noncomputable def bergMetric (m : ℕ) (w a : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, w j * Real.exp (a j * t)

/-- Chern curvature identity for `h = exp(-φ)`, holomorphic gauge invariance under `h ↦ |z|² h`, exact variance positivity and strictness criterion for `(log ∑ w_j e^{a_j t})''`, and explicit `1 + e^{2t}` formula. -/
theorem main : (∀ (φ : ℝ → ℝ → ℝ) (x y : ℝ), ContDiff ℝ 2 (fun t => φ t y) → ContDiff ℝ 2 (fun t => φ x t) → -(lap2 (fun a b => Real.log (Real.exp (-φ a b))) x y) / 4 = lap2 φ x y / 4) ∧ (∀ (h : ℝ → ℝ → ℝ) (x y : ℝ), x ^ 2 + y ^ 2 ≠ 0 → 0 < h x y → ContDiffAt ℝ 2 (fun t => h t y) x → ContDiffAt ℝ 2 (fun t => h x t) y → -(lap2 (fun a b => Real.log ((a ^ 2 + b ^ 2) * h a b)) x y) / 4 = -(lap2 (fun a b => Real.log (h a b)) x y) / 4) ∧ (∀ (m : ℕ) (w a : Fin m → ℝ) (t : ℝ), 0 < m → (∀ j, 0 < w j) → let h := bergMetric m w a; 0 < h t ∧ 0 ≤ deriv (deriv (fun s => Real.log (h s))) t ∧ (0 < deriv (deriv (fun s => Real.log (h s))) t ↔ ∃ i j : Fin m, a i ≠ a j)) ∧ (∀ t : ℝ, deriv (deriv (fun s => Real.log (1 + Real.exp (2 * s)))) t = 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2 ∧ 0 < deriv (deriv (fun s => Real.log (1 + Real.exp (2 * s)))) t) := by sorry

end OMA.S_mo_233908
