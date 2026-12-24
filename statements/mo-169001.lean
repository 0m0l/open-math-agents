import Mathlib

/-!
# Monotonicity Formulas for Quadratic Dirichlet and Symmetric-Gradient Energies

Source: https://mathoverflow.net/q/169001 (question body defining `e(u) = (∇u + ∇uᵀ)/2`
and `f(r) = r^{-α} ∫_{B_r} (A e(u), e(u))`, the scalar harmonic example `-Δ u = 0` with
`α = n - 1`, and comment `[1]` noting trivial monotonicity for `α ≤ 0` in the elliptic case).

We formalize four exact, self-contained parts of this setup:
1. **Trivial monotonicity for `α ≤ 0` (comment `[1]`):** for any nonnegative monotone
   nondecreasing energy `E : ℝ → ℝ` on `(0, ∞)` and any `α ≤ 0`, `r ↦ r^{-α} E(r)` is
   monotone nondecreasing on `(0, ∞)`.
2. **Exact differential criterion for `f(r) = r^{-α} ∫_0^r g(s) ds`:** for continuous
   `g : ℝ → ℝ` and `r > 0`, `f'(r) = r^{-α - 1} (r g(r) - α ∫_0^r g(s) ds)`, hence
   `0 ≤ f'(r) ↔ α ∫_0^r g(s) ds ≤ r g(r)`.
3. **Symmetric/skew decomposition and elasticity energy positivity:** for any square
   matrix `M : Matrix (Fin n) (Fin n) ℝ`, setting `e(M) = (M + Mᵀ)/2` and
   `ω(M) = (M - Mᵀ)/2`, we have `e(M)ᵀ = e(M)`, `ω(M)ᵀ = -ω(M)`, `e(M) + ω(M) = M`,
   `tr(e(M)) = tr(M)`, the Frobenius orthogonality identity
   `∑ i j, M i j ^ 2 = ∑ i j, e(M) i j ^ 2 + ∑ i j, ω(M) i j ^ 2`, and `e(M) = 0` for
   every skew-symmetric matrix `M` (kernel of the symmetric gradient). For any
   coercive linear energy `⟨A M, M⟩ ≥ λ ∑ i j, M i j ^ 2` (`λ > 0`) on symmetric
   matrices, `0 ≤ ⟨A e(M), e(M)⟩` with equality iff `e(M) = 0`.
4. **Exact ball-volume scaling and scalar harmonic monotonicity:**
   - For any constant symmetric-gradient density `c ≥ 0` (such as a linear map
     `u(x) = M x`), `∫_{B_r} c = r^n ∫_{B_1} c`, so `f(r) = r^{-α} ∫_{B_r} c` is
     nondecreasing on `(0, ∞)` for `α ≤ n` (and strictly decreasing for `α > n` when
     `c > 0` and `n ≥ 1`).
   - For every 1D harmonic function `u(x) = a x + b`, `f(r) = r^{-α} ∫_{-r}^r (u')² = 2 a² r^{1 - α}`
     is nondecreasing for `α ≤ 1` (in particular at `α = n - 1 = 0`).
   - For every non-constant 2D harmonic monomial `u_k(x, y) = Re((x + iy)^k)` (`k ≥ 1`),
     `u_k` is harmonic (`∂_{xx} u_k + ∂_{yy} u_k = 0`), its Dirichlet energy on `B_r` in
     polar coordinates is `∫_0^r ∫_0^{2π} |∇u_k|^2 s dθ ds = π k r^{2k}`, so
     `f(r) = r^{-α} D(r) = π k r^{2k - α}` is strictly increasing for all `α < 2k` (in
     particular for `α = n - 1 = 1` and `α = n = 2` since `k ≥ 1`).
   - For any radial power `s ↦ s^γ` (`2γ + n - 2 > 0`), the weighted radial Dirichlet
     energy satisfies `r^{-α} ∫_0^r γ² s^{2γ - 2} s^{n - 1} ds = (γ² / (2γ + n - 2)) r^{2γ + n - 2 - α}`,
     which is nondecreasing iff `α ≤ 2γ + n - 2` (when `γ ≠ 0`).

Not stated here: Carleman estimates, monotonicity formulas for general non-radial
critical points of vector-valued elliptic systems, or discontinuous-coefficient PDEs.

Credit: @yhay81
-/

namespace OMA.S_mo_169001

theorem main :
    (∀ (E : ℝ → ℝ) (alpha : ℝ),
      alpha ≤ 0 →
      (∀ r : ℝ, 0 < r → 0 ≤ E r) →
      MonotoneOn E (Set.Ioi 0) →
      MonotoneOn (fun r => r ^ (-alpha) * E r) (Set.Ioi 0)) ∧
    (∀ (g : ℝ → ℝ) (alpha r : ℝ),
      Continuous g → 0 < r →
      HasDerivAt (fun t => t ^ (-alpha) * ∫ s in (0 : ℝ)..t, g s)
        (r ^ (-alpha - 1) * (r * g r - alpha * ∫ s in (0 : ℝ)..r, g s)) r ∧
      (0 ≤ r ^ (-alpha - 1) * (r * g r - alpha * ∫ s in (0 : ℝ)..r, g s) ↔
        alpha * ∫ s in (0 : ℝ)..r, g s ≤ r * g r)) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      let e := (1 / 2 : ℝ) • (M + M.transpose)
      let w := (1 / 2 : ℝ) • (M - M.transpose)
      e.transpose = e ∧ w.transpose = -w ∧ e + w = M ∧ e.trace = M.trace ∧
      (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, e i j ^ 2) + (∑ i : Fin n, ∑ j : Fin n, w i j ^ 2) ∧
      (M.transpose = -M → e = 0)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
        (M : Matrix (Fin n) (Fin n) ℝ),
      0 < lam →
      (∀ S : Matrix (Fin n) (Fin n) ℝ, S.transpose = S →
        lam * (∑ i : Fin n, ∑ j : Fin n, S i j ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, A S i j * S i j) →
      (∀ S : Matrix (Fin n) (Fin n) ℝ, S = 0 → A S = 0) →
      let e := (1 / 2 : ℝ) • (M + M.transpose)
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, A e i j * e i j ∧
      ((∑ i : Fin n, ∑ j : Fin n, A e i j * e i j) = 0 ↔ e = 0)) ∧
    (∀ (n : ℕ) (c alpha r : ℝ),
      0 < r →
      (∫ _x in Metric.ball (0 : Fin n → ℝ) r, c) =
        r ^ n * ∫ _y in Metric.ball (0 : Fin n → ℝ) 1, c ∧
      (0 ≤ c → alpha ≤ (n : ℝ) →
        MonotoneOn (fun t : ℝ => t ^ (-alpha) * ∫ _x in Metric.ball (0 : Fin n → ℝ) t, c) (Set.Ioi 0)) ∧
      (1 ≤ n → 0 < c → (n : ℝ) < alpha →
        StrictAntiOn (fun t : ℝ => t ^ (-alpha) * ∫ _x in Metric.ball (0 : Fin n → ℝ) t, c) (Set.Ioi 0))) ∧
    (∀ (a b alpha r : ℝ),
      0 < r →
      r ^ (-alpha) * (∫ x in (-r)..r, (deriv (fun t : ℝ => a * t + b) x) ^ 2) =
        2 * a ^ 2 * r ^ (1 - alpha) ∧
      (alpha ≤ 1 →
        MonotoneOn (fun t : ℝ => t ^ (-alpha) * ∫ x in (-t)..t, (deriv (fun s : ℝ => a * s + b) x) ^ 2)
          (Set.Ioi 0))) ∧
    (∀ (k : ℕ) (alpha r : ℝ),
      1 ≤ k → 0 < r →
      (∀ x y : ℝ,
        deriv (deriv (fun s : ℝ => ((s : ℂ) + (y : ℂ) * Complex.I) ^ k |>.re)) x +
        deriv (deriv (fun t : ℝ => ((x : ℂ) + (t : ℂ) * Complex.I) ^ k |>.re)) y = 0) ∧
      r ^ (-alpha) * (∫ s in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((k : ℝ) ^ 2 * s ^ (2 * k - 2)) * s) =
        Real.pi * (k : ℝ) * r ^ (2 * (k : ℝ) - alpha) ∧
      (alpha < 2 * (k : ℝ) →
        StrictMonoOn (fun t : ℝ => t ^ (-alpha) * (∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((k : ℝ) ^ 2 * s ^ (2 * k - 2)) * s)) (Set.Ioi 0))) ∧
    (∀ (n : ℕ) (gamma alpha r : ℝ),
      0 < 2 * gamma + (n : ℝ) - 2 → 0 < r →
      r ^ (-alpha) * (∫ s in (0 : ℝ)..r, gamma ^ 2 * s ^ (2 * gamma + (n : ℝ) - 3)) =
        (gamma ^ 2 / (2 * gamma + (n : ℝ) - 2)) * r ^ (2 * gamma + (n : ℝ) - 2 - alpha) ∧
      (gamma ≠ 0 →
        (MonotoneOn (fun t : ℝ => t ^ (-alpha) * ∫ s in (0 : ℝ)..t, gamma ^ 2 * s ^ (2 * gamma + (n : ℝ) - 3))
          (Set.Ioi 0) ↔ alpha ≤ 2 * gamma + (n : ℝ) - 2))) := by
  sorry

end OMA.S_mo_169001
