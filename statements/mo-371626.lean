import Mathlib

/-!
# Symmetric Square L(1, sym^2 f): Exponent 3 vs 2, Mertens 3-4-1, and Goldfeld-Hoffstein-Liemann

Source: https://mathoverflow.net/q/371626 (question body quoting Soundararajan's
`(log k)^(-2) << L(1, sym^2 f) << (log k)^2`, and comment `[1]` correcting the
upper-bound exponent from `2` to `3` and explaining that the lower bound follows
from absence of Siegel zeros as in Goldfeld-Hoffstein-Liemann,
doi.org/10.2307/2118544, and a classical zero-free region).

This statement formalizes four exact analytic-NT components from the thread:

1. Correction of Soundararajan's upper-bound exponent (`3` vs `2`, comment `[1]`):
   - `(log x)^2 < (log x)^3` for all `x > e`, and `(log x)^2 / (log x)^3 → 0` as `x → ∞`.
   - Sharp degree-3 Euler-product upper bound: for any finite set `S` of integers
     `p >= 2` and phases `phi : ℕ → ℝ`, the inverse local `sym^2` Euler product is
     bounded above by `∏_{p ∈ S} (1 - 1/p)^(-3)`, with exact equality at `phi = 0`.
2. Classical Mertens `3-4-1` trigonometric inequality and log-Euler-product
   consequence:
   - `3 + 4 * cos theta + cos(2 * theta) = 2 * (1 + cos theta)^2 >= 0` for all `theta : ℝ`.
   - For any non-negative sequence `c : ℕ → ℝ` with `∑ c n * n^(-sigma)` summable
     (`sigma > 1`), `exp(∑ c n * n^(-sigma))^3 * exp(∑ c n * n^(-sigma) * cos(t log n))^4 *
     exp(∑ c n * n^(-sigma) * cos(2 t log n)) >= 1`.
3. Goldfeld-Hoffstein-Liemann degree-16 auxiliary positivity identity
   (doi.org/10.2307/2118544, comment `[1]`):
   For any `alpha, beta : ℂ` with `alpha * beta = 1` and every `m : ℕ`:
   `(alpha^(4m) + alpha^(2m) + 1 + beta^(2m) + beta^(4m)) + 3 * (alpha^(2m) + 1 + beta^(2m)) + 2 = (alpha^m + beta^m)^4`,
   which is real and non-negative whenever `alpha^m + beta^m` is real (i.e. for
   unit-modulus `alpha = e^(i theta), beta = e^(-i theta)` or real `alpha, beta`).
4. Explicit Siegel-zero elimination (comment `[1]`):
   If `0 < beta < 1`, `M > 0`, and the auxiliary logarithmic derivative yields
   `3 / (sigma - beta) ≤ 2 / (sigma - 1) + M` for all `sigma > 1` (triple zero of
   `zeta(s)^2 L(s, sym^2 f)^3 L(s, sym^4 f)` vs double pole at `s = 1`), then
   `1 / (10 * M) ≤ 1 - beta`.

What is not formalized: the full theorem of Goldfeld-Hoffstein-Liemann
(`L(1, sym^2 f) >> (log k)^(-1)` or `(log k)^(-2)`) for holomorphic/Maass Hecke
eigenforms or the approximate functional equation upper bound `L(1, sym^2 f) << (log k)^3`.

Credit: @yhay81
-/

namespace OMA.S_mo_371626

/-- Inverse real local `sym^2` Euler factor at `s = 1` for `alpha = e^(i t / 2)`. -/
noncomputable def sym2InvLocal (p : ℕ) (t : ℝ) : ℝ :=
  ((1 - 2 * Real.cos t / (p : ℝ) + 1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ)))⁻¹

/-- Local `sym^r` Frobenius trace `∑_{j=0}^r alpha^j * beta^(r-j)`. -/
def symTrace (r : ℕ) (α β : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)

theorem main :
    ((∀ x : ℝ, Real.exp 1 < x → (Real.log x) ^ 2 < (Real.log x) ^ 3) ∧
      Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / (Real.log x) ^ 3) Filter.atTop (nhds 0) ∧
      (∀ (S : Finset ℕ) (φ : ℕ → ℝ), (∀ p ∈ S, 2 ≤ p) →
        ∏ p ∈ S, sym2InvLocal p (φ p) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ^ 3) ∧
      (∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) →
        ∏ p ∈ S, sym2InvLocal p 0 = ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ^ 3)) ∧
    ((∀ θ : ℝ, 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
        0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
      (∀ (c : ℕ → ℝ) (σ t : ℝ), (∀ n, 0 ≤ c n) →
        Summable (fun n : ℕ ↦ c n * (n : ℝ) ^ (-σ)) →
        1 ≤ (Real.exp (∑' n : ℕ, c n * (n : ℝ) ^ (-σ))) ^ 3 *
            (Real.exp (∑' n : ℕ, c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n))) ^ 4 *
            Real.exp (∑' n : ℕ, c n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)))) ∧
    (∀ (α β : ℂ) (m : ℕ), α * β = 1 →
      symTrace 4 (α ^ m) (β ^ m) + 3 * symTrace 2 (α ^ m) (β ^ m) + 2 = (α ^ m + β ^ m) ^ 4 ∧
      (∀ θ : ℝ,
        0 ≤ (symTrace 4 (Complex.exp ((m : ℂ) * θ * Complex.I)) (Complex.exp (-(m : ℂ) * θ * Complex.I)) +
          3 * symTrace 2 (Complex.exp ((m : ℂ) * θ * Complex.I)) (Complex.exp (-(m : ℂ) * θ * Complex.I)) + 2).re ∧
        (symTrace 4 (Complex.exp ((m : ℂ) * θ * Complex.I)) (Complex.exp (-(m : ℂ) * θ * Complex.I)) +
          3 * symTrace 2 (Complex.exp ((m : ℂ) * θ * Complex.I)) (Complex.exp (-(m : ℂ) * θ * Complex.I)) + 2).im = 0)) ∧
    (∀ (β M : ℝ), 0 < β → β < 1 → 0 < M →
      (∀ σ : ℝ, 1 < σ → 3 / (σ - β) ≤ 2 / (σ - 1) + M) →
      1 / (10 * M) ≤ 1 - β) := by
  sorry

end OMA.S_mo_371626
