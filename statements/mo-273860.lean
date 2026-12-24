import Mathlib

/-!
# MathOverflow 273860: Möbius-sieved Dirichlet series and Fourier multisection identities

Source: https://mathoverflow.net/questions/273860
Credit: @yhay81

In a comment on MathOverflow 273860 (remarking on Dirichlet series with functional equations and
their associated Fourier series $f(z) = \sum_{n=1}^{\infty} a_n e^{2\pi i n z}$), the commenter
defines $F_k(s) = \sum_{n=1}^{\infty} a_{nk}(nk)^{-s}$ and
$f_k(z) = \sum_{n=1}^{\infty} a_{nk} e^{2\pi i n k z}$, and asserts:
1. $\lim_{N \to \infty} \sum_{k=1}^{N} \mu(k) F_k(s) = a_1$ (in the region of absolute
   convergence, here stated via `Summable (fun p : ℕ × ℕ ↦ ‖LSeries.term a s (p.1 * p.2)‖)`).
2. $f_k(z) = \frac{1}{k} \sum_{b=0}^{k-1} f(z + b/k)$ for every integer $k \ge 1$.

Formalization notes:
* Part (1) holds without requiring complete multiplicativity of `a` (and in particular applies to
  any Euler-product Dirichlet series in its absolute convergence half-plane, e.g. bounded `a` with
  `1 < s.re`), because `∑_{k ∣ m} μ(k) = [m = 1]`. Note `LSeries.term a s 0 = 0`, so the
  zero-indexed product sum automatically agrees with summing over `n ≥ 1`.
* Part (2) assumes `Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * Real.exp (-2 * Real.pi * (n + 1) * z.im))`,
  which ensures absolute convergence of `f(z + b / k)` for every `b : ℕ`.
* Not formalized: the Riemann hypothesis for Hecke operators, modularity, functional equations,
  and the `Re(s) > 1/2` convergence criterion in the question and comments.
-/

namespace OMA.S_mo_273860

theorem main :
    (∀ (a : ℕ → ℂ) (s : ℂ),
      Summable (fun p : ℕ × ℕ ↦ ‖LSeries.term a s (p.1 * p.2)‖) →
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius k : ℂ) * ∑' n : ℕ, LSeries.term a s (n * k))
        Filter.atTop (nhds (a 1))) ∧
    (∀ (a : ℕ → ℂ) (z : ℂ) (k : ℕ), 0 < k →
      Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * Real.exp (-2 * Real.pi * (n + 1) * z.im)) →
      (∑' n : ℕ, a ((n + 1) * k) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1) * k : ℕ) * z)) =
        (k : ℂ)⁻¹ * ∑ b ∈ Finset.range k,
          ∑' m : ℕ, a (m + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * (z + (b : ℂ) / k))) := by
  sorry

end OMA.S_mo_273860
