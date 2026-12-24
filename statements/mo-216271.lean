import Mathlib

/-!
# Domain of absolute convergence of symmetric power L-functions

Source: https://mathoverflow.net/questions/216271 (comment on question 3 regarding the domain
of absolute convergence of `L(Sym^r f, s)` in arithmetic and analytic normalizations)
Credit: @yhay81

Claim: For a weight-`k` primitive modular form `f` with Satake parameters satisfying the
Ramanujan-Deligne bound `|α_p| = |β_p| = p^((k-1)/2)` (so the `r`-th symmetric power prime
coefficients satisfy `|c_r(p)| ≤ (r + 1) p^((k-1)r/2)`), the Dirichlet series `L(Sym^r f, s)`
converges absolutely for `Re(s) > 1 + (k - 1) r / 2`. Under the analytic normalization
`|α_p|, |β_p| ≤ 1` (so `|c_r(p)| ≤ r + 1`), it converges absolutely for `Re(s) > 1`. Moreover,
both abscissae are sharp: equality fails to converge absolutely when the upper bounds are
attained identically.

Conventions:
- `dirMul f g` is the Dirichlet convolution `(f * g)(n) = ∑_{d | n} f(d) g(n / d)`.
- `satakeFactor α β r j` is the completely multiplicative function sending a prime `p` to
  `(α p)^j * (β p)^(r - j)` (and `0` to `0`).
- `symPowCoeff α β r` is the `(r + 1)`-fold Dirichlet convolution of `satakeFactor α β r j`
  for `j = 0, ..., r`, i.e., the Dirichlet coefficients of the Euler product
  `∏_p ∏_{j=0}^r (1 - (α p)^j (β p)^(r - j) p^(-s))^(-1)`.
- We prove: (1) the local Euler factor identity at every prime `p`, (2) the prime coefficient
  bound `‖c_r(p)‖ ≤ (r + 1) p^σ₀` with `σ₀ = (k - 1) r / 2`, (3) absolute convergence of
  `∑_n c_r(n) n^(-s)` for all `s.re > 1 + σ₀`, (4) the analytic normalization case
  `k = 1` (`σ₀ = 0`, absolute convergence for `s.re > 1` with `‖c_r(p)‖ ≤ r + 1`), and
  (5) sharpness: taking `α p = β p = p^((k-1)/2)` yields divergence of
  `∑_n ‖c_r(n) n^(-s)‖` at `s = 1 + σ₀` (hence `1 + σ₀` is optimal, and `1` is optimal for
  `k = 1`).

Not stated here: questions 1 and 2 (holomorphy on the real line and infinitely many real zeros
of `L(Sym^r f, s)`), modularity/functional equation of symmetric powers, and Deligne's proof of
the Ramanujan bound for holomorphic newforms.
-/

namespace OMA.S_mo_216271

open scoped BigOperators

/-- Dirichlet convolution of two arithmetic functions `ℕ → ℂ`. -/
def dirMul (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- The `j`-th completely multiplicative factor in the `r`-th symmetric power Euler product. -/
noncomputable def satakeFactor (α β : ℕ → ℂ) (r j : ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else n.factorization.prod fun p m => ((α p) ^ j * (β p) ^ (r - j)) ^ m

/-- Partial Dirichlet convolution of the first `l` factors `satakeFactor α β r j`. -/
noncomputable def symPowAux (α β : ℕ → ℂ) (r : ℕ) : ℕ → ℕ → ℂ
  | 0 => fun n => if n = 1 then 1 else 0
  | l + 1 => dirMul (satakeFactor α β r l) (symPowAux α β r l)

/-- Dirichlet coefficients of the `r`-th symmetric power `L`-function `L(Sym^r f, s)`. -/
noncomputable def symPowCoeff (α β : ℕ → ℂ) (r : ℕ) : ℕ → ℂ :=
  symPowAux α β r (r + 1)

theorem main :
    ∀ (k r : ℕ), 1 ≤ k →
      let σ₀ : ℝ := ((k : ℝ) - 1) * (r : ℝ) / 2
      (∀ (α β : ℕ → ℂ),
        (∀ p : ℕ, p.Prime →
          ‖α p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
          ‖β p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) →
        (∀ p : ℕ, p.Prime → ‖symPowCoeff α β r p‖ ≤ (r + 1 : ℝ) * (p : ℝ) ^ σ₀) ∧
        (∀ s : ℂ, 1 + σ₀ < s.re →
          Summable (fun n : ℕ => ‖symPowCoeff α β r n * (n : ℂ) ^ (-s)‖)) ∧
        (∀ (p : ℕ), p.Prime → ∀ s : ℂ, 1 + σ₀ < s.re →
          ∑' m : ℕ, symPowCoeff α β r (p ^ m) * (p : ℂ) ^ (-(m : ℂ) * s) =
            ∏ j ∈ Finset.range (r + 1),
              (1 - (α p) ^ j * (β p) ^ (r - j) * (p : ℂ) ^ (-s))⁻¹)) ∧
      (∀ (α β : ℕ → ℂ),
        (∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1) →
        (∀ p : ℕ, p.Prime → ‖symPowCoeff α β r p‖ ≤ (r + 1 : ℝ)) ∧
        (∀ s : ℂ, 1 < s.re →
          Summable (fun n : ℕ => ‖symPowCoeff α β r n * (n : ℂ) ^ (-s)‖))) ∧
      ¬ Summable (fun n : ℕ =>
          ‖symPowCoeff
            (fun p => (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))
            (fun p => (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))
            r n * (n : ℂ) ^ (-(1 + σ₀ : ℂ))‖) := by
  sorry

end OMA.S_mo_216271
