import Mathlib

/-!
# Stabilization layer `n₀` in Iwasawa's class number formula

Source: https://mathoverflow.net/q/321806
Claim location: Question body (Iwasawa's theorem: for a `ℤ_p`-extension `K_∞ / K`, there exist
integers `n₀, μ, λ, ν ≥ 0` such that `ord_p(h_n) = μ p^n + λ n + ν` for all `n ≥ n₀`; asking
about computing `n₀` so that `μ, λ, ν` can be determined in finitely many steps).

Formalized claims (the exact finite-difference, recovery, uniqueness, minimality, and
asymptotic theory of Iwasawa sequences `a : ℕ → ℤ` satisfying `a n = μ p^n + λ n + ν` for
all `n ≥ n₀`, with `p ≥ 2`):
1. First and second finite differences on the stable range `n ≥ n₀`:
   `Δ a n = μ p^n (p - 1) + λ` and `Δ² a n = μ p^n (p - 1)^2`.
2. Finite-step exact recovery and uniqueness of `(μ, λ, ν)` from any three consecutive layers
   `n, n + 1, n + 2 ≥ n₀`:
   - `μ = (a (n+2) - 2 a (n+1) + a n) / (p^n (p - 1)^2)` (exact integer division),
   - `λ = (a (n+1) - a n) - μ p^n (p - 1)`,
   - `ν = a n - μ p^n - λ n`,
   and any two parameter triples `(μ₁, λ₁, ν₁)` and `(μ₂, λ₂, ν₂)` agreeing for all
   sufficiently large `n` are equal.
3. Existence of a unique minimal stabilization layer `n_min` whenever some `n₀` works,
   plus monotonicity (any `n₁ ≥ n₀` also works).
4. Exact asymptotic dichotomy as `n → ∞` (for `μ, λ ≥ 0`):
   - if `μ > 0`, then `a(n) / p^n → μ`;
   - if `μ = 0` and `λ > 0`, then `a(n) / n → λ`;
   - if `μ = 0` and `λ = 0`, then `a(n)` is eventually constant equal to `ν`.
5. Non-uniqueness / delayed stabilization witness: for every `r : ℕ`, there exists a sequence
   matching `μ p^n + λ n + ν` precisely for `n ≥ r` (failing at `n = r - 1` when `r ≥ 1`),
   showing that stabilization at `n = 0` cannot be deduced from the formula's form alone.

Not formalized: the Iwasawa structure theorem for `ℤ_p[[T]]`-modules, number-field class
numbers `h_n`, and the Schoof–Kraft real quadratic examples where `r₀ = 0` yet `n₀ > 0`.
Credit: @yhay81
-/

namespace OMA.S_mo_321806

/-- The Iwasawa class-number exponent function `μ p^n + λ n + ν`. -/
def iwasawaFn (p : ℕ) (μ lam ν : ℤ) (n : ℕ) : ℤ :=
  μ * (p : ℤ) ^ n + lam * (n : ℤ) + ν

/-- Forward finite difference `Δ a n = a (n + 1) - a n`. -/
def fwdDiff (a : ℕ → ℤ) (n : ℕ) : ℤ := a (n + 1) - a n

theorem main :
    (∀ (p : ℕ) (μ lam ν : ℤ) (n₀ n : ℕ) (a : ℕ → ℤ),
      (∀ m, n₀ ≤ m → a m = iwasawaFn p μ lam ν m) → n₀ ≤ n →
      fwdDiff a n = μ * (p : ℤ) ^ n * ((p : ℤ) - 1) + lam ∧
      fwdDiff (fwdDiff a) n = μ * (p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2) ∧
    (∀ (p : ℕ) (μ lam ν : ℤ) (n₀ n : ℕ) (a : ℕ → ℤ),
      2 ≤ p → (∀ m, n₀ ≤ m → a m = iwasawaFn p μ lam ν m) → n₀ ≤ n →
      (p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2 ∣ (a (n + 2) - 2 * a (n + 1) + a n) ∧
      (a (n + 2) - 2 * a (n + 1) + a n) / ((p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2) = μ ∧
      (a (n + 1) - a n) - μ * (p : ℤ) ^ n * ((p : ℤ) - 1) = lam ∧
      a n - μ * (p : ℤ) ^ n - lam * (n : ℤ) = ν) ∧
    (∀ (p : ℕ) (μ₁ lam₁ ν₁ μ₂ lam₂ ν₂ : ℤ) (n₁ n₂ : ℕ), 2 ≤ p →
      (∀ n, max n₁ n₂ ≤ n → iwasawaFn p μ₁ lam₁ ν₁ n = iwasawaFn p μ₂ lam₂ ν₂ n) →
      μ₁ = μ₂ ∧ lam₁ = lam₂ ∧ ν₁ = ν₂) ∧
    (∀ (p : ℕ) (μ lam ν : ℤ) (a : ℕ → ℤ),
      (∃ n₀ : ℕ, ∀ n, n₀ ≤ n → a n = iwasawaFn p μ lam ν n) →
      ∃! n_min : ℕ, (∀ n, n_min ≤ n → a n = iwasawaFn p μ lam ν n) ∧
        ∀ m : ℕ, (∀ n, m ≤ n → a n = iwasawaFn p μ lam ν n) → n_min ≤ m) ∧
    (∀ (p : ℕ) (μ lam ν : ℤ) (n₀ : ℕ) (a : ℕ → ℤ), 2 ≤ p →
      (∀ n, n₀ ≤ n → a n = iwasawaFn p μ lam ν n) →
      (Filter.Tendsto (fun n : ℕ ↦ (a n : ℝ) / (p : ℝ) ^ n) Filter.atTop (nhds (μ : ℝ))) ∧
      (μ = 0 → Filter.Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (lam : ℝ))) ∧
      (μ = 0 → lam = 0 → ∀ n, n₀ ≤ n → a n = ν)) ∧
    (∀ (p : ℕ) (μ lam ν : ℤ) (r : ℕ),
      ∃ a : ℕ → ℤ,
        (∀ n, r ≤ n → a n = iwasawaFn p μ lam ν n) ∧
        (1 ≤ r → a (r - 1) ≠ iwasawaFn p μ lam ν (r - 1))) := by
  sorry

end OMA.S_mo_321806
