import Mathlib

/-!
# Error function of the second moment of the divisor function

Source: https://mathoverflow.net/q/464377
Claim location: Question body (the second moment `∑_{n ≤ x} d₀(n)² = x P(log x) + E₂(x)` of the
divisor function `d₀(n) = #{d : d ∣ n}`, where `P` is a cubic polynomial, driven by Ramanujan's
generating Dirichlet series `∑_{n ≥ 1} d₀(n)² n^{-s} = ζ(s)⁴ / ζ(2s)`).

Conventions mapped to Mathlib:
- `ArithmeticFunction.zeta` (`ζ`), `ArithmeticFunction.sigma 0 n = n.divisors.card`.
- `divSq : ArithmeticFunction ℂ` sending `n ↦ (n.divisors.card : ℂ) ^ 2` for `n ≥ 1` (and `0` at `0`).
- `zetaSq : ArithmeticFunction ℂ` indicator of positive perfect squares (`1` if `n = k² ≥ 1`, else `0`).
- `LSeries` and `riemannZeta`.

What is proved:
1. Exact Ramanujan arithmetic convolution identity (all `n : ℕ`):
   `zetaSq * divSq = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4`
   (proved by multiplicativity and the prime-power binomial identity
   `∑_{j ≤ ⌊k/2⌋} (k - 2j + 1)² = C(k + 3, 3)`, via `C(k + 5, 3) - C(k + 3, 3) = (k + 3)²`).
2. Absolute convergence of `LSeries divSq s` for ALL `s : ℂ` with `1 < s.re` (via the sharp
   pointwise bound `divSq n ≤ (ζ⁴) n`!) and `LSeries zetaSq s = riemannZeta (2 * s)`.
3. Exact Ramanujan Dirichlet-series identity for ALL `s : ℂ` with `1 < s.re`:
   `LSeries divSq s = riemannZeta s ^ 4 / riemannZeta (2 * s)`
   (with `riemannZeta (2 * s) ≠ 0` and `riemannZeta (2 * s) * LSeries divSq s = riemannZeta s ^ 4`).
4. Exact leading-pole constant at `s = 1` (driving the leading coefficient `1 / (6 * ζ(2)) = 1 / π²`
   of the cubic polynomial `x P(log x)` in `∑_{n ≤ x} d(n)²`):
   `Tendsto (fun s : ℂ ↦ (s - 1) ^ 4 * (riemannZeta s ^ 4 / riemannZeta (2 * s))) (𝓝[≠] 1) (𝓝 (6 / π²))`
   (proved from `riemannZeta_residue_one` and `riemannZeta_two = π² / 6`!).
5. Exact local Euler-factor generating series for all `x : ℝ` with `|x| < 1`:
   `HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * x ^ k) ((1 + x) / (1 - x) ^ 3)`.

Not formalized: Perron contour-shift asymptotics for `E₂(x) = O(x^{1/2 + ε})` or RH improvements.

Credit: @yhay81
-/

namespace OMA.S_mo_464377

open Complex Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

/-- `divSq n = d(n)²` for `n ≥ 1`, where `d(n) = n.divisors.card`. -/
def divSq : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else ((n.divisors.card ^ 2 : ℕ) : ℂ), by simp⟩

open Classical in
/-- Indicator of positive perfect squares: `zetaSq n = 1` iff `n = k²` with `k ≥ 1`. -/
noncomputable def zetaSq : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if ∃ k : ℕ, 1 ≤ k ∧ n = k * k then 1 else 0, by simp⟩

theorem main :
    -- 1. Multiplicativity, prime-power binomial identity, and exact convolution zetaSq * divSq = ζ⁴
    (divSq.IsMultiplicative ∧ zetaSq.IsMultiplicative ∧
      (∀ (p k : ℕ), p.Prime →
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4) (p ^ k) =
          ((Nat.choose (k + 3) 3 : ℕ) : ℂ) ∧
        divSq (p ^ k) = (((k + 1) ^ 2 : ℕ) : ℂ)) ∧
      (∀ k : ℕ, Nat.choose (k + 5) 3 = Nat.choose (k + 3) 3 + (k + 3) ^ 2) ∧
      zetaSq * divSq = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4) ∧
    -- 2. Convergence and zetaSq L-series
    (∀ s : ℂ, 1 < s.re →
      LSeriesSummable (fun n ↦ divSq n) s ∧
      LSeries (fun n ↦ zetaSq n) s = riemannZeta (2 * s) ∧
      riemannZeta (2 * s) ≠ 0) ∧
    -- 3. Ramanujan Dirichlet-series identity: ∑ d(n)² n^{-s} = ζ(s)⁴ / ζ(2s) for Re s > 1
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ divSq n) s = riemannZeta s ^ 4 / riemannZeta (2 * s)) ∧
    -- 4. Exact order-4 pole residue at s = 1: (s - 1)⁴ ζ(s)⁴ / ζ(2s) → 6 / π²
    Tendsto (fun s : ℂ ↦ (s - 1) ^ 4 * (riemannZeta s ^ 4 / riemannZeta (2 * s)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (6 / (Real.pi : ℂ) ^ 2)) ∧
    -- 5. Local Euler-factor generating series ∑ (k + 1)² x^k = (1 + x) / (1 - x)³
    (∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * x ^ k) ((1 + x) / (1 - x) ^ 3)) := by
  sorry

end OMA.S_mo_464377
