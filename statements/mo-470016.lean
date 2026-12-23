import Mathlib

/-!
# Wick ordering: the probabilistic Wick power equals the physics normal-ordered power
Source: https://mathoverflow.net/questions/470016

The asker compares the probabilistic Wick product (defined recursively: the empty product is 1, the
derivative of `:X^(n+1):` is `(n+1) :X^n:`, and `:X^n:` has mean zero for `n >= 1`, here for the
standard Gaussian measure) with the physics normal ordering (all creation operators to the left
of all annihilation operators).

Setting. One bosonic mode realised on the polynomials in the Gaussian variable `x`, i.e. on the
polynomial core of `L^2(gaussianReal 0 1)`: the annihilation operator is `a = d/dx`, the creation
operator is its `L^2(gaussianReal 0 1)`-adjoint `a^dagger = x - d/dx`, so that `[a, a^dagger] = 1` and
the field `a + a^dagger` is multiplication by `x`.

Claim. If `P n` are polynomials satisfying the probabilistic recursive definition of the Wick
powers `:x^n:`, then the physics normal-ordered power
`:(a + a^dagger)^n: = sum_k C(n,k) (a^dagger)^k a^(n-k)` is, as an operator on all polynomials,
exactly multiplication by the probabilistic Wick power `P n` (which is the Hermite polynomial).
-/

namespace OMA.S_mo_470016

open Polynomial MeasureTheory ProbabilityTheory

/-- annihilation operator `a = d/dx` on polynomials -/
noncomputable def ann : Module.End ℝ ℝ[X] := Polynomial.derivative

/-- creation operator `a^dagger = x - d/dx` (the adjoint of `d/dx` in `L^2` of the standard Gaussian) -/
noncomputable def cre : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ X - Polynomial.derivative

theorem main : ∀ P : ℕ → ℝ[X], P 0 = 1 →
    (∀ n : ℕ, Polynomial.derivative (P (n + 1)) = ((n : ℝ) + 1) • P n) →
    (∀ n : ℕ, 1 ≤ n → ∫ x, (P n).eval x ∂(gaussianReal 0 1) = 0) →
    ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (n.choose k) • (cre ^ k * ann ^ (n - k)) : Module.End ℝ ℝ[X]) =
      LinearMap.mulLeft ℝ (P n) := by
  sorry

end OMA.S_mo_470016
