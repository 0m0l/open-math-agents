import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Average bounds on Rankin-Selberg coefficients for modular forms (MathOverflow 479067)

In Rankin-Selberg theory for a normalized cuspidal Hecke newform `f` of level `N`,
the prime-sum `∑_{p ≤ x} a_f(p)² / p` differs from the logarithmic derivative of
`L(s, f × f)` at primes `p ∣ N` by `∑_{p ∣ N} (a_{f×f}(p) - a_f(p)²) / p`.
We formalize the level-aspect bounds on these prime-divisor sums:

1. **Rankin-Selberg level-ramification discrepancy bound**: Under the Ramanujan
   bounds `|a_f(p)| ≤ 2` and `|a_{f×f}(p)| ≤ 4` for `p ∈ N.primeFactors`,
   `|∑_{p ∣ N} (a_{f×f}(p) - a_f(p)²) / p| ≤ 8 * ∑_{p ∣ N} 1 / p` and
   `∑_{p ∣ N} a_f(p)² / p ≤ 4 * ∑_{p ∣ N} 1 / p`.
2. **Extremal prime-divisor rearrangement**: If `N ≥ 1` has `m` distinct prime
   factors, then `∏_{k < m} p_k ≤ N` and `∑_{p ∣ N} 1 / p ≤ ∑_{k < m} 1 / p_k`,
   where `p_k = Nat.nth Nat.Prime k`.
3. **Explicit unconditional `log log N` upper bound**: For every `N ≥ 8`,
   `∑_{p ∈ N.primeFactors} (1 : ℝ) / p ≤ Real.log (Real.log N) + 1 / Real.log (Real.log N)`.
-/

namespace OMA.S_mo_479067

open scoped BigOperators

/-- **Main Theorem (MO 479067)**:
1. Under Ramanujan bounds `|a_f(p)| ≤ 2` and `|a_{f×f}(p)| ≤ 4` on `N.primeFactors`,
   the level-ramification discrepancy and squared-coefficient sum over `p ∣ N` are
   bounded by `8 * ∑_{p ∣ N} 1 / p` and `4 * ∑_{p ∣ N} 1 / p`.
2. For any `N ≥ 1` with `m = N.primeFactors.card`, the product of the first `m`
   primes divides/is at most `N`, and `∑_{p ∣ N} 1 / p ≤ ∑_{k < m} 1 / p_k`.
3. For every `N ≥ 8`, `∑_{p ∈ N.primeFactors} (1 : ℝ) / p ≤ Real.log (Real.log N) + 1 / Real.log (Real.log N)`. -/
theorem main :
    (∀ (N : Nat) (a_f a_ff : Nat → ℝ),
      (∀ p ∈ N.primeFactors, |a_f p| ≤ 2 ∧ |a_ff p| ≤ 4) →
      |∑ p ∈ N.primeFactors, (a_ff p - (a_f p) ^ 2) / (p : ℝ)| ≤
        8 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ N.primeFactors, (a_f p) ^ 2 / (p : ℝ) ≤
        4 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ)) ∧
    (∀ N : Nat, 1 ≤ N →
      (∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) ≤ N ∧
      ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤
        ∑ k ∈ Finset.range N.primeFactors.card, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) ∧
    (∀ N : Nat, 8 ≤ N →
      ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (N : ℝ)) + 1 / Real.log (Real.log (N : ℝ))) := by
  sorry

end OMA.S_mo_479067
