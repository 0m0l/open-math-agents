import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1
import Mathlib

/-!
# Alaoglu–Erdős Structural Decomposition of Robin's Colossally Abundant Theorem

Reduces `OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H3` (Robin's 1984 theorem on colossally
abundant integers under the Riemann Hypothesis) into its two classical ingredients:

* `H1` (Alaoglu–Erdős 1944 / Ramanujan 1915, unconditional): Every colossally abundant integer
  `m > 5040` with `4 ≤ m.primeFactors.card` and tangent exponent `e ∈ (0, 1/28]` has prime support
  equal to an initial segment `Nat.primesLE P` (`7 ≤ P`), satisfies the exact two-sided CA
  prime-power exponent inequalities at every prime, and admits the exact Euler-product and
  logarithmic decompositions over `Nat.primesLE P`.
* `H2` (Robin 1984, conditional on RH): Under `RiemannHypothesis`, any `m > 5040`, `P ≥ 7`, and
  `e ∈ (0, 1/28]` satisfying the Alaoglu–Erdős prime-support and exponent characterization obeys
  the Mertens-product vs. prime-power-weighted Chebyshev-sum inequality.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1

open Real
open scoped ArithmeticFunction.sigma

/-- Unconditional Alaoglu–Erdős (1944) structural characterization of colossally abundant integers
with at least four distinct prime factors and tangent exponent `e ∈ (0, 1/28]`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → 4 ≤ m.primeFactors.card →
    ∀ e : ℝ, 0 < e → e ≤ (1 : ℝ) / 28 →
      (∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
      ∃ P : ℕ, P.Prime ∧ 7 ≤ P ∧ m.primeFactors = Nat.primesLE P ∧
        (∀ p ∈ Nat.primesLE P,
          1 ≤ m.factorization p ∧
          ((p : ℝ) ^ (m.factorization p + 2) - 1) / ((p : ℝ) ^ (m.factorization p + 1) - 1) ≤
            (p : ℝ) ^ (1 + e) ∧
          (p : ℝ) ^ (1 + e) ≤
            ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ (m.factorization p) - 1)) ∧
        (∀ q : ℕ, q.Prime → P < q → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) ∧
        (σ 1 m : ℝ) / m =
          (∏ p ∈ Nat.primesLE P, ((p : ℝ) / ((p : ℝ) - 1))) *
            (∏ p ∈ Nat.primesLE P, (1 - ((p : ℝ) ^ (m.factorization p + 1))⁻¹)) ∧
        Real.log (m : ℝ) = ∑ p ∈ Nat.primesLE P, (m.factorization p : ℝ) * Real.log (p : ℝ)

/-- Robin's (1984) conditional Mertens-product vs. weighted-Chebyshev-sum inequality under the
Riemann Hypothesis for integers satisfying the Alaoglu–Erdős CA structure. -/
def H2 : Prop :=
  RiemannHypothesis →
    ∀ m P : ℕ, 5040 < m → P.Prime → 7 ≤ P → m.primeFactors = Nat.primesLE P →
      ∀ e : ℝ, 0 < e → e ≤ (1 : ℝ) / 28 →
        (∀ p ∈ Nat.primesLE P,
          1 ≤ m.factorization p ∧
          ((p : ℝ) ^ (m.factorization p + 2) - 1) / ((p : ℝ) ^ (m.factorization p + 1) - 1) ≤
            (p : ℝ) ^ (1 + e) ∧
          (p : ℝ) ^ (1 + e) ≤
            ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ (m.factorization p) - 1)) →
        (∀ q : ℕ, q.Prime → P < q → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e) →
        (∏ p ∈ Nat.primesLE P, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ Nat.primesLE P, (1 - ((p : ℝ) ^ (m.factorization p + 1))⁻¹)) <
          exp eulerMascheroniConstant *
            Real.log (∑ p ∈ Nat.primesLE P, (m.factorization p : ℝ) * Real.log (p : ℝ))

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H3 := by
  intro h1 h2 hRH m hm hcard ⟨e, he0, he28, hmax⟩
  obtain ⟨P, hP_pr, hP7, hsupp, hexp, hgt, hsig, hlog⟩ := h1 m hm hcard e he0 he28 hmax
  have hineq := h2 hRH m P hm hP_pr hP7 hsupp e he0 he28 hexp hgt
  rw [← hsig, ← hlog] at hineq
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [div_lt_iff₀ hm_pos] at hineq
  linarith

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1
