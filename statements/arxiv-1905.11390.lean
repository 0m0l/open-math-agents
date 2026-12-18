import Mathlib

/-!
# The intersection-multiplicity inequality in the case t ∣ k_M, γ ≥ 3, fails

Source: https://arxiv.org/abs/1905.11390 (Daniele Bartoli, Maria Montanucci, Towards the full
classification of exceptional scattered polynomials, proof of Proposition 3.6, case t ∣ k_M)

> Assume first that t ∣ k_M so that k_M = γt, γ ≥ 1. Then from (bez) and (int1) we get
> (q^t − q − 1)^2/4 + (q^t + 1) q^{k_M + t}/4 ≥ 2(q^{γt} + q^t − q − 1)^2/9,
> which is false whenever γ ≥ 3.

(The source prints the exponent as q^{k:M+t}, a typo for q^{k_M + t} = q^{γt + t}.)

What is stated: this numerical claim from the proof of Proposition 3.6: for all integers t ≥ 2
(the standing assumption of Proposition 3.6) and γ ≥ 3, the displayed inequality between real
numbers does not hold. In the paper q is a prime power; the claim is stated here more generally for
every integer q ≥ 2. Proposition 3.6 itself (absolutely irreducible components of the curve C_f),
and the companion claim for the case t ∤ k_M, are not stated here.

Conventions: q, t, γ are natural numbers cast to ℝ; k_M + t is written γ * t + t; all powers
have natural exponents; the inequality is the real-number inequality `≥`.
-/

namespace OMA.S_arxiv_1905_11390

theorem main : ∀ q t γ : ℕ, 2 ≤ q → 2 ≤ t → 3 ≤ γ →
    ¬ (((q : ℝ) ^ t - q - 1) ^ 2 / 4 + ((q : ℝ) ^ t + 1) * (q : ℝ) ^ (γ * t + t) / 4 ≥
        2 * ((q : ℝ) ^ (γ * t) + (q : ℝ) ^ t - q - 1) ^ 2 / 9) := by
  sorry

end OMA.S_arxiv_1905_11390
