import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularizing the divergent sum of powers

Source: https://mathoverflow.net/questions/84247
Credit: @kent234535

The finite sum of k-th powers extends to the Faulhaber polynomial. Evaluating
this polynomial at −1/2 gives the proposed regularized values. The alternative
interpretation asked for in the post is a difference of separately
zeta-regularized tails, the positive integers and the positive half-integers.
For k > 0 their values are represented by Riemann zeta and the Hurwitz zeta
with parameter 1/2. The final clause concerns the harmonic-series limit
from the edit. These are regularization identities for finite assigned values.
-/

namespace OMA.S_mo_84247

open Filter
open scoped Topology

noncomputable def faulhaber (k : ℕ) (n : ℚ) : ℚ :=
  ((Polynomial.bernoulli (k + 1)).eval (n + 1) -
    (Polynomial.bernoulli (k + 1)).eval 1) / (k + 1)

theorem main :
    (∀ k n : ℕ, faulhaber k (n : ℚ) =
      ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ k)) ∧
    (∀ k : ℕ, (faulhaber k (-1/2) : ℂ) =
      (2 - ((2 : ℂ) ^ k)⁻¹) * riemannZeta (-(k : ℂ))) ∧
    (∀ k : ℕ, 0 < k → (faulhaber k (-1/2) : ℂ) =
      riemannZeta (-(k : ℂ)) - HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (-(k : ℂ))) ∧
    Tendsto (fun s : ℂ => riemannZeta s * (2 - (2 : ℂ)^s))
      (𝓝[≠] 1) (𝓝 (-2 * Complex.log 2)) := by
  sorry

end OMA.S_mo_84247
