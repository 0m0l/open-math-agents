import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Global elliptic regularity with unrelated exponents
Source: https://mathoverflow.net/questions/117409

Use any finite family of nested coordinate balls covering the closed
manifold by the smaller balls. T has positive even order 2m. Fix the
weak equation Tu=f of the question. Testing in each chart is legitimate
by extension by zero of compactly supported tests and absorbing the
smooth volume density. Distributional convergence of mollified equations
alone would not imply boundedness in Lᵖ.

Index all exponents by their reciprocals. a = 1/p, b = 1/q. L r means
u ∈ L^(1/r) globally, W j r means W^(2m,1/r) on the smaller ball j.
The inputs are the following local results and norm comparisons.
* Finite volume gives L (max a b). For a ≤ r ≤ max a b the right side
  belongs to L^(1/r) on each larger ball. The Euclidean interior
  distributional regularity theorem at that same exponent gives W j r
  from L r. No boundary or global higher integrability is presumed.
* Use just one derivative in Sobolev embedding on each smaller ball.
  The strict gain δ = 1/(dim M + 1) avoids the critical endpoint.
  Sum over the finite cover to obtain L (max a (r−δ)).
* At the final exponent, w j is the local high norm. Its interior
  estimate uses only the low norms of f and u on the larger ball,
  bounded here by the global norms F,U with chart factors in C j.
  The sum of high norms on the smaller balls controls the manifold
  norm S by the fixed atlas and a partition of unity.

We prove the finite iteration including q < p, then the global estimate
with no iteration constant and in particular no q-dependence.
-/

namespace OMA.S_mo_117409

theorem main : ∀ {J : Type} [Fintype J] (a b δ : ℝ)
    (L : ℝ → Prop) (W : J → ℝ → Prop)
    (w C : J → ℝ) (F U S K : ℝ),
    0 < a → a < 1 → 0 < b → b < 1 → 0 < δ → 0 ≤ K →
    L (max a b) →
    (∀ r, a ≤ r → r ≤ max a b → L r → ∀ j, W j r) →
    (∀ r, a ≤ r → r ≤ max a b → (∀ j, W j r) → L (max a (r-δ))) →
    (∀ j, L a → W j a → w j ≤ C j * (F+U)) →
    ((∀ j, W j a) → S ≤ K * ∑ j, w j) →
    L a ∧ (∀ j, W j a) ∧ S ≤ (K * ∑ j, C j) * (F+U) := by
  sorry

end OMA.S_mo_117409
