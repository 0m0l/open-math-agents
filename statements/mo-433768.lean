import Mathlib

/-!
# Closedness of functionals represented by derivative integrals

This states the main norm-closedness question for the dual of bounded real
`C^k` functions on Euclidean space.
[MathOverflow question 433768](https://mathoverflow.net/questions/433768)

The derivatives are evaluated along tuples of coordinate vectors, including the
empty tuple for the function itself. Ordered tuples can list a mixed derivative
more than once. The repeated terms can be combined by adding their measures.
The norm is the supremum of the absolute values over all these derivatives and
points. This is equivalent to taking the supremum of the Fréchet derivative
norms at the finitely many orders. All test functions have bounded derivatives.

A finite signed Radon measure is represented by a difference of two finite
positive Borel measures on Euclidean space. The integrands are bounded and
continuous, so their integrals against these measures are defined. The dual-norm
closure is expressed by arbitrarily small errors bounded on every test function
by its norm. Pointwise convergence gives linearity of the limit. The bound at
error one gives continuity in the test norm.
-/

namespace OMA.S_mo_433768

open MeasureTheory
open scoped BigOperators

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev PartialIndex (d k : ℕ) := Σ j : Fin (k + 1), Fin (j : ℕ) → Fin d

noncomputable def partialDerivative {d k : ℕ} (i : PartialIndex d k) (f : Space d → ℝ)
    (x : Space d) : ℝ :=
  iteratedFDeriv ℝ (i.1 : ℕ) f x (fun j => EuclideanSpace.single (i.2 j) 1)

abbrev Test (d k : ℕ) :=
  {f : Space d → ℝ // ContDiff ℝ k f ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : PartialIndex d k) x, |partialDerivative i f x| ≤ M}

noncomputable def testNorm {d k : ℕ} (f : Test d k) : ℝ :=
  sSup {y : ℝ | ∃ (i : PartialIndex d k) (x : Space d), y = |partialDerivative i f.val x|}

def HasRepresentation {d k : ℕ} (ρ : Test d k → ℝ) : Prop :=
  ∃ positive negative : PartialIndex d k → Measure (Space d),
    (∀ i, IsFiniteMeasure (positive i) ∧ IsFiniteMeasure (negative i)) ∧
    ∀ f, ρ f = ∑ i, ((∫ x, partialDerivative i f.val x ∂(positive i)) -
      (∫ x, partialDerivative i f.val x ∂(negative i)))

theorem main : ∀ (d k : ℕ), 0 < d → 0 < k → ∀ ρ : Test d k → ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ σ : Test d k → ℝ, HasRepresentation σ ∧
      ∀ f, |σ f - ρ f| ≤ ε * testNorm f) → HasRepresentation ρ := by
  sorry

end OMA.S_mo_433768
