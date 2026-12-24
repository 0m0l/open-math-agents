import Mathlib

/-!
# Is Positivity decidable for integer linear recurrences of order 6?

Source: https://arxiv.org/abs/2612.20630
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_positivity_order_6

/-- One step on the window `w = [u n, …, u (n+5)]` of a recurrence with coefficients
`c = [c₁, …, c₆]`: drop `u n` and append `u (n+6) = c₁ u(n+5) + ⋯ + c₆ u(n)`. -/
def step (c w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) c w.reverse).sum]

/-- The term `u n` of the recurrence with coefficients `c` and initial values `u₀, …, u₅`. -/
def term (c u : List ℤ) (n : ℕ) : ℤ :=
  ((step c)^[n] u).headD 0

/-- The Positivity problem at order 6: the input consists of six integer coefficients and six
integer initial values, and `u n ≥ 0` for every `n`. -/
def Positive (x : List ℤ × List ℤ) : Prop :=
  x.1.length = 6 ∧ x.2.length = 6 ∧ ∀ n, 0 ≤ term x.1 x.2 n

/-- Is Positivity decidable for integer linear recurrences of order 6: is there an algorithm
(Mathlib's `ComputablePred`) deciding, for all order-6 inputs, whether every term is nonnegative?
Inputs of the wrong shape are rejected, which is decidable. A disproof shows no algorithm exists. -/
theorem main : ComputablePred Positive := by
  sorry

end OMA.S_positivity_order_6
