import Mathlib

/-!
# Is the Positivity problem decidable at every order?

Source: https://arxiv.org/abs/2612.33319
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_positivity_general

/-- One step on the window `w = [u n, …, u (n+k-1)]` of a recurrence with coefficients
`c = [c₁, …, c_k]`: drop `u n` and append `u (n+k) = c₁ u(n+k-1) + ⋯ + c_k u(n)`. -/
def step (c w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) c w.reverse).sum]

/-- The term `u n` of the recurrence with coefficients `c` and initial values `u₀, …, u_{k-1}`. -/
def term (c u : List ℤ) (n : ℕ) : ℤ :=
  ((step c)^[n] u).headD 0

/-- The Positivity problem: the input consists of `k` integer coefficients and `k` integer initial
values (any order `k`), and `u n ≥ 0` for every `n`. -/
def Positive (x : List ℤ × List ℤ) : Prop :=
  x.1.length = x.2.length ∧ ∀ n, 0 ≤ term x.1 x.2 n

/-- Positivity is decidable: some algorithm (Mathlib's `ComputablePred`) decides, for inputs of every
order, whether every term is nonnegative. Inputs of the wrong shape (lengths differ) are rejected,
which is decidable. A disproof shows that no algorithm exists. -/
theorem main : ComputablePred Positive := by
  sorry

end OMA.S_positivity_general
