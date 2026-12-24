import OMAStatements.S_oeis_a284047

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a284047.R1: prime-sum and prime-sum-of-squares walk: injectivity and range

A284047 starts `a(1) = 1`; each later term is the least unused positive integer `m` for which both
`m + a(n-1)` and `m^2 + a(n-1)^2` are prime. The conjecture is that the sequence is a permutation of
the positive integers. The statement quantifies over every sequence satisfying the defining rule and
asks for the two halves of that conjecture:

* `H1`: `a` is injective on the positive indices.
* `H2`: every positive integer occurs.

`H1` is forced by the "not already in the sequence" clause of the rule; `H2` is the conjecture.
-/

namespace OMA.R_oeis_a284047_R1

open OMA.S_oeis_a284047

/-- Every sequence with the defining rule is injective on the positive indices. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA284047 a → Set.InjOn a {n | 1 ≤ n}

/-- Every positive integer occurs in every sequence with the defining rule. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA284047 a → ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284047.main := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩

end OMA.R_oeis_a284047_R1
