import OMAStatements.S_oeis_a374379

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a374379.R1: the primorial-kernel sequence: injectivity, range and prime order

A374379 starts `1, 2`; the next term is the least novel `k` whose radical does not divide the radical
of the product of the previous two terms while the radical of the triple product is a primorial. The
entry conjectures a permutation of the positive integers with the primes in order.

* `H1`, `H2`: injectivity on the positive indices and range, for every sequence with the defining
  rule.
* `H3`: the primes appear in increasing order.

`H1` and `H2` are the two halves of the permutation conjecture, `H3` is the independent order claim;
the statement's target is `(H1 ∧ H2) ∧ H3` under the rule.
-/

namespace OMA.R_oeis_a374379_R1

open OMA.S_oeis_a374379

/-- Every sequence with the defining rule is injective on the positive indices. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a → Set.InjOn a {n | 1 ≤ n}

/-- Every positive integer occurs in every sequence with the defining rule. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a → ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m

/-- The primes appear in increasing order. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a → ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a374379.main := by
  intro h1 h2 h3 a ha
  exact ⟨⟨h1 a ha, h2 a ha⟩, h3 a ha⟩

end OMA.R_oeis_a374379_R1
