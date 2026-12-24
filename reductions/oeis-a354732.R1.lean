import OMAStatements.S_oeis_a354732

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a354732.R1: one non-coprime pair per window of four: bijection triple and prime order

A354732 is the lexicographically earliest sequence of distinct positive integers in which any run of
four consecutive terms has exactly one pair sharing a prime divisor. The entry conjectures a
permutation of the positive integers with the primes in their natural order.

* `H1`-`H3`: the three components of the bijection onto the positive integers.
* `H4`: the primes appear in increasing order.

`H1` and `H2` follow from the greedy "least unused" choice; `H3` is the conjecture; `H4` is the
entry's second claim and does not follow from `H1`-`H3`.
-/

namespace OMA.R_oeis_a354732_R1

open OMA.S_oeis_a354732

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The primes appear in increasing order. -/
def H4 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a354732.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end OMA.R_oeis_a354732_R1
