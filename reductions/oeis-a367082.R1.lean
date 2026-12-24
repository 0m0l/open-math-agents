import OMAStatements.S_oeis_a367082

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a367082.R1: least novel multiple of the prime dividing exactly one of the last two terms

A367082 starts `1, 2`; for `n > 2` the next term is the least novel multiple of the greatest prime
dividing exactly one of `a(n-1)`, `a(n-2)`, and if no such prime exists, of the least prime dividing
neither. The entry conjectures a permutation of the positive integers with the primes in increasing
order.

* `H1`-`H3`: codomain, distinctness and range of `a` on the positive integers.
* `H4`: the primes appear in increasing order.

The prime selection rule and the "least novel multiple" search are part of the step; the split is
the bijection plus the independent order claim.
-/

namespace OMA.R_oeis_a367082_R1

open OMA.S_oeis_a367082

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
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a367082.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end OMA.R_oeis_a367082_R1
