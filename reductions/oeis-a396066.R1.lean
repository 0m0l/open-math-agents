import OMAStatements.S_oeis_a396066

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a396066.R1: the quartic-prime permutation split into codomain, distinctness and range

A396066 has `a 1 = 1`, and each later term is the smallest positive integer not used yet such
that `a (n-1)^4 + k^4` is prime. The entry conjectures that the sequence is a permutation of
the positive integers.

The three components:

* `H1` (codomain): every term is positive — the set of admissible `k` is nonempty, so the
  `sInf` is not the junk value 0. This is where the conjecture also asserts that the sequence
  never gets stuck.
* `H2` (distinctness): no value repeats, because `k ∉ l` is required.
* `H3` (range): every positive integer occurs. This is the open core: admissibility is a
  primality condition on a quartic sum with the previous term, and no known argument shows that
  every integer is eventually admissible.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a396066_R1

open OMA.S_oeis_a396066

/-- Every term is positive: an admissible quartic partner always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a396066.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a396066_R1
