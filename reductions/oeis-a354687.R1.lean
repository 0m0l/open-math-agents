import OMAStatements.S_oeis_a354687

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a354687.R1: the new-difference permutation split into codomain, distinctness and range

A354687 has `a 1 = 1`, `a 2 = 2`, and each later term is the smallest positive number not used
yet that shares a factor with the previous term and whose difference from it has not occurred
as a difference of consecutive terms before. The entry (Scott R. Shannon) conjectures that the
sequence is a permutation of the positive integers.

The three components:

* `H1` (codomain): every term is positive — the `sInf` of the admissible set is attained. The
  previous term is at least 2, it has infinitely many multiples, and only finitely many
  differences are excluded, so admissible values remain; this hypothesis records that.
* `H2` (distinctness): no term repeats, because `k ∉ l` is required.
* `H3` (range): every positive integer occurs. This is the open core: the difference condition
  rules out finitely many candidates at each step, but there is no known argument that the
  remaining ones exhaust the positive integers.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a354687_R1

open OMA.S_oeis_a354687

/-- Every term is positive: an admissible candidate always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354687.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a354687_R1
