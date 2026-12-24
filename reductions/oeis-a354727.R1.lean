import OMAStatements.S_oeis_a354727

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a354727.R1: the gcd-and-new-difference walk: bijection triple and the fixed-point list

A354727 starts `1, 2`; each later term is the smallest unused positive number that shares a factor
with the previous term and whose difference to it is new. Shannon conjectured that the sequence is a
permutation of the positive integers and observed the fixed points `1, 2, 15, 32, 100, 115, 300, 720`
among the first 100000 terms.

* `H1`-`H3`: codomain, distinctness and range of the bijection.
* `H4`: every fixed point is in that list, the second, independent claim of the entry.

`H3` is the permutation conjecture; `H4` is a statement about the values `a(n) = n` that no
permutation argument gives.
-/

namespace OMA.R_oeis_a354727_R1

open OMA.S_oeis_a354727

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The only fixed points lie in the listed set. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n = n → n ∈ ({1, 2, 15, 32, 100, 115, 300, 720} : Finset ℕ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a354727.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end OMA.R_oeis_a354727_R1
