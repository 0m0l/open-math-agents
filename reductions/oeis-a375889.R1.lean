import OMAStatements.S_oeis_a375889

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a375889.R1: the factor-sharing bitwise-nested walk: positivity, injectivity and range

A375889 starts `1, 3`; each later term is the smallest unused positive number that shares a factor
with the previous term and satisfies `m AND a(n-1) = min m (a(n-1))` (the smaller is a bitwise
submask of the larger). The comment conjectures a permutation of the positive integers.

* `H1`: every term is positive.
* `H2`: no value occurs twice.
* `H3`: every positive integer occurs.

`H1` and `H2` hold by construction of the greedy step, `H3` is the conjecture; the bitwise nesting
condition belongs to the step.
-/

namespace OMA.R_oeis_a375889_R1

open OMA.S_oeis_a375889

/-- Every term is positive. -/
def H1 : Prop :=
  ∀ n, 0 < a n

/-- No value occurs twice. -/
def H2 : Prop :=
  Function.Injective a

/-- Every positive integer occurs. -/
def H3 : Prop :=
  ∀ m, 0 < m → ∃ n, a n = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a375889.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a375889_R1
