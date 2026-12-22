import OMAStatements.S_oeis_a252984

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a252984.R1: the permutation claim split into injectivity and surjectivity

A252984: `a(0) = 4`, and `a(n)` is the least positive integer not used before such that the sum of
the terms so far divides their product. The entry conjectures that the sequence is a permutation of
the positive integers; here it is stated as `Function.Injective a` together with "every positive
integer occurs".

The two halves:

* `H1` (injectivity): no integer occurs at two indices. The greedy rule only takes unused integers,
  so the work is that the rule keeps producing defined values rather than a junk repeat.
* `H2` (surjectivity): every positive integer occurs. The divisibility condition ties the new term
  to the running sum and product, and it is not known to admit every integer; this is the open half.

`main` pairs the two halves; together they say exactly that `a` permutes the positive integers.
-/

namespace OMA.R_oeis_a252984_R1

open OMA.S_oeis_a252984

/-- No integer occurs at two indices: injectivity. -/
def H1 : Prop :=
  Function.Injective a

/-- Every positive integer occurs: surjectivity. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, a k = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252984.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a252984_R1
