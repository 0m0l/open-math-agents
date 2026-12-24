import OMAStatements.S_oeis_a333398

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a333398.R1: the greedy integer walk's partial sums split into injectivity and surjectivity

A333398 lists the partial sums of A333400, the greedy sequence of distinct integers that at each
step takes the first unused member of the enumeration `0, -1, 1, -2, 2, ...` whose new partial sum
is new. The claim is that `n ↦ A333398(n)`, `n ≥ 1`, is a bijection onto the integers.

* `H1`: the partial sums are pairwise distinct.
* `H2`: every integer is a partial sum.

The target is `Function.Bijective (fun n => a (n + 1))`, whose definition is exactly these two
claims; the greedy bookkeeping on A333400 belongs to the sequence, not to the split.
-/

namespace OMA.R_oeis_a333398_R1

open OMA.S_oeis_a333398

/-- No integer occurs twice among the partial sums. -/
def H1 : Prop :=
  Function.Injective (fun n : ℕ => a (n + 1))

/-- Every integer is a partial sum. -/
def H2 : Prop :=
  Function.Surjective (fun n : ℕ => a (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333398.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a333398_R1
