import OMAStatements.S_oeis_a060651

/-!
# Reduction of OEIS A060651

The target says two sequences agree for every `n ≥ 1`:

  `∀ n, 1 ≤ n → a n = c n`

For naturals, `a n = c n` is exactly the conjunction of the two opposite inequalities. Splitting the equality
into `a n ≤ c n` and `c n ≤ a n` is a genuine decomposition here: the two directions come from different
arguments (an upper bound on the least suitable prime versus a construction showing a prime of that size
exists), and **either one-sided bound on its own is a real result** — e.g. `a n ≤ c n` for all `n ≥ 1` is
already a statement worth proving.

`main` reassembles the equality with `le_antisymm`.
-/

namespace OMA.R_oeis_a060651_R1

open OMA.S_oeis_a060651

/-- The sequence `a` is bounded above by `c`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → a n ≤ c n

/-- The sequence `c` is bounded above by `a`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → c n ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060651.main := by
  intro h1 h2 n hn
  exact le_antisymm (h1 n hn) (h2 n hn)

end OMA.R_oeis_a060651_R1
