import OMAStatements.S_oeis_a391791
import Mathlib

/-!
# OEIS A391791: bounded verification plus the remaining large range

The game value `U` is defined by a double supremum over the unused coins, so the
optimality of the first coin is an explicit finite computation for each fixed `n`,
but there is no structural recursion in `n`.  We therefore split the claim into

* `H1`: the finitely many instances `10 ≤ n ≤ 12`, each a finite computation over
  the `2^n` game tree (checked exhaustively outside Lean for these three values);
* `H2`: the remaining range `12 < n`.

`main` is the propositional bookkeeping that these two ranges cover `9 < n`.
-/

open OMA.S_oeis_a391791

namespace OMA.R_oeis_a391791_R1

/-- The bounded range of instances, decided by exhaustive search of the game tree. -/
def H1 : Prop := ∀ n : ℕ, 9 < n → n ≤ 12 → ∀ c ∈ Finset.Icc 1 n,
  U (n - 1) ((Finset.Icc 1 n).erase c) c 0 ≤
    U (n - 1) ((Finset.Icc 1 n).erase ((n + 3) / 2)) ((n + 3) / 2) 0

/-- The general range of instances, requiring the actual structure of the game. -/
def H2 : Prop := ∀ n : ℕ, 12 < n → ∀ c ∈ Finset.Icc 1 n,
  U (n - 1) ((Finset.Icc 1 n).erase c) c 0 ≤
    U (n - 1) ((Finset.Icc 1 n).erase ((n + 3) / 2)) ((n + 3) / 2) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391791.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 12
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a391791_R1
