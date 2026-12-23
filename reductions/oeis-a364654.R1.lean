import OMAStatements.S_oeis_a364654
import Mathlib

/-!
# A364654: a bounded start-up check plus the remaining range

`A364654` lists the nonnegative integers that are a sum of two seventh powers,
`0, 1, 2, 127, 128, 129, 256, ...`.  The OEIS entry records Don Zagier's
conjecture that `x ^ 7 + 3 * y ^ 7` is injective on the rationals, which is
equivalent to: no positive term of the sequence is exactly three times another
term.

Since the negation `s = 3 * t` forces `s = 3 * t`, the case `t <= 25` involves
only the bounded range `s <= 75`, where `s = x ^ 7 + y ^ 7` leaves very few
pairs `(x, y)` to inspect.  We split the statement into:

* `H1`: the finitely many possibilities with `t <= 25` (hence `s <= 75`);
* `H2`: the remaining range `25 < t`.

`H1` is the finite start-up check; `H2` is the genuine content of the
conjecture.
-/

open OMA.S_oeis_a364654

namespace OMA.R_oeis_a364654_R1

/-- The finite check: no term `t <= 25` has `3 * t` again a term, so no
`(s, t)` with `s <= 75` and `t <= 25` violates the claim. -/
def H1 : Prop :=
  ∀ s t : ℕ, t ≤ 25 → s ≤ 75 → IsTerm s → IsTerm t → 0 < t → s ≠ 3 * t

/-- The remaining range: no term `t > 25` has `3 * t` again a term. -/
def H2 : Prop :=
  ∀ s t : ℕ, 25 < t → IsTerm s → IsTerm t → 0 < t → s ≠ 3 * t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364654.main := by
  intro h1 h2 s t hs ht htpos hst
  have hsub : s = 3 * t := hst
  subst hsub
  by_cases h : t ≤ 25
  · exact h1 (3 * t) t h (by omega) hs ht htpos rfl
  · exact h2 (3 * t) t (by omega) hs ht htpos rfl

end OMA.R_oeis_a364654_R1
