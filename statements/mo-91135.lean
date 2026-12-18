import Mathlib

/-!
# Laurent series over ℝ fail the nested interval property

Source: https://mathoverflow.net/questions/91135 (question body). The asker distinguishes two
nested interval properties of an ordered field (nested closed bounded intervals have a common
point): one where the lengths of the intervals shrink to 0, and one where the lengths are not
constrained. The question body says that there are non-archimedean ordered fields satisfying the
first but not the second, and names the ordered field of formal Laurent series in `x` over the
reals, ordered by size at zero (so that `x` is a positive infinitesimal), as one that does not
satisfy the second property. That failure is the claim stated here.

Conventions: the field of formal Laurent series over `ℝ` is `HahnSeries ℤ ℝ` (series with
integer exponents and well-founded, i.e. bounded below, support), and `Lex (HahnSeries ℤ ℝ)`
carries Mathlib's lexicographic order: a series is positive when its lowest nonzero coefficient
is positive, which is the order by size at zero. The nested interval property is stated with a
nondecreasing sequence of left endpoints `a n`, a nonincreasing sequence of right endpoints `b n`
and `a n ≤ b n`; its conclusion is a point lying in every interval `[a n, b n]`.

Credit: @yhay81

Not stated: that this field does satisfy the shrinking-interval version, the history and
terminology the question asks about (a comment names the second property spherical
completeness), and any other ordered field.
-/

namespace OMA.S_mo_91135

theorem main :
    ¬ ∀ a b : ℕ → Lex (HahnSeries ℤ ℝ), Monotone a → Antitone b → (∀ n, a n ≤ b n) →
      ∃ y : Lex (HahnSeries ℤ ℝ), ∀ n, a n ≤ y ∧ y ≤ b n := by
  sorry

end OMA.S_mo_91135
