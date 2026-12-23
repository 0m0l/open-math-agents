import Mathlib

/-!
# `K((X))` with its `X`-adic topology is not locally compact when `K` is infinite

Source: https://mathoverflow.net/questions/327079 (no answers), comment on the question (score 0):
"Laurent series over a finite field will be locally compact, while the `x`-adic topology of
`K((x))` is never locally compact if `K` is infinite (as all fields of characteristic 0 are)."

Conventions. `LaurentSeries K` is Mathlib's field `K⸨X⸩` of Laurent series, with its topology from
the `X`-adic valuation (`LaurentSeries.valued`, the instance `Valued K⸨X⸩ ℤᵐ⁰`).

Stated here: the second half of the comment, for every infinite field `K`,
`¬ LocallyCompactSpace (LaurentSeries K)`.

Credit: @yhay81

Not stated: the first half of the comment (local compactness for finite `K`) and the question's
main topic (calculus on Laurent series fields of characteristic zero).
-/

namespace OMA.S_mo_327079

theorem main : ∀ (K : Type) [Field K] [Infinite K], ¬ LocallyCompactSpace (LaurentSeries K) := by
  sorry

end OMA.S_mo_327079
