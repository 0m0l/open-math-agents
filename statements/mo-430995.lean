import Mathlib

/-!
# Eventually different functions in an inaccessible product

This formalizes the question about a family of the largest requested size,
2^κ, for a continuous strictly increasing sequence of factors with supremum κ.
Mathlib represents the index order by the elements of the initial ordinal of
the strongly inaccessible cardinal κ. The factors are positive cardinals,
and continuity at each nonzero limit index means that the factor there is the
least upper bound of all earlier factors.

Each member of the product is a dependent function with values in a type
representing the corresponding factor cardinal. A family of size 2^κ is
represented by an embedding from the Boolean-valued functions on the index
type. Distinct inputs give outputs that differ at every index from some
index onwards.

Source [MathOverflow 430995](https://mathoverflow.net/questions/430995).
-/

namespace OMA.S_mo_430995

universe u

theorem main :
    ∀ κ : Cardinal.{u}, κ.IsInaccessible →
      ∀ sizes : κ.ord.ToType → Cardinal.{u}, StrictMono sizes →
        (∀ i, 0 < sizes i) → IsLUB (Set.range sizes) κ →
        (∀ i, Order.IsSuccLimit i → IsLUB (sizes '' Set.Iio i) (sizes i)) →
        ∃ family : (κ.ord.ToType → Bool) ↪ ((i : κ.ord.ToType) → (sizes i).out),
          ∀ a b, a ≠ b → ∃ i₀, ∀ i, i₀ ≤ i → family a i ≠ family b i := by
  sorry

end OMA.S_mo_430995
