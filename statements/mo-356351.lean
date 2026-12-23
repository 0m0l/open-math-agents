import Mathlib

/-!
# A finite abelian group has a nontrivial quadratic character iff its order is even

Source: https://mathoverflow.net/questions/356351, comment by GH from MO. Discussing Siegel's
genus characters of a ring class group, the comment notes that the ring class group there has
`f + 1` elements and that nontrivial quadratic characters exist if and only if `f + 1` is even.

Stated here: the group-theoretic fact behind that remark, for every finite commutative group
`A` (in the comment, the ring class group): a quadratic character is a homomorphism to
`{±1} = ℤˣ`, and a nontrivial one exists exactly when `2` divides the order of `A`.

Credit: @yhay81

Not stated here: the construction of the ring class group of conductor `f`, the count `f + 1`
of its elements in the case of the comment, and Siegel's formulas for the genus characters.
-/

namespace OMA.S_mo_356351

/-- A finite commutative group has a nontrivial homomorphism to `ℤˣ = {±1}` if and only if its
order is even. -/
theorem main :
    ∀ (A : Type) [CommGroup A] [Fintype A],
      (∃ χ : A →* ℤˣ, χ ≠ 1) ↔ 2 ∣ Fintype.card A := by
  sorry

end OMA.S_mo_356351
