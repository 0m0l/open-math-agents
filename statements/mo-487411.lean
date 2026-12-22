import Mathlib

/-!
# The relation of classifying stacks and central extensions

Source: https://mathoverflow.net/questions/487411
Credit: @marcusbuffett
-/

namespace OMA.S_mo_487411

open scoped BigOperators

/-- On sections, the multiplication of the torsor obtained from a
homomorphism to the classifying stack of an abelian group is equivariant
for the product of two translations. The inclusion supplied by the
identity fiber therefore lands in the center. -/
theorem main : ∀ (E T : Type*) [CommGroup E] [Group T] [MulAction E T],
    (∀ (e f : E) (a b : T), (e • a) * (f • b) = (e * f) • (a * b)) →
    ∃ i : E →* T, (∀ e, i e = e • (1 : T)) ∧ i.range ≤ Subgroup.center T := by
  sorry

end OMA.S_mo_487411
