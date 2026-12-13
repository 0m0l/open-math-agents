import Mathlib

/-!
# Primitive elements of number fields

The question defines the minimal polynomial of a number field `K` through the set
`S_K = {α ∈ K : K = ℚ(α)}`, which is nonempty by the primitive element theorem it quotes.
Formalized here: that theorem for number fields: there is `α ∈ K` with `ℚ(α) = K`.

Source: https://mathoverflow.net/questions/283953
-/

namespace OMA.S_mo_283953

theorem main : ∀ (K : Type) [Field K] [NumberField K], ∃ α : K, IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ := by
  sorry

end OMA.S_mo_283953
