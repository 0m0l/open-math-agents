import Mathlib

/-!
# A relative Ore theorem for infinite groups

Source: https://mathoverflow.net/questions/323887

Credit: Sebastien Palcoux

Ore's theorem says that if `H ≤ G` are finite groups and the interval `[H, G]` of the subgroup
lattice is distributive, then `G = ⟨H, g⟩` for some `g ∈ G`. The question asks whether this
extends to infinite groups. Question 2(3) adds the hypothesis that every subgroup `K` with
`H < K ≤ G` has finite index in `G`.

Distributivity of `[H, G]` is stated for subgroups containing `H`; meets and joins in the
interval are the meets and joins of `Subgroup G`.

By the implications listed in the question (Q1 > Q2(1) > Q2(2) > Q2(3)), a negative answer to
Question 2(3) is also a negative answer to Questions 1, 2(1) and 2(2).
-/

namespace OMA.S_mo_323887

/-- Question 2(3) of MathOverflow 323887: if `[H, G]` is distributive and every subgroup strictly
containing `H` has finite index, is `G = ⟨H, g⟩` for some `g`? -/
theorem main : ∀ (G : Type) [Group G] (H : Subgroup G),
    (∀ A B C : Subgroup G, H ≤ A → H ≤ B → H ≤ C → A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C) →
    (∀ K : Subgroup G, H < K → K.FiniteIndex) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  sorry

end OMA.S_mo_323887
