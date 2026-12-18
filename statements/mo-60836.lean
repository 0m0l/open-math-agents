import Mathlib

/-!
# Choosing a special basis for a free group

Source: https://mathoverflow.net/questions/60836
Credit: @bry789123-star

The post gives the example: if `F = ⟨a, b⟩` is free and `g = (ab)^3`, then
`g = a^3 b^3 [b,a]^3 g₃` with `g₃ ∈ γ₃`, the third term of the lower central series of `F`
(`γ₁ = F`; in Mathlib's 0-based indexing `γ₃` is `lowerCentralSeries ⊤ 2`).
The post does not say which commutator convention it uses, so the identity is stated for both
usual ones, `[b,a] = b⁻¹a⁻¹ba` (M. Hall, whom the post cites) and `[b,a] = bab⁻¹a⁻¹` (Mathlib).
The post's further expansion of `g₃` modulo `γ₄` and its question (whether a basis refining the
lower central series exists in which every element has a finite expression) are not stated.
-/

namespace OMA.S_mo_60836

/-- The first free generator of the free group of rank 2. -/
abbrev a : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The second free generator of the free group of rank 2. -/
abbrev b : FreeGroup (Fin 2) := FreeGroup.of 1

theorem main :
    (∃ g₃ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * (b⁻¹ * a⁻¹ * b * a) ^ 3 * g₃) ∧
    (∃ g₃ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * (b * a * b⁻¹ * a⁻¹) ^ 3 * g₃) := by
  sorry

end OMA.S_mo_60836
