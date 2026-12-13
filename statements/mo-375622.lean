import Mathlib

/-!
# The commutator identities as printed in the question

Source: https://mathoverflow.net/questions/375622 (question body). Groups act on each other on the
right, each group acting on itself by conjugation; from the stated compatibility condition
`g₁^(h^g) = g₁^(g⁻¹hg)`, the conjugation action is `h^g = g⁻¹ h g`. The asker then writes: for
any `x, y ∈ G`, suppose `[x,y] = x y x⁻¹ y⁻¹`; then `[x₁x, y] = [x₁,y]^x [x,y]` and
`[x, y₁y] = [x,y] [x,y₁]^y`.

Stated here, with `[x,y] = x y x⁻¹ y⁻¹` and `a^g = g⁻¹ a g` as in the question: both identities
hold in every group.

Credit: @yhay81

Not stated: the identities with the other commutator convention `[x,y] = x⁻¹ y⁻¹ x y`, the
non-abelian tensor product of two groups, and the question's own ask about tensor products of
more than two groups.
-/

namespace OMA.S_mo_375622

theorem main : ∀ (G : Type) [Group G] (x₁ x y y₁ : G),
    (x₁ * x) * y * (x₁ * x)⁻¹ * y⁻¹ = (x⁻¹ * (x₁ * y * x₁⁻¹ * y⁻¹) * x) * (x * y * x⁻¹ * y⁻¹) ∧
    x * (y₁ * y) * x⁻¹ * (y₁ * y)⁻¹ = (x * y * x⁻¹ * y⁻¹) * (y⁻¹ * (x * y₁ * x⁻¹ * y₁⁻¹) * y) := by
  sorry

end OMA.S_mo_375622
