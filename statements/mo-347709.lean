import Mathlib

/-! Source: https://mathoverflow.net/questions/347709 -/

namespace OMA.S_mo_347709

/-- A finite system of equations for a complement. The representatives s
are fixed; the unknowns u take values in the abelian subgroup A.
In additive notation on A each equation is linear, with the conjugation
action as a coefficient and the factor set of s as its inhomogeneous term. -/
theorem main : ∀ (p : ℕ) (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ (A : Subgroup G) [A.Normal], (∀ a b : A, a * b = b * a) →
    ∀ (s : G ⧸ A → G), (∀ q, QuotientGroup.mk' A (s q) = q) →
    ((∃ H : Subgroup G, Subgroup.IsComplement' A H) ↔
    ∃ u : G ⧸ A → A, ∀ x y,
      (u x : G) * (s x * (u y : G) * (s x)⁻¹) *
        (s x * s y * (s (x * y))⁻¹) = (u (x * y) : G)) := by sorry

end OMA.S_mo_347709
