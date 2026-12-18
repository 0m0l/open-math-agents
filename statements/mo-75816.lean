import Mathlib

/-! # The generalization of semidirect product and HNN extension
Source: https://mathoverflow.net/questions/75816 -/

namespace OMA.S_mo_75816

/-- The relators for the two canonical maps into the free product. -/
def relators {G H : Type} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)
    (φ : B →* MulAut A) : Set (Monoid.Coprod G H) :=
  {r | ∃ (a : A) (b : B), r =
    (Monoid.Coprod.inr (b : H))⁻¹ * Monoid.Coprod.inl (a : G) *
      Monoid.Coprod.inr (b : H) * (Monoid.Coprod.inl (φ b a : G))⁻¹}

def presented {G H : Type} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)
    (φ : B →* MulAut A) := (Monoid.Coprod G H) ⧸ Subgroup.normalClosure (relators A B φ)

/-- The asserted semidirect product specialization requires the canonical copy of G to embed. -/
theorem main : ∀ (G H : Type) [Group G] [Group H]
    (φ : (⊤ : Subgroup H) →* MulAut (⊤ : Subgroup G)),
    Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure (relators ⊤ ⊤ φ))).comp
      (Monoid.Coprod.inl : G →* Monoid.Coprod G H)) := by sorry

end OMA.S_mo_75816
