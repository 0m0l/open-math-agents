import Mathlib

/-!
Source: https://mathoverflow.net/questions/362232

Are all set-valued sheaves on the big fppf site small, in the sense of
being colimits of small diagrams of representable sheaves?

The site over a base scheme is the full category of schemes over that
base with the fppf topology. Schemes have underlying data in universe
`u`, and both the sheaf values and the indexing categories are small
in that universe. The colimit is taken in the category of fppf sheaves.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_362232

/-- A small colimit presentation by sheaves represented by schemes over the base. -/
def IsSmallSheaf {S : Scheme.{u}}
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (D : I ⥤ Over S)
    (c : Cocone (D ⋙ (Scheme.fppfTopology.over S).yoneda)),
    c.pt = F ∧ Nonempty (IsColimit c)

theorem main :
    ∀ (S : Scheme.{u}) (F : Sheaf (Scheme.fppfTopology.over S) (Type u)),
      IsSmallSheaf F := by
  sorry

end OMA.S_mo_362232
