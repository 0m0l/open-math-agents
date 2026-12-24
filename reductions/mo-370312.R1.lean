import OMAStatements.S_mo_370312

-- Credit: @bigdegenenergy

namespace OMA.R_mo_370312_R1

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_370312 (IsProjectiveOver IsUniruled)

/-- The point and smooth curve bases. No assumptions on the fibers are needed here. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y),
    f ≫ pY = pX →
    ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    topologicalKrullDim Y ≤ 1 →
    Flat f

/-- The open higher-dimensional case, retaining all the fiber hypotheses. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y),
    f ≫ pY = pX →
    ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    1 < topologicalKrullDim Y →
    (∀ y : Y, ConnectedSpace (f.fiber y)) →
    (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
    (∀ y : Y, ¬ IsUniruled (f.fiberToSpecResidueField y)) →
    Flat f

theorem main : H1 → H2 → type_of% @OMA.S_mo_370312.main := by
  intro h1 h2 k _ _ X Y pX pY f hOver hX hY hsX hsY hpX hpY hf hc hs hn
  by_cases hd : topologicalKrullDim Y ≤ 1
  · exact h1 k X Y pX pY f hOver hX hY hsX hsY hpX hpY hf hd
  · exact h2 k X Y pX pY f hOver hX hY hsX hsY hpX hpY hf (lt_of_not_ge hd) hc hs hn

end OMA.R_mo_370312_R1
