import Mathlib

open CategoryTheory CategoryTheory.Limits SSet.modelCategoryQuillen

namespace OMA.S_mo_275138

abbrev Pt := Under (⊤_ SSet.{0})

-- Kan–Quillen weak equivalences factor as an anodyne map and a trivial fibration.
def Weak {X Y : Pt} (f : X ⟶ Y) : Prop :=
  ∃ (Z : Pt) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
    J.rlp.llp i.right ∧ I.rlp p.right

-- Projectively cofibrant diagrams compute homotopy colimits by ordinary colimits.
def Projective {D : Type} [SmallCategory D] (F : D ⥤ Pt) : Prop :=
  ∀ ⦃G H : D ⥤ Pt⦄ (p : G ⟶ H), (∀ d, I.rlp (p.app d).right) →
    HasLiftingProperty (initial.to F) p

-- The initial object of Pt is the one-point space.
def StronglyClosed (C : Set Pt) : Prop :=
  (∀ ⦃X Y : Pt⦄ (f : X ⟶ Y), Weak f → (X ∈ C ↔ Y ∈ C)) ∧
  (∀ (D : Type) [SmallCategory D] (F : D ⥤ Pt), Projective F →
    (∀ d, F.obj d ∈ C) → colimit F ∈ C) ∧
  (∀ ⦃E B : Pt⦄ (p : E ⟶ B), J.rlp p.right →
    B ∈ C → pullback p (initial.to B) ∈ C → E ∈ C)

def Below (X Y : Pt) : Prop :=
  ∀ C : Set Pt, StronglyClosed C → X ∈ C → Y ∈ C

-- Replace the target by a Kan complex and the map by a fibration.
def Fiber (f : Arrow Pt) (F : Pt) : Prop :=
  ∃ (E B : Pt) (i : f.left ⟶ E) (j : f.right ⟶ B) (p : E ⟶ B),
    Weak i ∧ Weak j ∧ i ≫ p = f.hom ≫ j ∧ J.rlp (terminal.from B).right ∧
    J.rlp p.right ∧ F = pullback p (initial.to B)

-- Model suspension by collapsing the base of a contractible cone.
def Suspends (f s : Arrow Pt) : Prop :=
  ∃ (A B : Pt) (i : f.left ⟶ A) (j : f.right ⟶ B) (u : A ⟶ B)
    (h : i ≫ u = f.hom ≫ j),
    Mono i.right ∧ Mono j.right ∧ Weak (terminal.from A) ∧ Weak (terminal.from B) ∧
    s = Arrow.mk (pushout.map i (terminal.from _) j (terminal.from _)
      u (𝟙 _) f.hom h (Subsingleton.elim _ _))

theorem main : ∀ (f g sf sg : Arrow Pt) (X Y SX SY : Pt),
    Suspends f sf → Suspends g sg →
    Fiber f X → Fiber g Y → Fiber sf SX → Fiber sg SY →
    Below X Y → Below SX SY := by sorry

end OMA.S_mo_275138
