import OMAStatements.S_mo_364739
import Mathlib
-- Credit: @pankajarm

namespace OMA.X364B

open CategoryTheory

section Br
variable {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : OMA.S_mo_364739.Bicategory Obj Hom1 Hom2)

theorem bL2 {X Y Z : Obj} (f : Hom1 X Y) {g h i : Hom1 Y Z} (et : Hom2 g h) (θ : Hom2 h i) :
    B.hcomp2 (B.vcomp θ et) (B.id2 f) = B.vcomp (B.hcomp2 θ (B.id2 f)) (B.hcomp2 et (B.id2 f)) := by
  rw [B.interchange, B.vcomp_id_left]

theorem bL6 {X Y Z : Obj} {f g h : Hom1 X Y} (et : Hom2 f g) (θ : Hom2 g h) (i : Hom1 Y Z) :
    B.hcomp2 (B.id2 i) (B.vcomp θ et) = B.vcomp (B.hcomp2 (B.id2 i) θ) (B.hcomp2 (B.id2 i) et) := by
  rw [B.interchange, B.vcomp_id_left]

theorem bL3 {X Y : Obj} {f g : Hom1 X Y} (et : Hom2 f g) :
    B.hcomp2 et (B.id2 (B.id1 X)) = B.vcomp (B.vcomp (B.rightUnitorInv g) et) (B.rightUnitor f) := by
  rw [B.vcomp_assoc, ← B.rightUnitor_nat, ← B.vcomp_assoc, B.rightUnitor_inv_left, B.vcomp_id_left]

theorem bL7 {X Y : Obj} {f g : Hom1 X Y} (et : Hom2 f g) :
    B.hcomp2 (B.id2 (B.id1 Y)) et = B.vcomp (B.vcomp (B.leftUnitorInv g) et) (B.leftUnitor f) := by
  rw [B.vcomp_assoc, ← B.leftUnitor_nat, ← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]

theorem bL4 {W X Y Z : Obj} (f : Hom1 W X) (g : Hom1 X Y) {h h' : Hom1 Y Z} (et : Hom2 h h') :
    B.hcomp2 et (B.id2 (B.hcomp g f)) =
      B.vcomp (B.vcomp (B.assoc h' g f) (B.hcomp2 (B.hcomp2 et (B.id2 g)) (B.id2 f)))
        (B.assocInv h g f) := by
  rw [B.assoc_nat, B.hcomp2_id, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]

theorem bL8 {W X Y Z : Obj} {f f' : Hom1 W X} (et : Hom2 f f') (g : Hom1 X Y) (h : Hom1 Y Z) :
    B.hcomp2 (B.id2 (B.hcomp h g)) et =
      B.vcomp (B.vcomp (B.assocInv h g f') (B.hcomp2 (B.id2 h) (B.hcomp2 (B.id2 g) et)))
        (B.assoc h g f) := by
  rw [B.vcomp_assoc, ← B.assoc_nat, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left,
    B.hcomp2_id]

theorem bL9 {W X Y Z : Obj} (f : Hom1 W X) {g g' : Hom1 X Y} (et : Hom2 g g') (h : Hom1 Y Z) :
    B.hcomp2 (B.id2 h) (B.hcomp2 et (B.id2 f)) =
      B.vcomp (B.vcomp (B.assoc h g' f) (B.hcomp2 (B.hcomp2 (B.id2 h) et) (B.id2 f)))
        (B.assocInv h g f) := by
  rw [B.assoc_nat, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]

theorem bL10 {X Y Z : Obj} {f g : Hom1 X Y} {h i : Hom1 Y Z} (et : Hom2 f g) (θ : Hom2 h i) :
    B.vcomp (B.hcomp2 (B.id2 i) et) (B.hcomp2 θ (B.id2 f)) =
      B.vcomp (B.hcomp2 θ (B.id2 g)) (B.hcomp2 (B.id2 h) et) := by
  rw [B.interchange, B.interchange, B.vcomp_id_left, B.vcomp_id_left, B.vcomp_id_right,
    B.vcomp_id_right]

theorem bL12 {X Y Z : Obj} (f : Hom1 X Y) (g : Hom1 Y Z) :
    B.vcomp (B.hcomp2 (B.rightUnitor g) (B.id2 f)) (B.assocInv g (B.id1 Y) f) =
      B.hcomp2 (B.id2 g) (B.leftUnitor f) := by
  rw [← B.triangle, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]

theorem whL_inv {X Y Z : Obj} (k : Hom1 Y Z) {a b : Hom1 X Y} (x : Hom2 a b) (y : Hom2 b a)
    (h : B.vcomp y x = B.id2 a) : B.vcomp (B.hcomp2 (B.id2 k) y) (B.hcomp2 (B.id2 k) x) = B.id2 _ := by
  rw [B.interchange, B.vcomp_id_left, h, B.hcomp2_id]

theorem whR_inv {X Y Z : Obj} (k : Hom1 X Y) {a b : Hom1 Y Z} (x : Hom2 a b) (y : Hom2 b a)
    (h : B.vcomp y x = B.id2 a) : B.vcomp (B.hcomp2 y (B.id2 k)) (B.hcomp2 x (B.id2 k)) = B.id2 _ := by
  rw [B.interchange, B.vcomp_id_left, h, B.hcomp2_id]

theorem canc {X Y : Obj} {a b c : Hom1 X Y} (x : Hom2 a b) (y : Hom2 b a) (z : Hom2 c a)
    (h : B.vcomp y x = B.id2 a) : B.vcomp y (B.vcomp x z) = z := by
  rw [← B.vcomp_assoc, h, B.vcomp_id_left]

theorem bL11 {V W X Y Z : Obj} (f : Hom1 V W) (g : Hom1 W X) (h : Hom1 X Y) (i : Hom1 Y Z) :
    B.vcomp (B.vcomp (B.hcomp2 (B.assocInv i h g) (B.id2 f)) (B.assocInv i (B.hcomp h g) f))
        (B.hcomp2 (B.id2 i) (B.assocInv h g f)) =
      B.vcomp (B.assocInv (B.hcomp i h) g f) (B.assocInv i h (B.hcomp g f)) := by
  have P := B.pentagon i h g f
  have e1 := whL_inv B i _ _ (B.assoc_inv_left h g f)
  have e1' := whL_inv B i _ _ (B.assoc_inv_right h g f)
  have e3 := whR_inv B f _ _ (B.assoc_inv_left i h g)
  have e3' := whR_inv B f _ _ (B.assoc_inv_right i h g)
  -- goal: A3' (A2' A1') = B2' B1'
  rw [B.vcomp_assoc]
  calc _ = B.vcomp (B.vcomp (B.hcomp2 (B.assocInv i h g) (B.id2 f))
          (B.vcomp (B.assocInv i (B.hcomp h g) f) (B.hcomp2 (B.id2 i) (B.assocInv h g f))))
        (B.vcomp (B.vcomp (B.hcomp2 (B.id2 i) (B.assoc h g f))
          (B.vcomp (B.assoc i (B.hcomp h g) f) (B.hcomp2 (B.assoc i h g) (B.id2 f))))
          (B.vcomp (B.assocInv (B.hcomp i h) g f) (B.assocInv i h (B.hcomp g f)))) := by
        rw [P, B.vcomp_assoc (B.assoc i h _) _ _, canc B _ _ _ (B.assoc_inv_right _ _ _),
          B.assoc_inv_right, B.vcomp_id_right]
    _ = _ := by
        simp only [B.vcomp_assoc]
        rw [canc B _ _ _ e1, canc B _ _ _ (B.assoc_inv_left _ _ _), canc B _ _ _ e3]
end Br

def Wr {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (_B : OMA.S_mo_364739.Bicategory Obj Hom1 Hom2) : Type := Obj

abbrev homCat {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : OMA.S_mo_364739.Bicategory Obj Hom1 Hom2) (X Y : Obj) : Category.{0, 0} (Hom1 X Y) :=
  { Hom := fun f g => Hom2 f g
    id := fun f => B.id2 f
    comp := fun α β => B.vcomp β α
    id_comp := fun α => B.vcomp_id_right α
    comp_id := fun α => B.vcomp_id_left α
    assoc := fun α β γ => (B.vcomp_assoc γ β α).symm }

instance wrBicat {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : OMA.S_mo_364739.Bicategory Obj Hom1 Hom2) : CategoryTheory.Bicategory (Wr B) where
  Hom X Y := Hom1 X Y
  id X := B.id1 X
  comp f g := B.hcomp g f
  homCategory X Y := homCat B X Y
  whiskerLeft f _ _ et := B.hcomp2 et (B.id2 f)
  whiskerRight et h := B.hcomp2 (B.id2 h) et
  associator f g h := @Iso.mk _ (homCat B _ _) _ _ (B.assocInv h g f) (B.assoc h g f)
      (B.assoc_inv_right h g f) (B.assoc_inv_left h g f)
  leftUnitor f := @Iso.mk _ (homCat B _ _) _ _ (B.rightUnitor f) (B.rightUnitorInv f)
      (B.rightUnitor_inv_left f) (B.rightUnitor_inv_right f)
  rightUnitor f := @Iso.mk _ (homCat B _ _) _ _ (B.leftUnitor f) (B.leftUnitorInv f)
      (B.leftUnitor_inv_left f) (B.leftUnitor_inv_right f)
  whiskerLeft_id f g := B.hcomp2_id g f
  whiskerLeft_comp f _ _ _ et θ := bL2 B f et θ
  id_whiskerLeft et := bL3 B et
  comp_whiskerLeft f g _ _ et := bL4 B f g et
  id_whiskerRight f g := B.hcomp2_id g f
  comp_whiskerRight et θ i := bL6 B et θ i
  whiskerRight_id et := bL7 B et
  whiskerRight_comp et g h := bL8 B et g h
  whisker_assoc f _ _ et h := bL9 B f et h
  whisker_exchange et θ := bL10 B et θ
  pentagon f g h i := bL11 B f g h i
  triangle f g := bL12 B f g


section MW
open CategoryTheory Bicategory
variable {C : Type} [CategoryTheory.Bicategory.{0, 0} C]

theorem zigL {X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ u} {ep : u ≫ f ⟶ 𝟙 Y}
    (hL : ((((λ_ f).inv ≫ et ▷ f) ≫ (α_ f u f).hom) ≫ f ◁ ep) ≫ (ρ_ f).hom = 𝟙 f) :
    et ▷ f ⊗≫ f ◁ ep = (λ_ f).hom ≫ (ρ_ f).inv := by
  calc et ▷ f ⊗≫ f ◁ ep = (λ_ f).hom ≫ (((((λ_ f).inv ≫ et ▷ f) ≫ (α_ f u f).hom) ≫ f ◁ ep) ≫ (ρ_ f).hom) ≫ (ρ_ f).inv := by
        bicategory
    _ = _ := by rw [hL]; simp

theorem rkl_fac_eq {A X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ u} {ep : u ≫ f ⟶ 𝟙 Y}
    (hL : et ▷ f ⊗≫ f ◁ ep = (λ_ f).hom ≫ (ρ_ f).inv) (g : A ⟶ Y) (h : A ⟶ X) (γ : h ≫ f ⟶ g) :
    ((ρ_ h).inv ≫ h ◁ et ≫ (α_ h f u).inv ≫ γ ▷ u) ▷ f ≫ ((α_ g u f).hom ≫ g ◁ ep ≫ (ρ_ g).hom) = γ := by
  calc _ = 𝟙 _ ⊗≫ h ◁ et ▷ f ⊗≫ (γ ▷ (u ≫ f) ≫ g ◁ ep) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ h ◁ et ▷ f ⊗≫ ((h ≫ f) ◁ ep ≫ γ ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ h ◁ (et ▷ f ⊗≫ f ◁ ep) ⊗≫ γ ⊗≫ 𝟙 _ := by bicategory
    _ = γ := by rw [hL]; bicategory

theorem zigR {X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ u} {ep : u ≫ f ⟶ 𝟙 Y}
    (hR : ((((ρ_ u).inv ≫ u ◁ et) ≫ (α_ u f u).inv) ≫ ep ▷ u) ≫ (λ_ u).hom = 𝟙 u) :
    u ◁ et ⊗≫ ep ▷ u = (ρ_ u).hom ≫ (λ_ u).inv := by
  calc u ◁ et ⊗≫ ep ▷ u = (ρ_ u).hom ≫ (((((ρ_ u).inv ≫ u ◁ et) ≫ (α_ u f u).inv) ≫ ep ▷ u) ≫
        (λ_ u).hom) ≫ (λ_ u).inv := by bicategory
    _ = _ := by rw [hR]; simp

theorem rkl_uniq {A X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ u} {ep : u ≫ f ⟶ 𝟙 Y}
    (hR : u ◁ et ⊗≫ ep ▷ u = (ρ_ u).hom ≫ (λ_ u).inv) (g : A ⟶ Y) (h : A ⟶ X) (β : h ⟶ g ≫ u) :
    (ρ_ h).inv ≫ h ◁ et ≫ (α_ h f u).inv ≫ (β ▷ f ≫ ((α_ g u f).hom ≫ g ◁ ep ≫ (ρ_ g).hom)) ▷ u = β := by
  calc _ = 𝟙 _ ⊗≫ (h ◁ et ≫ β ▷ (f ≫ u)) ⊗≫ g ◁ ep ▷ u ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (β ▷ 𝟙 X ≫ (g ≫ u) ◁ et) ⊗≫ g ◁ ep ▷ u ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = β ⊗≫ g ◁ (u ◁ et ⊗≫ ep ▷ u) ⊗≫ 𝟙 _ := by bicategory
    _ = β := by rw [hR]; bicategory

theorem rkl_abs_eps {Z A X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} (ep : u ≫ f ⟶ 𝟙 Y)
    (g : A ⟶ Y) (k : Z ⟶ A) :
    (α_ k (g ≫ u) f).hom ≫ k ◁ ((α_ g u f).hom ≫ g ◁ ep ≫ (ρ_ g).hom) =
      (α_ k g u).inv ▷ f ≫ ((α_ (k ≫ g) u f).hom ≫ (k ≫ g) ◁ ep ≫ (ρ_ (k ≫ g)).hom) := by
  bicategory

theorem lkl_fac_eq {A X Y : C} {f : X ⟶ Y} {fL : Y ⟶ X} {et : 𝟙 Y ⟶ fL ≫ f} {ep : f ≫ fL ⟶ 𝟙 X}
    (hR : f ◁ et ⊗≫ ep ▷ f = (ρ_ f).hom ≫ (λ_ f).inv) (g : A ⟶ Y) (h : A ⟶ X) (γ : g ⟶ h ≫ f) :
    ((ρ_ g).inv ≫ g ◁ et ≫ (α_ g fL f).inv) ≫ (γ ▷ fL ≫ (α_ h f fL).hom ≫ h ◁ ep ≫ (ρ_ h).hom) ▷ f = γ := by
  calc _ = 𝟙 _ ⊗≫ (g ◁ et ≫ γ ▷ (fL ≫ f)) ⊗≫ h ◁ ep ▷ f ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (γ ▷ 𝟙 Y ≫ (h ≫ f) ◁ et) ⊗≫ h ◁ ep ▷ f ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = γ ⊗≫ h ◁ (f ◁ et ⊗≫ ep ▷ f) ⊗≫ 𝟙 _ := by bicategory
    _ = γ := by rw [hR]; bicategory

theorem lkl_uniq {A X Y : C} {f : X ⟶ Y} {fL : Y ⟶ X} {et : 𝟙 Y ⟶ fL ≫ f} {ep : f ≫ fL ⟶ 𝟙 X}
    (hL : et ▷ fL ⊗≫ fL ◁ ep = (λ_ fL).hom ≫ (ρ_ fL).inv) (g : A ⟶ Y) (h : A ⟶ X) (β : g ≫ fL ⟶ h) :
    (((ρ_ g).inv ≫ g ◁ et ≫ (α_ g fL f).inv) ≫ β ▷ f) ▷ fL ≫ (α_ h f fL).hom ≫ h ◁ ep ≫ (ρ_ h).hom = β := by
  calc _ = 𝟙 _ ⊗≫ g ◁ et ▷ fL ⊗≫ (β ▷ (f ≫ fL) ≫ h ◁ ep) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ et ▷ fL ⊗≫ ((g ≫ fL) ◁ ep ≫ β ▷ 𝟙 X) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ◁ (et ▷ fL ⊗≫ fL ◁ ep) ⊗≫ β := by bicategory
    _ = β := by rw [hL]; bicategory

theorem rke_fac_eq {A X Y : C} {f : X ⟶ Y} {fL : Y ⟶ X} {et : 𝟙 Y ⟶ fL ≫ f} {ep : f ≫ fL ⟶ 𝟙 X}
    (hR : f ◁ et ⊗≫ ep ▷ f = (ρ_ f).hom ≫ (λ_ f).inv) (g : X ⟶ A) (h : Y ⟶ A) (γ : f ≫ h ⟶ g) :
    f ◁ ((λ_ h).inv ≫ et ▷ h ≫ (α_ fL f h).hom ≫ fL ◁ γ) ≫ ((α_ f fL g).inv ≫ ep ▷ g ≫ (λ_ g).hom) = γ := by
  calc _ = 𝟙 _ ⊗≫ f ◁ et ▷ h ⊗≫ ((f ≫ fL) ◁ γ ≫ ep ▷ g) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ et ▷ h ⊗≫ (ep ▷ (f ≫ h) ≫ 𝟙 X ◁ γ) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (f ◁ et ⊗≫ ep ▷ f) ▷ h ⊗≫ γ := by bicategory
    _ = γ := by rw [hR]; bicategory

theorem rke_uniq {A X Y : C} {f : X ⟶ Y} {fL : Y ⟶ X} {et : 𝟙 Y ⟶ fL ≫ f} {ep : f ≫ fL ⟶ 𝟙 X}
    (hL : et ▷ fL ⊗≫ fL ◁ ep = (λ_ fL).hom ≫ (ρ_ fL).inv) (g : X ⟶ A) (h : Y ⟶ A) (β : h ⟶ fL ≫ g) :
    (λ_ h).inv ≫ et ▷ h ≫ (α_ fL f h).hom ≫ fL ◁ (f ◁ β ≫ ((α_ f fL g).inv ≫ ep ▷ g ≫ (λ_ g).hom)) = β := by
  calc _ = 𝟙 _ ⊗≫ (et ▷ h ≫ (fL ≫ f) ◁ β) ⊗≫ fL ◁ ep ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Y ◁ β ≫ et ▷ (fL ≫ g)) ⊗≫ fL ◁ ep ▷ g ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = β ⊗≫ (et ▷ fL ⊗≫ fL ◁ ep) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = β := by rw [hL]; bicategory

theorem lke_fac_eq {A X Y : C} {f : X ⟶ Y} {fR : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ fR} {ep : fR ≫ f ⟶ 𝟙 Y}
    (hL : et ▷ f ⊗≫ f ◁ ep = (λ_ f).hom ≫ (ρ_ f).inv) (g : X ⟶ A) (h : Y ⟶ A) (γ : g ⟶ f ≫ h) :
    ((λ_ g).inv ≫ et ▷ g ≫ (α_ f fR g).hom) ≫ f ◁ (fR ◁ γ ≫ (α_ fR f h).inv ≫ ep ▷ h ≫ (λ_ h).hom) = γ := by
  calc _ = 𝟙 _ ⊗≫ (et ▷ g ≫ (f ≫ fR) ◁ γ) ⊗≫ f ◁ ep ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ◁ γ ≫ et ▷ (f ≫ h)) ⊗≫ f ◁ ep ▷ h ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = γ ⊗≫ (et ▷ f ⊗≫ f ◁ ep) ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = γ := by rw [hL]; bicategory

theorem lke_uniq {A X Y : C} {f : X ⟶ Y} {fR : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ fR} {ep : fR ≫ f ⟶ 𝟙 Y}
    (hR : fR ◁ et ⊗≫ ep ▷ fR = (ρ_ fR).hom ≫ (λ_ fR).inv) (g : X ⟶ A) (h : Y ⟶ A) (β : fR ≫ g ⟶ h) :
    fR ◁ (((λ_ g).inv ≫ et ▷ g ≫ (α_ f fR g).hom) ≫ f ◁ β) ≫ (α_ fR f h).inv ≫ ep ▷ h ≫ (λ_ h).hom = β := by
  calc _ = 𝟙 _ ⊗≫ fR ◁ et ▷ g ⊗≫ ((fR ≫ f) ◁ β ≫ ep ▷ h) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ fR ◁ et ▷ g ⊗≫ (ep ▷ (fR ≫ g) ≫ 𝟙 Y ◁ β) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (fR ◁ et ⊗≫ ep ▷ fR) ▷ g ⊗≫ β := by bicategory
    _ = β := by rw [hR]; bicategory

theorem street_tri {X Y : C} {f : X ⟶ Y} {r : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ r} {ep : r ≫ f ⟶ 𝟙 Y}
    (hL : et ▷ f ⊗≫ f ◁ ep = (λ_ f).hom ≫ (ρ_ f).inv) :
    (((((ρ_ r).inv ≫ r ◁ et) ≫ (α_ r f r).inv) ≫ ep ▷ r) ≫ (λ_ r).hom) ▷ f ≫ ep = ep := by
  calc _ = 𝟙 _ ⊗≫ r ◁ et ▷ f ⊗≫ (ep ▷ (r ≫ f) ≫ 𝟙 Y ◁ ep) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r ◁ et ▷ f ⊗≫ ((r ≫ f) ◁ ep ≫ ep ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ r ◁ (et ▷ f ⊗≫ f ◁ ep) ⊗≫ ep ⊗≫ 𝟙 _ := by bicategory
    _ = ep := by rw [hL]; bicategory

theorem rkl_abs_fac_eq {Z A X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ u} {ep : u ≫ f ⟶ 𝟙 Y}
    (hL : et ▷ f ⊗≫ f ◁ ep = (λ_ f).hom ≫ (ρ_ f).inv) (g : A ⟶ Y) (k : Z ⟶ A) (h : Z ⟶ X)
    (γ : h ≫ f ⟶ k ≫ g) :
    (((ρ_ h).inv ≫ h ◁ et ≫ (α_ h f u).inv ≫ γ ▷ u) ≫ (α_ k g u).hom) ▷ f ≫
      ((α_ k (g ≫ u) f).hom ≫ k ◁ ((α_ g u f).hom ≫ g ◁ ep ≫ (ρ_ g).hom)) = γ := by
  rw [rkl_abs_eps, comp_whiskerRight, Category.assoc, ← Category.assoc ((α_ k g u).hom ▷ f),
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  exact rkl_fac_eq hL (k ≫ g) h γ

theorem rkl_abs_uniq {Z A X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ u} {ep : u ≫ f ⟶ 𝟙 Y}
    (hR : u ◁ et ⊗≫ ep ▷ u = (ρ_ u).hom ≫ (λ_ u).inv) (g : A ⟶ Y) (k : Z ⟶ A) (h : Z ⟶ X)
    (β : h ⟶ k ≫ (g ≫ u)) :
    β = ((ρ_ h).inv ≫ h ◁ et ≫ (α_ h f u).inv ≫ (β ▷ f ≫
      ((α_ k (g ≫ u) f).hom ≫ k ◁ ((α_ g u f).hom ≫ g ◁ ep ≫ (ρ_ g).hom))) ▷ u) ≫ (α_ k g u).hom := by
  have H := rkl_uniq hR (k ≫ g) h (β ≫ (α_ k g u).inv)
  rw [rkl_abs_eps]
  have e : ∀ R : (k ≫ g ≫ u) ≫ f ⟶ k ≫ g, β ▷ f ≫ R = (β ≫ (α_ k g u).inv) ▷ f ≫ ((α_ k g u).hom ▷ f ≫ R) := by
    intro R; rw [comp_whiskerRight, Category.assoc, ← Category.assoc ((α_ k g u).inv ▷ f),
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [e, ← Category.assoc ((α_ k g u).hom ▷ f), ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, H]; simp

theorem street_left {X Y : C} {f : X ⟶ Y} {r : Y ⟶ X} {et : 𝟙 X ⟶ f ≫ r} {ep : r ≫ f ⟶ 𝟙 Y}
    (H : et ▷ f ≫ ((α_ f r f).hom ≫ f ◁ ep) = (λ_ f).hom ≫ (ρ_ f).inv) :
    ((((λ_ f).inv ≫ et ▷ f) ≫ (α_ f r f).hom) ≫ f ◁ ep) ≫ (ρ_ f).hom = 𝟙 f := by
  calc _ = (λ_ f).inv ≫ (et ▷ f ≫ ((α_ f r f).hom ≫ f ◁ ep)) ≫ (ρ_ f).hom := by
        simp only [Category.assoc]
    _ = 𝟙 f := by rw [H]; simp

def epsR {A X Y : C} (f : X ⟶ Y) (u : Y ⟶ X) (ep : u ≫ f ⟶ 𝟙 Y) (g : A ⟶ Y) :
    (g ≫ u) ≫ f ⟶ g := (α_ g u f).hom ≫ g ◁ ep ≫ (ρ_ g).hom
def facR {A X Y : C} (f : X ⟶ Y) (u : Y ⟶ X) (et : 𝟙 X ⟶ f ≫ u) (g : A ⟶ Y) (h : A ⟶ X)
    (γ : h ≫ f ⟶ g) : h ⟶ g ≫ u := (ρ_ h).inv ≫ h ◁ et ≫ (α_ h f u).inv ≫ γ ▷ u
def etaL {A X Y : C} (f : X ⟶ Y) (fL : Y ⟶ X) (et : 𝟙 Y ⟶ fL ≫ f) (g : A ⟶ Y) :
    g ⟶ (g ≫ fL) ≫ f := (ρ_ g).inv ≫ g ◁ et ≫ (α_ g fL f).inv
def facL {A X Y : C} (f : X ⟶ Y) (fL : Y ⟶ X) (ep : f ≫ fL ⟶ 𝟙 X) (g : A ⟶ Y) (h : A ⟶ X)
    (γ : g ⟶ h ≫ f) : g ≫ fL ⟶ h := γ ▷ fL ≫ (α_ h f fL).hom ≫ h ◁ ep ≫ (ρ_ h).hom
def epsE {A X Y : C} (f : X ⟶ Y) (fL : Y ⟶ X) (ep : f ≫ fL ⟶ 𝟙 X) (g : X ⟶ A) :
    f ≫ (fL ≫ g) ⟶ g := (α_ f fL g).inv ≫ ep ▷ g ≫ (λ_ g).hom
def facE {A X Y : C} (f : X ⟶ Y) (fL : Y ⟶ X) (et : 𝟙 Y ⟶ fL ≫ f) (g : X ⟶ A) (h : Y ⟶ A)
    (γ : f ≫ h ⟶ g) : h ⟶ fL ≫ g := (λ_ h).inv ≫ et ▷ h ≫ (α_ fL f h).hom ≫ fL ◁ γ
def etaE {A X Y : C} (f : X ⟶ Y) (fR : Y ⟶ X) (et : 𝟙 X ⟶ f ≫ fR) (g : X ⟶ A) :
    g ⟶ f ≫ (fR ≫ g) := (λ_ g).inv ≫ et ▷ g ≫ (α_ f fR g).hom
def facLE {A X Y : C} (f : X ⟶ Y) (fR : Y ⟶ X) (ep : fR ≫ f ⟶ 𝟙 Y) (g : X ⟶ A) (h : Y ⟶ A)
    (γ : g ⟶ f ≫ h) : fR ≫ g ⟶ h := fR ◁ γ ≫ (α_ fR f h).inv ≫ ep ▷ h ≫ (λ_ h).hom
def gam0 {X Y : C} (f : X ⟶ Y) : 𝟙 X ≫ f ⟶ f ≫ 𝟙 Y := (λ_ f).hom ≫ (ρ_ f).inv

end MW

section BW
open CategoryTheory CategoryTheory.Bicategory
variable {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : OMA.S_mo_364739.Bicategory Obj Hom1 Hom2)

def rklOf {A X Y : Obj} (f : Hom1 X Y) (u : Hom1 Y X) (adj : OMA.S_mo_364739.Adjunction B f u)
    (g : Hom1 A Y) : OMA.S_mo_364739.RightKanLifting B f g (B.hcomp u g) where
  eps := epsR (C := Wr B) (A := A) (X := X) (Y := Y) f u adj.counit g
  factor := fun {h} γ => facR (C := Wr B) (A := A) (X := X) (Y := Y) f u adj.unit g h γ
  fac_eq := fun {h} γ => rkl_fac_eq (C := Wr B) (zigL (C := Wr B) adj.triangle_left) g h γ
  fac_uniq := fun {h} γ β hβ => by
    subst hβ
    exact (rkl_uniq (C := Wr B) (zigR (C := Wr B) adj.triangle_right) g h β).symm

def rklAbs {Z A X Y : Obj} (f : Hom1 X Y) (u : Hom1 Y X) (adj : OMA.S_mo_364739.Adjunction B f u)
    (g : Hom1 A Y) (k : Hom1 Z A) :
    OMA.S_mo_364739.RightKanLifting B f (B.hcomp g k) (B.hcomp (B.hcomp u g) k) where
  eps := B.vcomp (B.hcomp2 (rklOf B f u adj g).eps (B.id2 k)) (B.assocInv f (B.hcomp u g) k)
  factor := fun {h} γ =>
    B.vcomp (B.assocInv u g k) (facR (C := Wr B) (A := Z) (X := X) (Y := Y) f u adj.unit
      (B.hcomp g k) h γ)
  fac_eq := fun {h} γ =>
    rkl_abs_fac_eq (C := Wr B) (zigL (C := Wr B) adj.triangle_left) g k h γ
  fac_uniq := fun {h} γ β hβ => by
    subst hβ
    exact rkl_abs_uniq (C := Wr B) (zigR (C := Wr B) adj.triangle_right) g k h β

def lklOf {A X Y : Obj} (f : Hom1 X Y) (fL : Hom1 Y X) (adj : OMA.S_mo_364739.Adjunction B fL f)
    (g : Hom1 A Y) : OMA.S_mo_364739.LeftKanLifting B f g (B.hcomp fL g) where
  eta := etaL (C := Wr B) (A := A) (X := X) (Y := Y) f fL adj.unit g
  factor := fun {h} γ => facL (C := Wr B) (A := A) (X := X) (Y := Y) f fL adj.counit g h γ
  fac_eq := fun {h} γ => lkl_fac_eq (C := Wr B) (zigR (C := Wr B) adj.triangle_right) g h γ
  fac_uniq := fun {h} γ β hβ => by
    subst hβ
    exact (lkl_uniq (C := Wr B) (zigL (C := Wr B) adj.triangle_left) g h β).symm

def rkeOf {A X Y : Obj} (f : Hom1 X Y) (fL : Hom1 Y X) (adj : OMA.S_mo_364739.Adjunction B fL f)
    (g : Hom1 X A) : OMA.S_mo_364739.RightKanExtension B f g (B.hcomp g fL) where
  eps := epsE (C := Wr B) (A := A) (X := X) (Y := Y) f fL adj.counit g
  factor := fun {h} γ => facE (C := Wr B) (A := A) (X := X) (Y := Y) f fL adj.unit g h γ
  fac_eq := fun {h} γ => rke_fac_eq (C := Wr B) (zigR (C := Wr B) adj.triangle_right) g h γ
  fac_uniq := fun {h} γ β hβ => by
    subst hβ
    exact (rke_uniq (C := Wr B) (zigL (C := Wr B) adj.triangle_left) g h β).symm

def lkeOf {A X Y : Obj} (f : Hom1 X Y) (fR : Hom1 Y X) (adj : OMA.S_mo_364739.Adjunction B f fR)
    (g : Hom1 X A) : OMA.S_mo_364739.LeftKanExtension B f g (B.hcomp g fR) where
  eta := etaE (C := Wr B) (A := A) (X := X) (Y := Y) f fR adj.unit g
  factor := fun {h} γ => facLE (C := Wr B) (A := A) (X := X) (Y := Y) f fR adj.counit g h γ
  fac_eq := fun {h} γ => lke_fac_eq (C := Wr B) (zigL (C := Wr B) adj.triangle_left) g h γ
  fac_uniq := fun {h} γ β hβ => by
    subst hβ
    exact (lke_uniq (C := Wr B) (zigR (C := Wr B) adj.triangle_right) g h β).symm

theorem part1a_core {A X Y : Obj} (f : Hom1 X Y) (fR : Hom1 Y X)
    (adj : OMA.S_mo_364739.Adjunction B f fR) (g : Hom1 A Y) :
    ∃ (rkl : OMA.S_mo_364739.RightKanLifting B f g (B.hcomp fR g)),
      OMA.S_mo_364739.IsAbsRightKanLifting B f g (B.hcomp fR g) rkl.eps :=
  ⟨rklOf B f fR adj g, fun k => ⟨rklAbs B f fR adj g k, rfl⟩⟩

theorem street {X Y : Obj} (f : Hom1 X Y) (r : Hom1 Y X)
    (rkl : OMA.S_mo_364739.RightKanLifting B f (B.id1 Y) r)
    (habs : OMA.S_mo_364739.IsAbsRightKanLifting B f (B.id1 Y) r rkl.eps) :
    Nonempty (OMA.S_mo_364739.Adjunction B f r) := by
  obtain ⟨rkl2, h2⟩ := habs f
  have F := rkl2.fac_eq (gam0 (C := Wr B) (X := X) (Y := Y) f)
  rw [h2] at F
  have tl := street_left (C := Wr B) F
  refine ⟨OMA.S_mo_364739.Adjunction.mk (rkl2.factor (gam0 (C := Wr B) (X := X) (Y := Y) f))
    rkl.eps tl ?_⟩
  have u1 := rkl.fac_uniq rkl.eps _ (street_tri (C := Wr B) (zigL (C := Wr B) tl))
  have u2 := rkl.fac_uniq rkl.eps (B.id2 r) (by rw [B.hcomp2_id, B.vcomp_id_right])
  exact u1.trans u2.symm

end BW

end OMA.X364B

open OMA.S_mo_364739

namespace OMA.X364

abbrev Mt (P Q : FMKernel) : Type := Matrix (Fin Q.rank) (Fin P.rank) Int

theorem fmh_pos {P Q : FMKernel} (h : P.shift = Q.shift) : FMHom2 P Q = Mt P Q := by
  unfold FMHom2; rw [if_pos h]; rfl

theorem fmh_neg {P Q : FMKernel} (h : ¬ P.shift = Q.shift) : FMHom2 P Q = PUnit := by
  unfold FMHom2; rw [if_neg h]

def toM {P Q : FMKernel} (x : FMHom2 P Q) : Mt P Q :=
  if h : P.shift = Q.shift then cast (fmh_pos h) x else 0

def ofM {P Q : FMKernel} (A : Mt P Q) : FMHom2 P Q :=
  if h : P.shift = Q.shift then cast (fmh_pos h).symm A
  else cast (fmh_neg h).symm PUnit.unit

theorem toM_ofM {P Q : FMKernel} (h : P.shift = Q.shift) (A : Mt P Q) : toM (ofM A) = A := by
  simp [toM, ofM, h]

theorem toM_inj {P Q : FMKernel} {x y : FMHom2 P Q} (hxy : toM x = toM y) : x = y := by
  by_cases h : P.shift = Q.shift
  · simp only [toM, h, dite_true] at hxy
    exact (cast_inj _).mp hxy
  · have : Subsingleton (FMHom2 P Q) := by
      unfold FMHom2; rw [if_neg h]; infer_instance
    exact Subsingleton.elim _ _

theorem toM_ne {P Q : FMKernel} (h : P.shift ≠ Q.shift) (x : FMHom2 P Q) : toM x = 0 := by
  simp [toM, h]

theorem finSumInt_eq : ∀ (n : Nat) (f : Fin n → Int), finSumInt n f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, finSumInt, finSumInt_eq n]
    rfl

theorem matMul_eq {a b c : Nat} (M : Fin c → Fin b → Int) (N : Fin b → Fin a → Int) :
    matMul M N = (Matrix.of M * Matrix.of N : Matrix (Fin c) (Fin a) Int) := by
  funext i k
  simp [matMul, finSumInt_eq, Matrix.mul_apply]

theorem toM_vcomp {P Q R : FMKernel} (β : FMHom2 Q R) (α : FMHom2 P Q) :
    toM (fmVcomp β α) = toM β * toM α := by
  by_cases hpq : P.shift = Q.shift
  · by_cases hqr : Q.shift = R.shift
    · have hpr : P.shift = R.shift := hpq.trans hqr
      simp only [toM, hpq, hqr, hpr, dite_true]
      unfold fmVcomp
      simp only [hpq, hqr, dite_true]
      simp only [eq_mpr_eq_cast, eq_mp_eq_cast, id, matMul_eq]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((cast_heq _ _).trans (heq_of_eq ?_))
      rfl
    · have hpr : P.shift ≠ R.shift := fun h => hqr (hpq.symm.trans h)
      rw [toM_ne hqr, toM_ne hpr, Matrix.zero_mul]
  · by_cases hpr : P.shift = R.shift
    · rw [toM_ne hpq, Matrix.mul_zero]
      simp only [toM, hpr, dite_true]
      unfold fmVcomp
      have hrq : ¬ R.shift = Q.shift := fun h => hpq (hpr.trans h)
      simp only [hpr, hrq, dite_true, dite_false]
      simp only [eq_mpr_eq_cast, eq_mp_eq_cast, id]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((cast_heq _ _).trans (heq_of_eq ?_))
      rfl
    · rw [toM_ne hpr]
      by_cases hqr : Q.shift = R.shift
      · rw [toM_ne hpq, Matrix.mul_zero]
      · rw [toM_ne hqr, Matrix.zero_mul]

theorem toM_id (P : FMKernel) : toM (fmId2 P) = 1 := by
  simp only [toM, dite_true]
  unfold fmId2
  simp only [eq_mpr_eq_cast, id]
  apply eq_of_heq
  refine (cast_heq _ _).trans ((cast_heq _ _).trans (heq_of_eq ?_))
  ext i j
  simp [Matrix.one_apply]


def kr {a b c d : Nat} (A : Matrix (Fin c) (Fin a) Int) (B : Matrix (Fin d) (Fin b) Int) :
    Matrix (Fin (c * d)) (Fin (a * b)) Int :=
  fun i j => A i.divNat j.divNat * B i.modNat j.modNat

def Dm (m n : Nat) : Matrix (Fin m) (Fin n) Int := fun i j => if i.val = j.val then 1 else 0

theorem sum_mul_index {m n : Nat} (F : Fin m → Fin n → Int) :
    ∑ k : Fin (m * n), F k.divNat k.modNat = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun k => by simp)

theorem divmod_eq_iff {m n : Nat} (i j : Fin (m * n)) :
    (i.divNat = j.divNat ∧ i.modNat = j.modNat) ↔ i = j := by
  constructor
  · intro h
    apply finProdFinEquiv.symm.injective
    simp [h.1, h.2]
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem kr_mul_kr {a b c d e f : Nat} (A2 : Matrix (Fin e) (Fin c) Int) (B2 : Matrix (Fin f) (Fin d) Int)
    (A1 : Matrix (Fin c) (Fin a) Int) (B1 : Matrix (Fin d) (Fin b) Int) :
    kr A2 B2 * kr A1 B1 = kr (A2 * A1) (B2 * B1) := by
  ext i j
  simp only [Matrix.mul_apply, kr]
  rw [sum_mul_index (fun x y => A2 i.divNat x * B2 i.modNat y * (A1 x j.divNat * B1 y j.modNat)),
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

theorem kr_zero_left {a b c d : Nat} (B : Matrix (Fin d) (Fin b) Int) :
    kr (0 : Matrix (Fin c) (Fin a) Int) B = 0 := by
  ext i j; simp [kr]

theorem kr_zero_right {a b c d : Nat} (A : Matrix (Fin c) (Fin a) Int) :
    kr A (0 : Matrix (Fin d) (Fin b) Int) = 0 := by
  ext i j; simp [kr]

theorem kr_one_one (c d : Nat) :
    kr (1 : Matrix (Fin c) (Fin c) Int) (1 : Matrix (Fin d) (Fin d) Int) = 1 := by
  ext i j
  simp only [kr, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    have h' := mt (divmod_eq_iff i j).mp h
    by_cases h1 : i.divNat = j.divNat
    · simp [h1, show ¬ i.modNat = j.modNat from fun h2 => h' ⟨h1, h2⟩]
    · simp [h1]

theorem Dm_eq_one (m : Nat) : Dm m m = 1 := by
  ext i j; simp [Dm, Matrix.one_apply, Fin.ext_iff]

theorem Dm_mul {m k n : Nat} (h : m = k) (M : Matrix (Fin k) (Fin n) Int) :
    Dm m k * M = M.submatrix (Fin.cast h) id := by
  subst h; rw [Dm_eq_one, Matrix.one_mul]; ext i j; simp

theorem mul_Dm {m k n : Nat} (h : n = k) (M : Matrix (Fin m) (Fin k) Int) :
    M * Dm k n = M.submatrix id (Fin.cast h) := by
  subst h; rw [Dm_eq_one, Matrix.mul_one]; ext i j; simp

theorem Dm_mul_Dm {m k n : Nat} (h1 : m = k) (h2 : k = n) : Dm m k * Dm k n = Dm m n := by
  subst h1 h2; rw [Dm_eq_one, Matrix.one_mul]

theorem kr_Dm_Dm {a b c d : Nat} (h1 : c = a) (h2 : d = b) : kr (Dm c a) (Dm d b) = Dm (c * d) (a * b) := by
  subst h1 h2; rw [Dm_eq_one, Dm_eq_one, kr_one_one, Dm_eq_one]

theorem kr_one_Dm {a b c : Nat} (h2 : c = b) : kr (1 : Matrix (Fin a) (Fin a) Int) (Dm c b) = Dm (a * c) (a * b) := by
  rw [← Dm_eq_one a, kr_Dm_Dm rfl h2]

theorem kr_Dm_one {a b c : Nat} (h2 : c = b) : kr (Dm c b) (1 : Matrix (Fin a) (Fin a) Int) = Dm (c * a) (b * a) := by
  rw [← Dm_eq_one a, kr_Dm_Dm h2 rfl]



def fh2 {Y : Int} {g1 g2 f1 f2 : FMKernel} (β : FMHom2 g1 g2) (α : FMHom2 f1 f2) :
    FMHom2 (fmHcomp Y g1 f1) (fmHcomp Y g2 f2) := ofM (kr (toM β) (toM α))

theorem toM_fh2 {Y : Int} {g1 g2 f1 f2 : FMKernel} (β : FMHom2 g1 g2) (α : FMHom2 f1 f2) :
    toM (fh2 (Y := Y) β α) = kr (toM β) (toM α) := by
  by_cases hc : (fmHcomp Y g1 f1).shift = (fmHcomp Y g2 f2).shift
  · exact toM_ofM hc _
  · rw [toM_ne hc]
    by_cases h1 : g1.shift = g2.shift
    · have h2 : f1.shift ≠ f2.shift := by
        intro h2; apply hc; simp only [fmHcomp]; omega
      rw [toM_ne h2, kr_zero_right]; rfl
    · rw [toM_ne h1, kr_zero_left]; rfl

def fas {X Y : Int} (h g f : FMKernel) :
    FMHom2 (fmHcomp X (fmHcomp Y h g) f) (fmHcomp Y h (fmHcomp X g f)) := ofM (Dm _ _)

def fasI {X Y : Int} (h g f : FMKernel) :
    FMHom2 (fmHcomp Y h (fmHcomp X g f)) (fmHcomp X (fmHcomp Y h g) f) := ofM (Dm _ _)

theorem toM_fas {X Y : Int} (h g f : FMKernel) : toM (fas (X := X) (Y := Y) h g f) = Dm _ _ :=
  toM_ofM (by simp only [fmHcomp]; omega) _

theorem toM_fasI {X Y : Int} (h g f : FMKernel) : toM (fasI (X := X) (Y := Y) h g f) = Dm _ _ :=
  toM_ofM (by simp only [fmHcomp]; omega) _

def flu {Y : Int} (f : FMKernel) : FMHom2 (fmHcomp Y (fmId1 Y) f) f := ofM (Dm _ _)
def fluI {Y : Int} (f : FMKernel) : FMHom2 f (fmHcomp Y (fmId1 Y) f) := ofM (Dm _ _)
def fru {X : Int} (f : FMKernel) : FMHom2 (fmHcomp X f (fmId1 X)) f := ofM (Dm _ _)
def fruI {X : Int} (f : FMKernel) : FMHom2 f (fmHcomp X f (fmId1 X)) := ofM (Dm _ _)

theorem toM_flu {Y : Int} (f : FMKernel) : toM (flu (Y := Y) f) = Dm _ _ :=
  toM_ofM (by simp only [fmHcomp, fmId1]; omega) _
theorem toM_fluI {Y : Int} (f : FMKernel) : toM (fluI (Y := Y) f) = Dm _ _ :=
  toM_ofM (by simp only [fmHcomp, fmId1]; omega) _
theorem toM_fru {X : Int} (f : FMKernel) : toM (fru (X := X) f) = Dm _ _ :=
  toM_ofM (by simp only [fmHcomp, fmId1]; omega) _
theorem toM_fruI {X : Int} (f : FMKernel) : toM (fruI (X := X) f) = Dm _ _ :=
  toM_ofM (by simp only [fmHcomp, fmId1]; omega) _

theorem ndd (x b c : Nat) : x / c / b = x / (b * c) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem ndm (x b c : Nat) : x / c % b = x % (b * c) / c := by
  rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
theorem nmm (x b c : Nat) : x % c = x % (b * c) % c := (Nat.mod_mul_left_mod x b c).symm

theorem kr_assoc {a1 b1 c1 a2 b2 c2 : Nat} (C : Matrix (Fin a2) (Fin a1) Int)
    (B : Matrix (Fin b2) (Fin b1) Int) (A : Matrix (Fin c2) (Fin c1) Int) :
    Dm (a2 * (b2 * c2)) ((a2 * b2) * c2) * kr (kr C B) A =
      kr C (kr B A) * Dm (a1 * (b1 * c1)) ((a1 * b1) * c1) := by
  rw [Dm_mul (Nat.mul_assoc _ _ _).symm, mul_Dm (Nat.mul_assoc _ _ _)]
  ext i j
  simp only [Matrix.submatrix_apply, kr, id]
  have e1 : (Fin.cast (Nat.mul_assoc a2 b2 c2).symm i).divNat.divNat = i.divNat :=
    Fin.ext (by simp [Fin.divNat, ndd])
  have e2 : j.divNat.divNat = (Fin.cast (Nat.mul_assoc a1 b1 c1) j).divNat :=
    Fin.ext (by simp [Fin.divNat, ndd])
  have e3 : (Fin.cast (Nat.mul_assoc a2 b2 c2).symm i).divNat.modNat = i.modNat.divNat :=
    Fin.ext (by simp [Fin.divNat, Fin.modNat, ndm])
  have e4 : j.divNat.modNat = (Fin.cast (Nat.mul_assoc a1 b1 c1) j).modNat.divNat :=
    Fin.ext (by simp [Fin.divNat, Fin.modNat, ndm])
  have e5 : (Fin.cast (Nat.mul_assoc a2 b2 c2).symm i).modNat = i.modNat.modNat :=
    Fin.ext (by simp [Fin.modNat])
  have e6 : j.modNat = (Fin.cast (Nat.mul_assoc a1 b1 c1) j).modNat.modNat :=
    Fin.ext (by simp [Fin.modNat])
  rw [e1, e2, e3, e4, e5, e6, mul_assoc]

theorem one11 (a b : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) Int) a b = 1 := by
  rw [Subsingleton.elim a b, Matrix.one_apply_eq]

theorem kr_lu {m n : Nat} (A : Matrix (Fin n) (Fin m) Int) :
    Dm n (1 * n) * kr (1 : Matrix (Fin 1) (Fin 1) Int) A = A * Dm m (1 * m) := by
  rw [Dm_mul (Nat.one_mul n).symm, mul_Dm (Nat.one_mul m)]
  ext i j
  simp only [Matrix.submatrix_apply, kr, id_eq]
  rw [one11, one_mul]
  have e1 : (Fin.cast (Nat.one_mul n).symm i).modNat = i :=
    Fin.ext (by simp [Fin.modNat]; exact Nat.mod_eq_of_lt i.isLt)
  have e2 : j.modNat = Fin.cast (Nat.one_mul m) j :=
    Fin.ext (by simp [Fin.modNat]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega))
  rw [e1, e2]

theorem kr_ru {m n : Nat} (A : Matrix (Fin n) (Fin m) Int) :
    Dm n (n * 1) * kr A (1 : Matrix (Fin 1) (Fin 1) Int) = A * Dm m (m * 1) := by
  rw [Dm_mul (Nat.mul_one n).symm, mul_Dm (Nat.mul_one m)]
  ext i j
  simp only [Matrix.submatrix_apply, kr, id_eq]
  rw [one11, mul_one]
  have e1 : (Fin.cast (Nat.mul_one n).symm i).divNat = i := Fin.ext (by simp [Fin.divNat])
  have e2 : j.divNat = Fin.cast (Nat.mul_one m) j := Fin.ext (by simp [Fin.divNat])
  rw [e1, e2]



theorem pent_mat (k h g f : Nat) :
    kr (1 : Matrix (Fin k) (Fin k) Int) (Dm (h * (g * f)) ((h * g) * f)) *
      (Dm (k * ((h * g) * f)) ((k * (h * g)) * f) *
        kr (Dm (k * (h * g)) ((k * h) * g)) (1 : Matrix (Fin f) (Fin f) Int)) =
    Dm (k * (h * (g * f))) ((k * h) * (g * f)) * Dm ((k * h) * (g * f)) (((k * h) * g) * f) := by
  rw [kr_one_Dm (Nat.mul_assoc _ _ _).symm, kr_Dm_one (Nat.mul_assoc _ _ _).symm, Dm_mul_Dm,
    Dm_mul_Dm, Dm_mul_Dm] <;> ring

theorem tri_mat (g f : Nat) :
    kr (1 : Matrix (Fin g) (Fin g) Int) (Dm f (1 * f)) * Dm (g * (1 * f)) ((g * 1) * f) =
      kr (Dm g (g * 1)) (1 : Matrix (Fin f) (Fin f) Int) := by
  rw [kr_one_Dm (Nat.one_mul f).symm, kr_Dm_one (Nat.mul_one g).symm, Dm_mul_Dm] <;> ring

def fmBicat : Bicategory Int (fun _ _ => FMKernel) (fun P Q => FMHom2 P Q) where
  id2 := fun P => fmId2 P
  vcomp := fun β α => fmVcomp β α
  vcomp_id_left := fun α => toM_inj (by rw [toM_vcomp, toM_id, Matrix.one_mul])
  vcomp_id_right := fun α => toM_inj (by rw [toM_vcomp, toM_id, Matrix.mul_one])
  vcomp_assoc := fun γ β α => toM_inj (by simp only [toM_vcomp, Matrix.mul_assoc])
  id1 := fun X => fmId1 X
  hcomp := fun {_ Y _} Q P => fmHcomp Y Q P
  hcomp2 := fun {_ Y _} _ _ _ _ β α => fh2 (Y := Y) β α
  hcomp2_id := fun g f => toM_inj (by
    show toM (fh2 (fmId2 g) (fmId2 f)) = toM (fmId2 _)
    rw [toM_fh2, toM_id, toM_id, toM_id]; exact kr_one_one _ _)
  interchange := fun β₂ β₁ α₂ α₁ => toM_inj (by
    show toM (fmVcomp (fh2 β₂ α₂) (fh2 β₁ α₁)) = toM (fh2 (fmVcomp β₂ β₁) (fmVcomp α₂ α₁))
    rw [toM_vcomp, toM_fh2, toM_fh2, toM_fh2, toM_vcomp, toM_vcomp]; exact kr_mul_kr _ _ _ _)
  assoc := fun {_ X Y _} h g f => fas (X := X) (Y := Y) h g f
  assocInv := fun {_ X Y _} h g f => fasI (X := X) (Y := Y) h g f
  assoc_inv_left := fun h g f => toM_inj (by
    show toM (fmVcomp (fasI h g f) (fas h g f)) = toM (fmId2 _)
    rw [toM_vcomp, toM_fas, toM_fasI, toM_id]
    exact (Dm_mul_Dm (Nat.mul_assoc _ _ _) (Nat.mul_assoc _ _ _).symm).trans (Dm_eq_one _))
  assoc_inv_right := fun h g f => toM_inj (by
    show toM (fmVcomp (fas h g f) (fasI h g f)) = toM (fmId2 _)
    rw [toM_vcomp, toM_fas, toM_fasI, toM_id]
    exact (Dm_mul_Dm (Nat.mul_assoc _ _ _).symm (Nat.mul_assoc _ _ _)).trans (Dm_eq_one _))
  assoc_nat := fun γ β α => toM_inj (by
    show toM (fmVcomp (fas _ _ _) (fh2 (fh2 γ β) α)) = toM (fmVcomp (fh2 γ (fh2 β α)) (fas _ _ _))
    rw [toM_vcomp, toM_vcomp, toM_fas, toM_fas, toM_fh2, toM_fh2, toM_fh2, toM_fh2]; exact kr_assoc _ _ _)
  leftUnitor := fun {_ Y} f => flu (Y := Y) f
  leftUnitorInv := fun {_ Y} f => fluI (Y := Y) f
  leftUnitor_inv_left := fun f => toM_inj (by
    show toM (fmVcomp (fluI f) (flu f)) = toM (fmId2 _)
    rw [toM_vcomp, toM_flu, toM_fluI, toM_id]
    exact (Dm_mul_Dm (Nat.one_mul _) (Nat.one_mul _).symm).trans (Dm_eq_one _))
  leftUnitor_inv_right := fun f => toM_inj (by
    show toM (fmVcomp (flu f) (fluI f)) = toM (fmId2 _)
    rw [toM_vcomp, toM_flu, toM_fluI, toM_id]
    exact (Dm_mul_Dm (Nat.one_mul _).symm (Nat.one_mul _)).trans (Dm_eq_one _))
  leftUnitor_nat := fun α => toM_inj (by
    show toM (fmVcomp (flu _) (fh2 (fmId2 (fmId1 _)) α)) = toM (fmVcomp α (flu _))
    rw [toM_vcomp, toM_vcomp, toM_flu, toM_flu, toM_fh2, toM_id]
    exact kr_lu _)
  rightUnitor := fun {X _} f => fru (X := X) f
  rightUnitorInv := fun {X _} f => fruI (X := X) f
  rightUnitor_inv_left := fun f => toM_inj (by
    show toM (fmVcomp (fruI f) (fru f)) = toM (fmId2 _)
    rw [toM_vcomp, toM_fru, toM_fruI, toM_id]
    exact (Dm_mul_Dm (Nat.mul_one _) (Nat.mul_one _).symm).trans (Dm_eq_one _))
  rightUnitor_inv_right := fun f => toM_inj (by
    show toM (fmVcomp (fru f) (fruI f)) = toM (fmId2 _)
    rw [toM_vcomp, toM_fru, toM_fruI, toM_id]
    exact (Dm_mul_Dm (Nat.mul_one _).symm (Nat.mul_one _)).trans (Dm_eq_one _))
  rightUnitor_nat := fun α => toM_inj (by
    show toM (fmVcomp (fru _) (fh2 α (fmId2 (fmId1 _)))) = toM (fmVcomp α (fru _))
    rw [toM_vcomp, toM_vcomp, toM_fru, toM_fru, toM_fh2, toM_id]
    exact kr_ru _)
  pentagon := fun k h g f => toM_inj (by
    show toM (fmVcomp (fh2 (fmId2 k) (fas h g f)) (fmVcomp (fas k _ f) (fh2 (fas k h g) (fmId2 f))))
      = toM (fmVcomp (fas k h _) (fas _ g f))
    rw [toM_vcomp, toM_vcomp, toM_vcomp, toM_fh2, toM_fh2, toM_fas, toM_fas, toM_fas, toM_fas,
      toM_fas, toM_id, toM_id]
    exact pent_mat _ _ _ _)
  triangle := fun g f => toM_inj (by
    show toM (fmVcomp (fh2 (fmId2 g) (flu f)) (fas g _ f)) = toM (fh2 (fru g) (fmId2 f))
    rw [toM_vcomp, toM_fh2, toM_fh2, toM_flu, toM_fas, toM_fru, toM_id, toM_id]
    exact tri_mat _ _)



theorem part6 : (Nonempty (RightKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) doubleMap (intOrderBicat.id1 PUnit.unit) floorDiv2) ∧
      Nonempty (LeftKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) doubleMap (intOrderBicat.id1 PUnit.unit) ceilDiv2) ∧
      floorDiv2.fn 1 ≠ ceilDiv2.fn 1 ∧
      (∀ (r : IntMono), RightKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) zeroMap (intOrderBicat.id1 PUnit.unit) r → False)) := by
  refine ⟨⟨{ eps := ⟨fun x => ?_⟩
             factor := fun γ => ⟨fun x => ?_⟩
             fac_eq := fun _ => rfl
             fac_uniq := fun _ _ _ => rfl }⟩,
    ⟨{ eta := ⟨fun x => ?_⟩
       factor := fun γ => ⟨fun x => ?_⟩
       fac_eq := fun _ => rfl
       fac_uniq := fun _ _ _ => rfl }⟩, ?_, ?_⟩
  · show 2 * (x / 2) ≤ x; omega
  · have := γ.down x
    change 2 * _ ≤ x at this
    show _ ≤ x / 2; omega
  · show x ≤ 2 * ((x + 1) / 2); omega
  · have := γ.down x
    change x ≤ 2 * _ at this
    show (x + 1) / 2 ≤ _; omega
  · show (1 : Int) / 2 ≠ (1 + 1) / 2; decide
  · intro r rkl
    have := rkl.eps.down (-1)
    change (0 : Int) ≤ -1 at this
    omega



section Abs
variable {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type} (B : Bicategory Obj Hom1 Hom2)

theorem whiskL_comp {X Y Z : Obj} (f : Hom1 Y Z) {a b c : Hom1 X Y} (β : Hom2 b c) (α : Hom2 a b) :
    B.hcomp2 (B.id2 f) (B.vcomp β α) = B.vcomp (B.hcomp2 (B.id2 f) β) (B.hcomp2 (B.id2 f) α) := by
  rw [B.interchange, B.vcomp_id_left]

theorem part1b {A X Y : Obj} (f : Hom1 X Y) (g : Hom1 A Y)
      (r₁ r₂ : Hom1 A X) (K₁ : RightKanLifting B f g r₁) (K₂ : RightKanLifting B f g r₂) :
      ∃ (iso : Iso2 B r₁ r₂),
        B.vcomp K₂.eps (B.hcomp2 (B.id2 f) iso.hom) = K₁.eps ∧
        ∀ (φ : Hom2 r₁ r₂), B.vcomp K₂.eps (B.hcomp2 (B.id2 f) φ) = K₁.eps → φ = iso.hom := by
  have e1 := K₂.fac_eq K₁.eps
  have e2 := K₁.fac_eq K₂.eps
  refine ⟨{ hom := K₂.factor K₁.eps, inv := K₁.factor K₂.eps, inv_hom := ?_, hom_inv := ?_ }, e1,
    fun φ hφ => K₂.fac_uniq _ φ hφ⟩
  · have u1 := K₁.fac_uniq K₁.eps (B.vcomp (K₁.factor K₂.eps) (K₂.factor K₁.eps))
      (by rw [whiskL_comp, ← B.vcomp_assoc, e2, e1])
    have u2 := K₁.fac_uniq K₁.eps (B.id2 r₁) (by rw [B.hcomp2_id, B.vcomp_id_right])
    rw [u1, u2]
  · have u1 := K₂.fac_uniq K₂.eps (B.vcomp (K₂.factor K₁.eps) (K₁.factor K₂.eps))
      (by rw [whiskL_comp, ← B.vcomp_assoc, e1, e2])
    have u2 := K₂.fac_uniq K₂.eps (B.id2 r₂) (by rw [B.hcomp2_id, B.vcomp_id_right])
    rw [u1, u2]

end Abs

end OMA.X364


namespace OMA.X364

theorem cdiv {a b c : Nat} (h : (a * b) * c = a * (b * c)) (k : Fin ((a * b) * c)) :
    ((Fin.cast h k).divNat : Fin a).val = k.divNat.divNat.val := by
  simp [Fin.divNat, ndd]

theorem cmd {a b c : Nat} (h : (a * b) * c = a * (b * c)) (k : Fin ((a * b) * c)) :
    ((Fin.cast h k).modNat.divNat : Fin b).val = k.divNat.modNat.val := by
  simp [Fin.divNat, Fin.modNat, ndm]

theorem cmm {a b c : Nat} (h : (a * b) * c = a * (b * c)) (k : Fin ((a * b) * c)) :
    ((Fin.cast h k).modNat.modNat : Fin c).val = k.modNat.val := by
  simp [Fin.modNat, ← nmm]

theorem sum3 {a b c : Nat} (G : Nat → Nat → Nat → Int) :
    ∑ k : Fin ((a * b) * c), G k.divNat.divNat.val k.divNat.modNat.val k.modNat.val =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, ∑ z ∈ Finset.range c, G x y z := by
  rw [sum_mul_index (fun x z => G x.divNat.val x.modNat.val z.val)]
  rw [sum_mul_index (fun x y => ∑ z : Fin c, G x.val y.val z.val)]
  rw [Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin b, ∑ z : Fin c, G x y.val z.val)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fin.sum_univ_eq_sum_range (fun y => ∑ z : Fin c, G x y z.val)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fin.sum_univ_eq_sum_range (fun z => G x y z)]

theorem cdiv' {a b c : Nat} (h : a * (b * c) = (a * b) * c) (x : Fin (a * (b * c))) :
    ((Fin.cast h x).divNat.divNat : Fin a).val = x.divNat.val := by
  have := cdiv h.symm (Fin.cast h x); simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  exact this.symm

theorem cmd' {a b c : Nat} (h : a * (b * c) = (a * b) * c) (x : Fin (a * (b * c))) :
    ((Fin.cast h x).divNat.modNat : Fin b).val = x.modNat.divNat.val := by
  have := cmd h.symm (Fin.cast h x); simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  exact this.symm

theorem cmm' {a b c : Nat} (h : a * (b * c) = (a * b) * c) (x : Fin (a * (b * c))) :
    ((Fin.cast h x).modNat : Fin c).val = x.modNat.modNat.val := by
  have := cmm h.symm (Fin.cast h x); simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  exact this.symm

theorem sum3' {a b c : Nat} (G : Nat → Nat → Nat → Int) :
    ∑ k : Fin (a * (b * c)), G k.divNat.val k.modNat.divNat.val k.modNat.modNat.val =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, ∑ z ∈ Finset.range c, G x y z := by
  rw [sum_mul_index (fun x w => G x.val w.divNat.val w.modNat.val)]
  rw [Fin.sum_univ_eq_sum_range (fun x => ∑ w : Fin (b * c), G x w.divNat.val w.modNat.val)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sum_mul_index (fun y z => G x y.val z.val)]
  rw [Fin.sum_univ_eq_sum_range (fun y => ∑ z : Fin c, G x y z.val)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fin.sum_univ_eq_sum_range (fun z => G x y z)]

theorem cm1 {r : Nat} (h : r = 1 * r) (i : Fin r) : ((Fin.cast h i).modNat).val = i.val := by
  simp [Fin.modNat]; exact Nat.mod_eq_of_lt i.isLt

theorem cd1 {r : Nat} (h : r = r * 1) (i : Fin r) : ((Fin.cast h i).divNat).val = i.val := by
  simp [Fin.divNat]

theorem mat_tl (r : Nat) :
    Dm r (1 * r) * ((kr (fun (_ : Fin 1) (k : Fin (r * (1 * r))) =>
        if k.divNat.val = k.modNat.val then (1 : Int) else 0) (1 : Matrix (Fin r) (Fin r) Int)) *
      (Dm ((r * (1 * r)) * r) (r * ((1 * r) * r)) *
        (kr (1 : Matrix (Fin r) (Fin r) Int) (fun (k : Fin ((1 * r) * r)) (_ : Fin 1) =>
          if k.divNat.val = k.modNat.val then (1 : Int) else 0) * Dm (r * 1) r))) = 1 := by
  rw [Dm_mul (by ring), mul_Dm (by ring), Dm_mul (Nat.mul_assoc _ _ _)]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, kr, id, Matrix.one_apply, Fin.ext_iff,
    cdiv, cmd, cmm, cm1, cd1]
  refine Eq.trans (sum3 (a := r) (b := 1 * r) (c := r) (fun x y z =>
    ((if x = y then (1 : Int) else 0) * if i.val = z then 1 else 0) *
      ((if x = j.val then 1 else 0) * if y = z then 1 else 0))) ?_
  simp [mul_ite, Finset.sum_ite_eq, Finset.mem_range]
  have hi : (i : Nat) < r := by have := i.isLt; simpa using this
  have hj : (j : Nat) < r := by have := j.isLt; simpa using this
  rw [Finset.sum_eq_single j.val (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_range.mpr hj) h)]
  rw [Finset.sum_eq_single i.val (fun b _ hb => by simp [Ne.symm hb])
    (fun h => absurd (Finset.mem_range.mpr hi) h)]
  simp [hi, eq_comm]

theorem mat_tr (r : Nat) :
    Dm (1 * r) ((1 * r) * 1) * ((kr (1 : Matrix (Fin (1 * r)) (Fin (1 * r)) Int)
        (fun (_ : Fin 1) (k : Fin (r * (1 * r))) => if k.divNat.val = k.modNat.val then (1 : Int) else 0)) *
      (Dm ((1 * r) * (r * (1 * r))) (((1 * r) * r) * (1 * r)) *
        (kr (fun (k : Fin ((1 * r) * r)) (_ : Fin 1) => if k.divNat.val = k.modNat.val then (1 : Int) else 0)
          (1 : Matrix (Fin (1 * r)) (Fin (1 * r)) Int) * Dm (1 * (1 * r)) (1 * r)))) = 1 := by
  rw [Dm_mul (by ring), mul_Dm (by ring), Dm_mul (Nat.mul_assoc _ _ _).symm]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, kr, id, Matrix.one_apply, Fin.ext_iff,
    cdiv', cmd', cmm', cm1, cd1]
  refine Eq.trans (sum3' (fun x y z =>
    ((if i.val = x then (1 : Int) else 0) * if y = z then 1 else 0) *
      ((if x = y then 1 else 0) * if z = j.val then 1 else 0))) ?_
  simp [mul_ite, Finset.sum_ite_eq, Finset.mem_range]
  have hj : (j : Nat) < r := by have := j.isLt; simpa using this
  try simp only [hj, if_true]
  rw [Finset.sum_eq_single j.val (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_range.mpr hj) h)]
  simp [hj, eq_comm]

theorem mat_ltl (r : Nat) :
    Dm (r * 1) (1 * (r * 1)) * ((kr (fun (_ : Fin 1) (k : Fin ((r * 1) * r)) =>
        if k.divNat.val = k.modNat.val then (1 : Int) else 0) (1 : Matrix (Fin (r * 1)) (Fin (r * 1)) Int)) *
      (Dm (((r * 1) * r) * (r * 1)) ((r * 1) * (r * (r * 1))) *
        (kr (1 : Matrix (Fin (r * 1)) (Fin (r * 1)) Int) (fun (k : Fin (r * (r * 1))) (_ : Fin 1) =>
          if k.divNat.val = k.modNat.val then (1 : Int) else 0) * Dm ((r * 1) * 1) (r * 1)))) = 1 := by
  rw [Dm_mul (by ring), mul_Dm (by ring), Dm_mul (Nat.mul_assoc _ _ _)]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, kr, id, Matrix.one_apply, Fin.ext_iff,
    cdiv, cmd, cmm, cm1, cd1]
  refine Eq.trans (sum3 (fun x y z =>
    ((if x = y then (1 : Int) else 0) * if i.val = z then 1 else 0) *
      ((if x = j.val then 1 else 0) * if y = z then 1 else 0))) ?_
  simp [mul_ite, Finset.sum_ite_eq, Finset.mem_range]
  have hi : (i : Nat) < r := by have := i.isLt; simpa using this
  have hj : (j : Nat) < r := by have := j.isLt; simpa using this
  rw [Finset.sum_eq_single j.val (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_range.mpr hj) h)]
  rw [Finset.sum_eq_single i.val (fun b _ hb => by simp [Ne.symm hb])
    (fun h => absurd (Finset.mem_range.mpr hi) h)]
  simp [hi, eq_comm]

theorem mat_ltr (r : Nat) :
    Dm r (r * 1) * ((kr (1 : Matrix (Fin r) (Fin r) Int)
        (fun (_ : Fin 1) (k : Fin ((r * 1) * r)) => if k.divNat.val = k.modNat.val then (1 : Int) else 0)) *
      (Dm (r * ((r * 1) * r)) ((r * (r * 1)) * r) *
        (kr (fun (k : Fin (r * (r * 1))) (_ : Fin 1) => if k.divNat.val = k.modNat.val then (1 : Int) else 0)
          (1 : Matrix (Fin r) (Fin r) Int) * Dm (1 * r) r))) = 1 := by
  rw [Dm_mul (by ring), mul_Dm (by ring), Dm_mul (Nat.mul_assoc _ _ _).symm]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, kr, id, Matrix.one_apply, Fin.ext_iff,
    cdiv', cmd', cmm', cm1, cd1]
  refine Eq.trans (sum3' (fun x y z =>
    ((if i.val = x then (1 : Int) else 0) * if y = z then 1 else 0) *
      ((if x = y then 1 else 0) * if z = j.val then 1 else 0))) ?_
  simp [mul_ite, Finset.sum_ite_eq, Finset.mem_range]
  have hj : (j : Nat) < r := by have := j.isLt; simpa using this
  try simp only [hj, if_true]
  rw [Finset.sum_eq_single j.val (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_range.mpr hj) h)]
  simp [hj, eq_comm]

def rUnit (Y Z : Int) (P : FMKernel) :
    FMHom2 (fmId1 Y) (fmHcomp Z (fmHcomp Y (fmSerre Y) (fmDual Y Z P)) P) :=
  ofM (fun (k : Fin ((1 * P.rank) * P.rank)) (_ : Fin 1) =>
    if k.divNat.val = k.modNat.val then (1 : Int) else 0)

def rCounit (Y Z : Int) (P : FMKernel) :
    FMHom2 (fmHcomp Y P (fmHcomp Y (fmSerre Y) (fmDual Y Z P))) (fmId1 Z) :=
  ofM (fun (_ : Fin 1) (k : Fin (P.rank * (1 * P.rank))) =>
    if k.divNat.val = k.modNat.val then (1 : Int) else 0)

def lUnit (Y Z : Int) (P : FMKernel) :
    FMHom2 (fmId1 Z) (fmHcomp Y P (fmHcomp Z (fmDual Y Z P) (fmSerre Z))) :=
  ofM (fun (k : Fin (P.rank * (P.rank * 1))) (_ : Fin 1) =>
    if k.divNat.val = k.modNat.val then (1 : Int) else 0)

def lCounit (Y Z : Int) (P : FMKernel) :
    FMHom2 (fmHcomp Z (fmHcomp Z (fmDual Y Z P) (fmSerre Z)) P) (fmId1 Y) :=
  ofM (fun (_ : Fin 1) (k : Fin ((P.rank * 1) * P.rank)) =>
    if k.divNat.val = k.modNat.val then (1 : Int) else 0)

theorem toM_rUnit (Y Z : Int) (P : FMKernel) : toM (rUnit Y Z P) =
    (fun (k : Fin ((1 * P.rank) * P.rank)) (_ : Fin 1) =>
      if k.divNat.val = k.modNat.val then (1 : Int) else 0) :=
  toM_ofM (by simp only [fmHcomp, fmId1, fmSerre, fmDual]; omega) _

theorem toM_rCounit (Y Z : Int) (P : FMKernel) : toM (rCounit Y Z P) =
    (fun (_ : Fin 1) (k : Fin (P.rank * (1 * P.rank))) =>
      if k.divNat.val = k.modNat.val then (1 : Int) else 0) :=
  toM_ofM (by simp only [fmHcomp, fmId1, fmSerre, fmDual]; omega) _

theorem toM_lUnit (Y Z : Int) (P : FMKernel) : toM (lUnit Y Z P) =
    (fun (k : Fin (P.rank * (P.rank * 1))) (_ : Fin 1) =>
      if k.divNat.val = k.modNat.val then (1 : Int) else 0) :=
  toM_ofM (by simp only [fmHcomp, fmId1, fmSerre, fmDual]; omega) _

theorem toM_lCounit (Y Z : Int) (P : FMKernel) : toM (lCounit Y Z P) =
    (fun (_ : Fin 1) (k : Fin ((P.rank * 1) * P.rank)) =>
      if k.divNat.val = k.modNat.val then (1 : Int) else 0) :=
  toM_ofM (by simp only [fmHcomp, fmId1, fmSerre, fmDual]; omega) _

def rAdj (Y Z : Int) (P : FMKernel) :
    Adjunction fmBicat (X := Y) (Y := Z) P
      (fmBicat.hcomp (X := Z) (Y := Y) (Z := Y) (fmSerre Y) (fmDual Y Z P)) where
  unit := rUnit Y Z P
  counit := rCounit Y Z P
  triangle_left := toM_inj (by
    show toM (fmVcomp (flu P) (fmVcomp (fh2 (rCounit Y Z P) (fmId2 P))
      (fmVcomp (fasI P _ P) (fmVcomp (fh2 (fmId2 P) (rUnit Y Z P)) (fruI P))))) = toM (fmId2 P)
    rw [toM_vcomp, toM_vcomp, toM_vcomp, toM_vcomp, toM_flu, toM_fh2, toM_fh2, toM_fasI, toM_fruI,
      toM_id, toM_rUnit, toM_rCounit]
    exact mat_tl P.rank)
  triangle_right := toM_inj (by
    show toM (fmVcomp (fru _) (fmVcomp (fh2 (fmId2 _) (rCounit Y Z P))
      (fmVcomp (fas _ P _) (fmVcomp (fh2 (rUnit Y Z P) (fmId2 _)) (fluI _))))) = toM (fmId2 _)
    rw [toM_vcomp, toM_vcomp, toM_vcomp, toM_vcomp, toM_fru, toM_fh2, toM_fh2, toM_fas, toM_fluI,
      toM_id, toM_rUnit, toM_rCounit]
    exact mat_tr P.rank)

def lAdj (Y Z : Int) (P : FMKernel) :
    Adjunction fmBicat (X := Z) (Y := Y)
      (fmBicat.hcomp (X := Z) (Y := Z) (Z := Y) (fmDual Y Z P) (fmSerre Z)) P where
  unit := lUnit Y Z P
  counit := lCounit Y Z P
  triangle_left := toM_inj (by
    show toM (fmVcomp (flu _) (fmVcomp (fh2 (lCounit Y Z P) (fmId2 _))
      (fmVcomp (fasI _ P _) (fmVcomp (fh2 (fmId2 _) (lUnit Y Z P)) (fruI _))))) = toM (fmId2 _)
    rw [toM_vcomp, toM_vcomp, toM_vcomp, toM_vcomp, toM_flu, toM_fh2, toM_fh2, toM_fasI, toM_fruI,
      toM_id, toM_lUnit, toM_lCounit]
    exact mat_ltl P.rank)
  triangle_right := toM_inj (by
    show toM (fmVcomp (fru P) (fmVcomp (fh2 (fmId2 P) (lCounit Y Z P))
      (fmVcomp (fas P _ P) (fmVcomp (fh2 (lUnit Y Z P) (fmId2 P)) (fluI P))))) = toM (fmId2 P)
    rw [toM_vcomp, toM_vcomp, toM_vcomp, toM_vcomp, toM_fru, toM_fh2, toM_fh2, toM_fas, toM_fluI,
      toM_id, toM_lUnit, toM_lCounit]
    exact mat_ltr P.rank)

def fmSerreBicat : SerreBicategory Int (fun _ _ => FMKernel) (fun P Q => FMHom2 P Q) where
  toBicategory := fmBicat
  serre := fun X => fmSerre X
  dual := fun {Y Z} P => fmDual Y Z P
  rightAdj := fun {Y Z} P => rAdj Y Z P
  leftAdj := fun {Y Z} P => lAdj Y Z P

theorem part5 : (∃ (S : SerreBicategory Int (fun _ _ => FMKernel) (fun P Q => FMHom2 P Q)),
      (∀ (X Y : Int) (P : FMKernel), S.toBicategory.id2 (X := X) (Y := Y) P = fmId2 P) ∧
      (∀ (X Y : Int) (P Q R : FMKernel) (β : FMHom2 Q R) (α : FMHom2 P Q),
        S.toBicategory.vcomp (X := X) (Y := Y) β α = fmVcomp β α) ∧
      (∀ (dX : Int), S.toBicategory.id1 dX = fmId1 dX) ∧
      (∀ (dX dY dZ : Int) (Q P : FMKernel),
        S.toBicategory.hcomp (X := dX) (Y := dY) (Z := dZ) Q P = fmHcomp dY Q P) ∧
      (∀ (dX : Int), S.serre dX = fmSerre dX) ∧
      (∀ (dY dZ : Int) (P : FMKernel), S.dual (X := dY) (Y := dZ) P = fmDual dY dZ P) ∧
      (∃ (α β : FMHom2 ⟨2, 1⟩ ⟨2, 1⟩), α ≠ β)) := by
  refine ⟨fmSerreBicat, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, ⟨ofM 0, ofM 1, fun h => ?_⟩⟩
  have h2 := congrArg toM h
  rw [toM_ofM rfl, toM_ofM rfl] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp at h3

end OMA.X364

theorem OMA.solution : type_of% @OMA.S_mo_364739.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, OMA.X364.part6⟩
  · intro Obj Hom1 Hom2 B A X Y f fR adj g
    exact OMA.X364B.part1a_core B f fR adj g
  · intro Obj Hom1 Hom2 B A X Y f g r₁ r₂ K₁ K₂
    exact OMA.X364.part1b B f g r₁ r₂ K₁ K₂
  · intro Obj Hom1 Hom2 B A X Y f fL adj
    exact ⟨fun g => ⟨OMA.X364B.lklOf B f fL adj g⟩, fun g => ⟨OMA.X364B.rkeOf B f fL adj g⟩⟩
  · intro Obj Hom1 Hom2 B A X Y f fR adj g
    exact ⟨OMA.X364B.lkeOf B f fR adj g⟩
  · intro Obj Hom1 Hom2 B X Y f
    constructor
    · rintro ⟨fR, ⟨adj⟩⟩
      exact ⟨_, OMA.X364B.part1a_core B f fR adj (B.id1 Y)⟩
    · rintro ⟨r, rkl, habs⟩
      exact ⟨r, OMA.X364B.street B f r rkl habs⟩
  · intro Obj Hom1 Hom2 S X Y Z P Q
    exact ⟨OMA.X364B.part1a_core S.toBicategory P _ (S.rightAdj P) Q,
      ⟨OMA.X364B.lklOf S.toBicategory P _ (S.leftAdj P) Q⟩⟩
  · exact OMA.X364.part5
