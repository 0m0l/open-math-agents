/-
MathOverflow #401438: Smash products of pointed groupoids.
Source: https://mathoverflow.net/questions/401438/smash-products-of-pointed-groupoids

We formalize four complementary constructive results answering MathOverflow #401438:
1. Collapse of lax, oplax, and strong pointed 1-morphisms between pointed groupoids:
   `LaxPointedHom G H ≃ OplaxPointedHom G H` and `LaxPointedHom G H ≃ StrongPointedHom G H`.
2. Closed smash-product adjunction and symmetry on `Grpd_*` (for the pushout smash
   product `G ∧ H = pt ⨿_{G ∨ H} (G × H)`):
   `BipointedFunctor G H K ≃ StrictPointedHom G (pointedHomGrpd H K)` and
   `BipointedFunctor G H K ≃ BipointedFunctor H G K`.
3. Concrete unit `S⁰ = pt ⨿ pt` (`s0Grpd`) universal property and representability:
   `BipointedFunctor s0Grpd G K ≃ StrictPointedHom G K`,
   `BipointedFunctor G s0Grpd K ≃ StrictPointedHom G K`, and
   `StrictPointedHom s0Grpd G ≃ G.Obj`.
4. Strictification `Grpd_*^strong → Grpd_*`: for any pointed groupoid `G` with
   decidable basepoint, every `F : StrongPointedHom G H` is naturally isomorphic
   to a strictly pointed functor `F' : StrictPointedHom G H`.
-/

import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_401438

/-- A small groupoid with objects and morphisms in `Type`. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b}, Hom a b → Hom b a
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d), comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {a b} (f : Hom a b), comp (inv f) f = id b
  comp_inv : ∀ {a b} (f : Hom a b), comp f (inv f) = id a

/-- A pointed groupoid `(G, pt)`. -/
structure PointedGrpd extends Grpd where
  pt : Obj

/-- Canonical identity morphism transported along equalities to a common object. -/
def Grpd.baseIso {G : Grpd} {a b p : G.Obj} (h₁ : a = p) (h₂ : b = p) : G.Hom a b := by
  cases h₁; cases h₂; exact G.id _

/-- A functor between groupoids. -/
structure GrpdFunctor (G H : Grpd) where
  obj : G.Obj → H.Obj
  map : ∀ {a b}, G.Hom a b → H.Hom (obj a) (obj b)
  map_id : ∀ a, map (G.id a) = H.id (obj a)
  map_comp : ∀ {a b c} (f : G.Hom a b) (g : G.Hom b c), map (G.comp f g) = H.comp (map f) (map g)

/-- A natural isomorphism between groupoid functors. -/
structure GrpdNatIso {G H : Grpd} (F F' : GrpdFunctor G H) where
  app : ∀ x, H.Hom (F.obj x) (F'.obj x)
  nat : ∀ {a b} (f : G.Hom a b), H.comp (F.map f) (app b) = H.comp (app a) (F'.map f)

/-- A strictly pointed functor `G → H` (`F(pt_G) = pt_H`). -/
structure StrictPointedHom (G H : PointedGrpd) extends GrpdFunctor G.toGrpd H.toGrpd where
  map_pt : obj G.pt = H.pt

/-- A lax pointed functor `G → H` (`pt_H → F(pt_G)`). -/
structure LaxPointedHom (G H : PointedGrpd) extends GrpdFunctor G.toGrpd H.toGrpd where
  ptHom : H.Hom H.pt (obj G.pt)

/-- An oplax pointed functor `G → H` (`F(pt_G) → pt_H`). -/
structure OplaxPointedHom (G H : PointedGrpd) extends GrpdFunctor G.toGrpd H.toGrpd where
  ptHom : H.Hom (obj G.pt) H.pt

/-- A strongly pointed functor `G → H` (`pt_H ≅ F(pt_G)`). -/
structure StrongPointedHom (G H : PointedGrpd) extends GrpdFunctor G.toGrpd H.toGrpd where
  ptHom : H.Hom H.pt (obj G.pt)
  ptInv : H.Hom (obj G.pt) H.pt
  pt_hom_inv : H.comp ptHom ptInv = H.id H.pt
  pt_inv_hom : H.comp ptInv ptHom = H.id (obj G.pt)

/-- A strictly pointed natural isomorphism between strictly pointed functors. -/
structure StrictPointedNatIso {G H : PointedGrpd} (F F' : StrictPointedHom G H) where
  app : ∀ x, H.Hom (F.obj x) (F'.obj x)
  nat : ∀ {a b} (f : G.Hom a b), H.comp (F.map f) (app b) = H.comp (app a) (F'.map f)
  app_pt : app G.pt = H.baseIso F.map_pt F'.map_pt

/-- Constant pointed functor at `H.pt`. -/
def constPointedHom (G H : PointedGrpd) : StrictPointedHom G H where
  obj _ := H.pt
  map _ := H.id H.pt
  map_id _ := rfl
  map_comp _ _ := (H.id_comp (H.id H.pt)).symm
  map_pt := rfl

/-- The pointed internal-hom groupoid `[G, H]_*` in `Grpd_*`. -/
def pointedHomGrpd (G H : PointedGrpd) : PointedGrpd where
  Obj := StrictPointedHom G H
  Hom F F' := StrictPointedNatIso F F'
  id F := { app := fun x => H.id (F.obj x), nat := fun f => by rw [H.comp_id, H.id_comp], app_pt := by have h : ∀ (x : H.Obj) (hx : x = H.pt), H.id x = H.baseIso hx hx := fun x hx => (by cases hx; rfl); exact h _ F.map_pt }
  comp {F₁ F₂ F₃} α β :=
    { app := fun x => H.comp (α.app x) (β.app x)
      nat := fun f => by rw [← H.assoc, α.nat, H.assoc, β.nat, ← H.assoc]
      app_pt := by
        rw [α.app_pt, β.app_pt]
        have hc : ∀ (x y z : H.Obj) (hx : x = H.pt) (hy : y = H.pt) (hz : z = H.pt),
            H.comp (H.baseIso hx hy) (H.baseIso hy hz) = H.baseIso hx hz :=
          fun x y z hx hy hz => by cases hx; cases hy; cases hz; exact H.id_comp (H.id H.pt)
        exact hc _ _ _ F₁.map_pt F₂.map_pt F₃.map_pt }
  inv {F₁ F₂} α :=
    { app := fun x => H.inv (α.app x)
      nat := fun f => by
        have h := α.nat f
        calc H.comp (F₂.map f) (H.inv (α.app _))
            = H.comp (H.comp (H.inv (α.app _)) (α.app _)) (H.comp (F₂.map f) (H.inv (α.app _))) := by rw [H.inv_comp, H.id_comp]
          _ = H.comp (H.inv (α.app _)) (H.comp (H.comp (α.app _) (F₂.map f)) (H.inv (α.app _))) := by rw [H.assoc, ← H.assoc (α.app _)]
          _ = H.comp (H.inv (α.app _)) (H.comp (H.comp (F₁.map f) (α.app _)) (H.inv (α.app _))) := by rw [← h]
          _ = H.comp (H.inv (α.app _)) (F₁.map f) := by rw [H.assoc, H.comp_inv, H.comp_id]
      app_pt := by
        rw [α.app_pt]
        have hi : ∀ (x y : H.Obj) (hx : x = H.pt) (hy : y = H.pt),
            H.inv (H.baseIso hx hy) = H.baseIso hy hx :=
          fun x y hx hy => by
            cases hx; cases hy
            have h0 := H.comp_inv (H.id H.pt); rw [H.id_comp] at h0; exact h0
        exact hi _ _ F₁.map_pt F₂.map_pt }
  id_comp α := by cases α; congr 1; funext x; exact H.id_comp _
  comp_id α := by cases α; congr 1; funext x; exact H.comp_id _
  assoc α β γ := by cases α; cases β; cases γ; congr 1; funext x; exact H.assoc _ _ _
  inv_comp α := by cases α; congr 1; funext x; exact H.inv_comp _
  comp_inv α := by cases α; congr 1; funext x; exact H.comp_inv _
  pt := constPointedHom G H

/-- A bipointed functor `G × H → K`, i.e., a functor out of `G ∧ H = pt ⨿_{G ∨ H} (G × H)`. -/
structure BipointedFunctor (G H K : PointedGrpd) where
  obj : G.Obj → H.Obj → K.Obj
  map : ∀ {a a' b b'}, G.Hom a a' → H.Hom b b' → K.Hom (obj a b) (obj a' b')
  map_id : ∀ a b, map (G.id a) (H.id b) = K.id (obj a b)
  map_comp : ∀ {a a' a'' b b' b''} (f : G.Hom a a') (f' : G.Hom a' a'') (g : H.Hom b b') (g' : H.Hom b' b''),
    map (G.comp f f') (H.comp g g') = K.comp (map f g) (map f' g')
  pt_left : ∀ b, obj G.pt b = K.pt
  pt_right : ∀ a, obj a H.pt = K.pt
  map_pt_left : ∀ {b b'} (g : H.Hom b b'), map (G.id G.pt) g = K.baseIso (pt_left b) (pt_left b')
  map_pt_right : ∀ {a a'} (f : G.Hom a a'), map f (H.id H.pt) = K.baseIso (pt_right a) (pt_right a')

/-- The 2-object discrete pointed groupoid `S⁰ = pt ⨿ pt` (`Bool` with basepoint `false`). -/
def s0Grpd : PointedGrpd where
  Obj := Bool
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl
  pt := false

/-- Main theorem for MathOverflow #401438. -/
theorem main :
    (∀ (G H : PointedGrpd),
      Nonempty (LaxPointedHom G H ≃ OplaxPointedHom G H) ∧
      Nonempty (LaxPointedHom G H ≃ StrongPointedHom G H)) ∧
    (∀ (G H K : PointedGrpd),
      Nonempty (BipointedFunctor G H K ≃ StrictPointedHom G (pointedHomGrpd H K)) ∧
      Nonempty (BipointedFunctor G H K ≃ BipointedFunctor H G K)) ∧
    (∀ (G K : PointedGrpd),
      Nonempty (BipointedFunctor s0Grpd G K ≃ StrictPointedHom G K) ∧
      Nonempty (BipointedFunctor G s0Grpd K ≃ StrictPointedHom G K) ∧
      Nonempty (StrictPointedHom s0Grpd G ≃ G.Obj)) ∧
    (∀ (G H : PointedGrpd), (∀ x : G.Obj, Decidable (x = G.pt)) →
      ∀ (F : StrongPointedHom G H),
        ∃ F' : StrictPointedHom G H, Nonempty (GrpdNatIso F.toGrpdFunctor F'.toGrpdFunctor)) := by
  sorry

end OMA.S_mo_401438
