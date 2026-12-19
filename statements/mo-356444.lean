import Mathlib.Logic.Basic

/-!
# MathOverflow 356444: Conceptual Derived Functors via Kan Extensions and Comparison Theorems

Formalization of the conceptual, resolution-free and triangulation-free definition of
right derived functors as left Kan extensions along localization (Deligne, Dwyer–Kan,
Hinich, Cisinski, Riehl), together with the deformation-retract computation theorem and
comparison theorems for sheaf cohomology (without injective resolutions, triangulated
categories, or $\delta$-functors).

We formalize from first principles:
1. Categories (`Cat`), functors (`Functor`, `idFunctor`, `compFunctor`), natural
   transformations (`NatTrans`), invertibility (`Inv`), and natural isomorphisms (`NatIso`).
2. Localizations (`Localization C W`) of a category `C` at a class of weak equivalences `W`,
   characterized by the 2-categorical universal property (inverting `W`, descending
   `W`-inverting functors up to natural isomorphism, and lifting natural transformations
   uniquely along the localization functor).
3. Total right derived functors (`IsRightDerived L F RF α`) defined purely by the universal
   property of a left Kan extension of `F` along `L.loc`.
4. Right deformations (`RightDeformation C W F`), capturing any class `A` of `F`-acyclic
   objects (such as flabby, soft, fine, or Čech-acyclic sheaves) equipped with a functorial
   weak equivalence `r : Id ⇒ R` into `A`.

Main theorem (`main`):
1. **Existence & Computation via Acyclic Deformations**: Any functor `F : C → D` admitting
   a right deformation `(A, R, r)` has a total right derived functor `(RF, α)` along `L`,
   canonically naturally isomorphic on `L.loc` to `F ∘ R`.
2. **Uniqueness of Derived Functors**: Any two right derived functors `(RF₁, α₁)` and
   `(RF₂, α₂)` of `F` along `L` are canonically naturally isomorphic compatibly with `α₁, α₂`.
3. **Sheaf Cohomology Comparison Theorem**: For any `W`-inverting theory `H : Ho → D`
   equipped with `η : F ⇒ H ∘ L.loc` that is an isomorphism on all `F`-acyclic objects `A`,
   the unique comparison map `RF ⇒ H` is a natural isomorphism.
4. **Two-Resolution / Two-Acyclic-Class Comparison**: For any two right deformations
   `defm₁, defm₂` of `F`, their induced derived functors `RF₁` and `RF₂` are canonically
   naturally isomorphic, and `F ∘ defm₁.R ≅ F ∘ defm₂.R`.
-/

namespace OMA.S_mo_356444

/-- A category (using diagrammatic composition order `comp : Hom X Y → Hom Y Z → Hom X Z`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on `C`. -/
abbrev idFunctor (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors (diagrammatic order: `F` followed by `G`). -/
abbrev compFunctor {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors `F, G : C → D`. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- A two-sided inverse witness showing that a morphism `f` is an isomorphism. -/
structure Inv {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) where
  inv : C.Hom Y X
  hom_inv : C.comp f inv = C.id X
  inv_hom : C.comp inv f = C.id Y

/-- A natural isomorphism between parallel functors `F, G : C → D`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (G.obj X)

/-- A 2-categorical localization `L : C → Ho` of `C` at a class of weak equivalences `W`. -/
structure Localization (C : Cat) (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) where
  Ho : Cat
  loc : Functor C Ho
  inverts : ∀ {X Y : C.Obj} (w : C.Hom X Y), W w → Inv (loc.map w)
  descend : ∀ {D : Cat} (G : Functor C D),
    (∀ {X Y : C.Obj} (w : C.Hom X Y), W w → Inv (G.map w)) →
    Σ Gbar : Functor Ho D, NatIso (compFunctor loc Gbar) G
  liftNat : ∀ {D : Cat} {H₁ H₂ : Functor Ho D},
    NatTrans (compFunctor loc H₁) (compFunctor loc H₂) → NatTrans H₁ H₂
  liftNat_app : ∀ {D : Cat} {H₁ H₂ : Functor Ho D}
    (α : NatTrans (compFunctor loc H₁) (compFunctor loc H₂)) (X : C.Obj),
    (liftNat α).app (loc.obj X) = α.app X
  liftNat_unique : ∀ {D : Cat} {H₁ H₂ : Functor Ho D}
    (β₁ β₂ : NatTrans H₁ H₂),
    (∀ X : C.Obj, β₁.app (loc.obj X) = β₂.app (loc.obj X)) →
    ∀ Y : Ho.Obj, β₁.app Y = β₂.app Y

/-- Conceptual definition of a total right derived functor of `F : C → D` along a localization
    `L : C → Ho`: `(RF, α)` is a left Kan extension of `F` along `L.loc`. -/
def IsRightDerived {C D : Cat} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (L : Localization C W) (F : Functor C D)
    (RF : Functor L.Ho D) (α : NatTrans F (compFunctor L.loc RF)) : Prop :=
  ∀ (G : Functor L.Ho D) (β : NatTrans F (compFunctor L.loc G)),
    (∃ φ : NatTrans RF G, ∀ X : C.Obj, D.comp (α.app X) (φ.app (L.loc.obj X)) = β.app X) ∧
    (∀ φ₁ φ₂ : NatTrans RF G,
      (∀ X : C.Obj, D.comp (α.app X) (φ₁.app (L.loc.obj X)) = β.app X) →
      (∀ X : C.Obj, D.comp (α.app X) (φ₂.app (L.loc.obj X)) = β.app X) →
      ∀ Y : L.Ho.Obj, φ₁.app Y = φ₂.app Y)

/-- A right deformation of `F : C → D` with respect to weak equivalences `W`:
    a class `A` of `F`-acyclic objects on which `F` inverts `W`, together with a functorial
    weak equivalence `r : Id ⇒ R` landing in `A` such that `R` preserves `W`. -/
structure RightDeformation (C : Cat) (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    {D : Cat} (F : Functor C D) where
  A : C.Obj → Prop
  F_inverts_A : ∀ {X Y : C.Obj}, A X → A Y → ∀ (w : C.Hom X Y), W w → Inv (F.map w)
  R : Functor C C
  R_acyclic : ∀ X : C.Obj, A (R.obj X)
  R_preserves_W : ∀ {X Y : C.Obj} (w : C.Hom X Y), W w → W (R.map w)
  r : NatTrans (idFunctor C) R
  r_weak : ∀ X : C.Obj, W (r.app X)

/-- **Main Theorem (MathOverflow 356444)**:
    For any category `C` with weak equivalences `W`, any localization `L : C → Ho`, and any
    functor `F : C → D`:
    1. **Existence & Computation via Right Deformation**: If `F` admits a right deformation
       `defm`, then `F` has a total right derived functor `(RF, α)` along `L`, with
       `RF ∘ L.loc ≅ F ∘ defm.R`.
    2. **Canonical Uniqueness**: Any two total right derived functors `(RF₁, α₁)` and
       `(RF₂, α₂)` of `F` along `L` are naturally isomorphic compatibly with `α₁, α₂`.
    3. **Sheaf Cohomology Comparison Theorem**: If `F` admits a right deformation `defm`,
       `(RF, α)` is a right derived functor of `F`, and `H : Ho → D` is any `W`-inverting
       theory equipped with `η : F ⇒ H ∘ L.loc` whose components on `defm.A` are isomorphisms,
       then `RF ≅ H` compatibly with `α` and `η`.
    4. **Two-Acyclic-Class Comparison**: For any two right deformations `defm₁, defm₂` of `F`,
       their induced right derived functors are naturally isomorphic and `F ∘ defm₁.R ≅ F ∘ defm₂.R`. -/
theorem main :
    ∀ (C D : Cat) (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
      (L : Localization C W) (F : Functor C D),
      (∀ defm : RightDeformation C W F,
        ∃ (RF : Functor L.Ho D) (α : NatTrans F (compFunctor L.loc RF)),
          IsRightDerived L F RF α ∧
          Nonempty (NatIso (compFunctor L.loc RF) (compFunctor defm.R F))) ∧
      (∀ (RF₁ RF₂ : Functor L.Ho D)
         (α₁ : NatTrans F (compFunctor L.loc RF₁))
         (α₂ : NatTrans F (compFunctor L.loc RF₂)),
        IsRightDerived L F RF₁ α₁ →
        IsRightDerived L F RF₂ α₂ →
        ∃ e : NatIso RF₁ RF₂,
          ∀ X : C.Obj, D.comp (α₁.app X) (e.hom.app (L.loc.obj X)) = α₂.app X) ∧
      (∀ (defm : RightDeformation C W F)
         (RF : Functor L.Ho D) (α : NatTrans F (compFunctor L.loc RF))
         (H : Functor L.Ho D) (η : NatTrans F (compFunctor L.loc H)),
        IsRightDerived L F RF α →
        (∀ X : C.Obj, defm.A X → Inv (η.app X)) →
        ∃ e : NatIso RF H,
          ∀ X : C.Obj, D.comp (α.app X) (e.hom.app (L.loc.obj X)) = η.app X) ∧
      (∀ (defm₁ defm₂ : RightDeformation C W F),
        Nonempty (NatIso (compFunctor defm₁.R F) (compFunctor defm₂.R F))) := by
  sorry

end OMA.S_mo_356444
