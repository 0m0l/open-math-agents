import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_396019

/-!
# Coherence for Biadjunctions (MathOverflow 396019)

Given strict 2-categories `C`, `D` and strict 2-functors `F : C → D`, `G : D → C`, a
biadjunction `(F ⊣ G)` consists of pseudonatural transformations `η : Id_C ⇒ G ∘ F` and
`ε : F ∘ G ⇒ Id_D` together with invertible modifications `α : (εF) ∘ (Fη) ⇛ id_F` and
`β : (Gε) ∘ (ηG) ⇛ id_G` witnessing the triangle identities.

A biadjunction is *coherent* (Gurski) when `α` and `β` satisfy the two swallowtail
equations. We formalize:
1. Equivalence of the two swallowtail equations (half-coherence implies full coherence);
2. Gurski's Coherence Theorem for Biadjunctions: every biadjunction can be made coherent
   by uniquely replacing `β` while keeping `F, G, η, ε, α` unchanged;
3. Dual rectification: uniquely replacing `α` while keeping `F, G, η, ε, β` unchanged;
4. The induced hom-category 2-cell equivalences `D.Cell u u' ≃ C.Cell (G u ∘ η_X) (G u' ∘ η_X)`;
5. Non-degenerate concrete positive and negative witnesses in the delooping 2-category
   `B²(ℤ/2ℤ)` showing that incoherent biadjunctions exist, that rectification makes them
   coherent, and that non-trivial coherent biadjunctions exist.
-/

/-- A strict 2-category with 0-cells (`Obj`), 1-cells (`Hom`), and 2-cells (`Cell`). -/
structure StrictTwoCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  Cell : {A B : Obj} → Hom A B → Hom A B → Type
  id₂ : {A B : Obj} → (f : Hom A B) → Cell f f
  vcomp : {A B : Obj} → {f g h : Hom A B} → Cell f g → Cell g h → Cell f h
  id₂_vcomp : ∀ {A B : Obj} {f g : Hom A B} (α : Cell f g), vcomp (id₂ f) α = α
  vcomp_id₂ : ∀ {A B : Obj} {f g : Hom A B} (α : Cell f g), vcomp α (id₂ g) = α
  vcomp_assoc : ∀ {A B : Obj} {f g h k : Hom A B}
    (α : Cell f g) (β : Cell g h) (γ : Cell h k),
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  hcomp : {A B C : Obj} → {f₁ f₂ : Hom B C} → {g₁ g₂ : Hom A B} →
    Cell f₁ f₂ → Cell g₁ g₂ → Cell (comp f₁ g₁) (comp f₂ g₂)
  hcomp_id₂ : ∀ {A B C : Obj} (f : Hom B C) (g : Hom A B),
    hcomp (id₂ f) (id₂ g) = id₂ (comp f g)
  interchange : ∀ {A B C : Obj} {f₁ f₂ f₃ : Hom B C} {g₁ g₂ g₃ : Hom A B}
    (α₁ : Cell f₁ f₂) (α₂ : Cell f₂ f₃) (β₁ : Cell g₁ g₂) (β₂ : Cell g₂ g₃),
    hcomp (vcomp α₁ α₂) (vcomp β₁ β₂) = vcomp (hcomp α₁ β₁) (hcomp α₂ β₂)
  hcomp_id_left : ∀ {A B : Obj} {f g : Hom A B} (α : Cell f g),
    vcomp (hcomp (id₂ (id B)) α)
      (Eq.rec (motive := fun x _ => Cell (comp (id B) g) x) (id₂ (comp (id B) g)) (id_comp g)) =
      vcomp
        (Eq.rec (motive := fun x _ => Cell (comp (id B) f) x) (id₂ (comp (id B) f)) (id_comp f)) α
  hcomp_id_right : ∀ {A B : Obj} {f g : Hom A B} (α : Cell f g),
    vcomp (hcomp α (id₂ (id A)))
      (Eq.rec (motive := fun x _ => Cell (comp g (id A)) x) (id₂ (comp g (id A))) (comp_id g)) =
      vcomp
        (Eq.rec (motive := fun x _ => Cell (comp f (id A)) x) (id₂ (comp f (id A))) (comp_id f)) α
  hcomp_assoc : ∀ {A B C D : Obj} {h₁ h₂ : Hom C D} {g₁ g₂ : Hom B C} {f₁ f₂ : Hom A B}
    (γ : Cell h₁ h₂) (β : Cell g₁ g₂) (α : Cell f₁ f₂),
    vcomp (hcomp (hcomp γ β) α)
      (Eq.rec (motive := fun x _ => Cell (comp (comp h₂ g₂) f₂) x)
        (id₂ (comp (comp h₂ g₂) f₂)) (assoc h₂ g₂ f₂)) =
      vcomp
        (Eq.rec (motive := fun x _ => Cell (comp (comp h₁ g₁) f₁) x)
          (id₂ (comp (comp h₁ g₁) f₁)) (assoc h₁ g₁ f₁)) (hcomp γ (hcomp β α))

/-- Canonical 2-cell induced by a propositional equality of parallel 1-cells. -/
def StrictTwoCat.eqToCell (C : StrictTwoCat) {A B : C.Obj} {f g : C.Hom A B}
    (h : f = g) : C.Cell f g :=
  Eq.rec (motive := fun x _ => C.Cell f x) (C.id₂ f) h

/-- A strict 2-functor between strict 2-categories. -/
structure StrictTwoFunctor (C D : StrictTwoCat) where
  obj : C.Obj → D.Obj
  map1 : {A B : C.Obj} → C.Hom A B → D.Hom (obj A) (obj B)
  map1_id : ∀ A : C.Obj, map1 (C.id A) = D.id (obj A)
  map1_comp : ∀ {A B E : C.Obj} (g : C.Hom B E) (f : C.Hom A B),
    map1 (C.comp g f) = D.comp (map1 g) (map1 f)
  map2 : {A B : C.Obj} → {f g : C.Hom A B} → C.Cell f g → D.Cell (map1 f) (map1 g)
  map2_id₂ : ∀ {A B : C.Obj} (f : C.Hom A B), map2 (C.id₂ f) = D.id₂ (map1 f)
  map2_vcomp : ∀ {A B : C.Obj} {f g h : C.Hom A B} (α : C.Cell f g) (β : C.Cell g h),
    map2 (C.vcomp α β) = D.vcomp (map2 α) (map2 β)
  map2_hcomp : ∀ {A B E : C.Obj} {g₁ g₂ : C.Hom B E} {f₁ f₂ : C.Hom A B}
    (β : C.Cell g₁ g₂) (α : C.Cell f₁ f₂),
    D.vcomp (map2 (C.hcomp β α)) (D.eqToCell (map1_comp g₂ f₂)) =
      D.vcomp (D.eqToCell (map1_comp g₁ f₁)) (D.hcomp (map2 β) (map2 α))

/-- Identity strict 2-functor. -/
abbrev StrictTwoFunctor.id (C : StrictTwoCat) : StrictTwoFunctor C C where
  obj := fun X => X
  map1 := fun f => f
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun α => α
  map2_id₂ := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => by
    change C.vcomp (C.hcomp _ _) (C.id₂ _) = C.vcomp (C.id₂ _) (C.hcomp _ _)
    rw [C.vcomp_id₂, C.id₂_vcomp]

/-- Composition of strict 2-functors (`G.comp F` is `G ∘ F`). -/
abbrev StrictTwoFunctor.comp {C D E : StrictTwoCat}
    (G : StrictTwoFunctor D E) (F : StrictTwoFunctor C D) : StrictTwoFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map1 := fun f => G.map1 (F.map1 f)
  map1_id := fun A => by rw [F.map1_id, G.map1_id]
  map1_comp := fun g f => by rw [F.map1_comp, G.map1_comp]
  map2 := fun α => G.map2 (F.map2 α)
  map2_id₂ := fun f => by rw [F.map2_id₂, G.map2_id₂]
  map2_vcomp := fun α β => by rw [F.map2_vcomp, G.map2_vcomp]
  map2_hcomp := fun {A B K g₁ g₂ f₁ f₂} β α => by
    have hF := F.map2_hcomp β α
    have hGF := congrArg G.map2 hF
    rw [G.map2_vcomp, G.map2_vcomp] at hGF
    have hG := G.map2_hcomp (F.map2 β) (F.map2 α)
    have hEq : ∀ {X Y : D.Obj} {p q : D.Hom X Y} (h : p = q),
        G.map2 (D.eqToCell h) = E.eqToCell (congrArg G.map1 h) := by
      intro _ _ _ _ h; cases h; exact G.map2_id₂ _
    have hEq1 := hEq (F.map1_comp g₂ f₂)
    have hEq2 := hEq (F.map1_comp g₁ f₁)
    have hTrans : ∀ {X Y : E.Obj} {p q r : E.Hom X Y} (h1 : p = q) (h2 : q = r),
        E.vcomp (E.eqToCell h1) (E.eqToCell h2) = E.eqToCell (h1.trans h2) := by
      intro _ _ _ _ _ h1 h2; cases h1; cases h2; exact E.id₂_vcomp _
    calc E.vcomp (G.map2 (F.map2 (C.hcomp β α))) (E.eqToCell ((congrArg G.map1 (F.map1_comp g₂ f₂)).trans (G.map1_comp (F.map1 g₂) (F.map1 f₂))))
        = E.vcomp (G.map2 (F.map2 (C.hcomp β α))) (E.vcomp (G.map2 (D.eqToCell (F.map1_comp g₂ f₂))) (E.eqToCell (G.map1_comp (F.map1 g₂) (F.map1 f₂)))) := by
          rw [hEq1, hTrans]
      _ = E.vcomp (E.vcomp (G.map2 (F.map2 (C.hcomp β α))) (G.map2 (D.eqToCell (F.map1_comp g₂ f₂)))) (E.eqToCell (G.map1_comp (F.map1 g₂) (F.map1 f₂))) := by
          rw [E.vcomp_assoc]
      _ = E.vcomp (E.vcomp (G.map2 (D.eqToCell (F.map1_comp g₁ f₁))) (G.map2 (D.hcomp (F.map2 β) (F.map2 α)))) (E.eqToCell (G.map1_comp (F.map1 g₂) (F.map1 f₂))) := by
          rw [hGF]
      _ = E.vcomp (G.map2 (D.eqToCell (F.map1_comp g₁ f₁))) (E.vcomp (G.map2 (D.hcomp (F.map2 β) (F.map2 α))) (E.eqToCell (G.map1_comp (F.map1 g₂) (F.map1 f₂)))) := by
          rw [E.vcomp_assoc]
      _ = E.vcomp (G.map2 (D.eqToCell (F.map1_comp g₁ f₁))) (E.vcomp (E.eqToCell (G.map1_comp (F.map1 g₁) (F.map1 f₁))) (E.hcomp (G.map2 (F.map2 β)) (G.map2 (F.map2 α)))) := by
          rw [hG]
      _ = E.vcomp (E.vcomp (G.map2 (D.eqToCell (F.map1_comp g₁ f₁))) (E.eqToCell (G.map1_comp (F.map1 g₁) (F.map1 f₁)))) (E.hcomp (G.map2 (F.map2 β)) (G.map2 (F.map2 α))) := by
          rw [← E.vcomp_assoc]
      _ = E.vcomp (E.eqToCell ((congrArg G.map1 (F.map1_comp g₁ f₁)).trans (G.map1_comp (F.map1 g₁) (F.map1 f₁)))) (E.hcomp (G.map2 (F.map2 β)) (G.map2 (F.map2 α))) := by
          rw [hEq2, hTrans]

/-- A pseudonatural transformation `τ : F ⇒ G` between strict 2-functors. -/
structure PseudoNatTrans {C D : StrictTwoCat} (F G : StrictTwoFunctor C D) where
  comp1 : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  nat : {X Y : C.Obj} → (u : C.Hom X Y) →
    D.Cell (D.comp (G.map1 u) (comp1 X)) (D.comp (comp1 Y) (F.map1 u))
  natInv : {X Y : C.Obj} → (u : C.Hom X Y) →
    D.Cell (D.comp (comp1 Y) (F.map1 u)) (D.comp (G.map1 u) (comp1 X))
  nat_inv_left : ∀ {X Y : C.Obj} (u : C.Hom X Y),
    D.vcomp (nat u) (natInv u) = D.id₂ _
  nat_inv_right : ∀ {X Y : C.Obj} (u : C.Hom X Y),
    D.vcomp (natInv u) (nat u) = D.id₂ _
  nat_id : ∀ (X : C.Obj),
    nat (C.id X) =
      D.eqToCell (show D.comp (G.map1 (C.id X)) (comp1 X) = D.comp (comp1 X) (F.map1 (C.id X)) by
        rw [G.map1_id, F.map1_id, D.id_comp, D.comp_id])
  nat_comp : ∀ {X Y Z : C.Obj} (v : C.Hom Y Z) (u : C.Hom X Y),
    D.vcomp (D.eqToCell (show D.comp (G.map1 v) (D.comp (G.map1 u) (comp1 X)) =
        D.comp (G.map1 (C.comp v u)) (comp1 X) by rw [G.map1_comp, D.assoc]))
      (D.vcomp (nat (C.comp v u))
        (D.eqToCell (show D.comp (comp1 Z) (F.map1 (C.comp v u)) =
          D.comp (D.comp (comp1 Z) (F.map1 v)) (F.map1 u) by rw [F.map1_comp, D.assoc]))) =
      D.vcomp (D.hcomp (D.id₂ (G.map1 v)) (nat u))
        (D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
          (D.hcomp (nat v) (D.id₂ (F.map1 u))))
  nat_cell : ∀ {X Y : C.Obj} {u₁ u₂ : C.Hom X Y} (γ : C.Cell u₁ u₂),
    D.vcomp (D.hcomp (G.map2 γ) (D.id₂ (comp1 X))) (nat u₂) =
      D.vcomp (nat u₁) (D.hcomp (D.id₂ (comp1 Y)) (F.map2 γ))

/-- Invertible triangle modification `α : (εF) ∘ (Fη) ⇛ id_F`. -/
structure LeftTriangleMod {C D : StrictTwoCat}
    (F : StrictTwoFunctor C D) (G : StrictTwoFunctor D C)
    (η : PseudoNatTrans (StrictTwoFunctor.id C) (G.comp F))
    (ε : PseudoNatTrans (F.comp G) (StrictTwoFunctor.id D)) where
  cell : (X : C.Obj) → D.Cell (D.comp (ε.comp1 (F.obj X)) (F.map1 (η.comp1 X))) (D.id (F.obj X))
  inv : (X : C.Obj) → D.Cell (D.id (F.obj X)) (D.comp (ε.comp1 (F.obj X)) (F.map1 (η.comp1 X)))
  inv_left : ∀ X, D.vcomp (cell X) (inv X) = D.id₂ _
  inv_right : ∀ X, D.vcomp (inv X) (cell X) = D.id₂ _
  mod_ax : ∀ {X X' : C.Obj} (u : C.Hom X X'),
    D.vcomp (D.hcomp (D.id₂ (F.map1 u)) (cell X))
      (D.eqToCell (show D.comp (F.map1 u) (D.id (F.obj X)) = D.comp (D.id (F.obj X')) (F.map1 u) by
        rw [D.comp_id, D.id_comp])) =
      D.vcomp (D.eqToCell (D.assoc _ _ _).symm)
        (D.vcomp (D.hcomp (ε.nat (F.map1 u)) (D.id₂ (F.map1 (η.comp1 X))))
          (D.vcomp (D.eqToCell (show D.comp (D.comp (ε.comp1 (F.obj X')) (F.map1 (G.map1 (F.map1 u)))) (F.map1 (η.comp1 X)) =
              D.comp (ε.comp1 (F.obj X')) (F.map1 (C.comp (G.map1 (F.map1 u)) (η.comp1 X))) by
                rw [D.assoc, F.map1_comp]))
            (D.vcomp (D.hcomp (D.id₂ (ε.comp1 (F.obj X'))) (F.map2 (η.nat u)))
              (D.vcomp (D.eqToCell (show D.comp (ε.comp1 (F.obj X')) (F.map1 (C.comp (η.comp1 X') u)) =
                  D.comp (D.comp (ε.comp1 (F.obj X')) (F.map1 (η.comp1 X'))) (F.map1 u) by
                    rw [F.map1_comp, D.assoc]))
                (D.hcomp (cell X') (D.id₂ (F.map1 u)))))))

/-- Invertible triangle modification `β : (Gε) ∘ (ηG) ⇛ id_G`. -/
structure RightTriangleMod {C D : StrictTwoCat}
    (F : StrictTwoFunctor C D) (G : StrictTwoFunctor D C)
    (η : PseudoNatTrans (StrictTwoFunctor.id C) (G.comp F))
    (ε : PseudoNatTrans (F.comp G) (StrictTwoFunctor.id D)) where
  cell : (Y : D.Obj) → C.Cell (C.comp (G.map1 (ε.comp1 Y)) (η.comp1 (G.obj Y))) (C.id (G.obj Y))
  inv : (Y : D.Obj) → C.Cell (C.id (G.obj Y)) (C.comp (G.map1 (ε.comp1 Y)) (η.comp1 (G.obj Y)))
  inv_left : ∀ Y, C.vcomp (cell Y) (inv Y) = C.id₂ _
  inv_right : ∀ Y, C.vcomp (inv Y) (cell Y) = C.id₂ _
  mod_ax : ∀ {Y Y' : D.Obj} (v : D.Hom Y Y'),
    C.vcomp (C.hcomp (C.id₂ (G.map1 v)) (cell Y))
      (C.eqToCell (show C.comp (G.map1 v) (C.id (G.obj Y)) = C.comp (C.id (G.obj Y')) (G.map1 v) by
        rw [C.comp_id, C.id_comp])) =
      C.vcomp (C.eqToCell (show C.comp (G.map1 v) (C.comp (G.map1 (ε.comp1 Y)) (η.comp1 (G.obj Y))) =
          C.comp (G.map1 (D.comp v (ε.comp1 Y))) (η.comp1 (G.obj Y)) by rw [G.map1_comp, C.assoc]))
        (C.vcomp (C.hcomp (G.map2 (ε.nat v)) (C.id₂ (η.comp1 (G.obj Y))))
          (C.vcomp (C.eqToCell (show C.comp (G.map1 (D.comp (ε.comp1 Y') (F.map1 (G.map1 v)))) (η.comp1 (G.obj Y)) =
              C.comp (G.map1 (ε.comp1 Y')) (C.comp (G.map1 (F.map1 (G.map1 v))) (η.comp1 (G.obj Y))) by
                rw [G.map1_comp, C.assoc]))
            (C.vcomp (C.hcomp (C.id₂ (G.map1 (ε.comp1 Y'))) (η.nat (G.map1 v)))
              (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
                (C.hcomp (cell Y') (C.id₂ (G.map1 v)))))))

/-- A (not necessarily coherent) biadjunction `F ⊣ G` between strict 2-categories. -/
structure Biadjunction {C D : StrictTwoCat}
    (F : StrictTwoFunctor C D) (G : StrictTwoFunctor D C) where
  η : PseudoNatTrans (StrictTwoFunctor.id C) (G.comp F)
  ε : PseudoNatTrans (F.comp G) (StrictTwoFunctor.id D)
  α : LeftTriangleMod F G η ε
  β : RightTriangleMod F G η ε

/-- First swallowtail equation (on objects `X` of `C`). -/
def SatisfiesFirstSwallowtail {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) : Prop :=
  ∀ X : C.Obj,
    C.vcomp
      (C.eqToCell (show C.comp (G.map1 (B.ε.comp1 (F.obj X))) (C.comp (G.map1 (F.map1 (B.η.comp1 X))) (B.η.comp1 X)) =
        C.comp (G.map1 (D.comp (B.ε.comp1 (F.obj X)) (F.map1 (B.η.comp1 X)))) (B.η.comp1 X) by
          rw [G.map1_comp, C.assoc]))
      (C.vcomp (C.hcomp (G.map2 (B.α.cell X)) (C.id₂ (B.η.comp1 X)))
        (C.eqToCell (show C.comp (G.map1 (D.id (F.obj X))) (B.η.comp1 X) = B.η.comp1 X by
          rw [G.map1_id, C.id_comp]))) =
      C.vcomp (C.hcomp (C.id₂ (G.map1 (B.ε.comp1 (F.obj X)))) (B.η.nat (B.η.comp1 X)))
        (C.vcomp (C.eqToCell (C.assoc _ _ _).symm)
          (C.vcomp (C.hcomp (B.β.cell (F.obj X)) (C.id₂ (B.η.comp1 X)))
            (C.eqToCell (C.id_comp _))))

/-- Second swallowtail equation (on objects `Y` of `D`). -/
def SatisfiesSecondSwallowtail {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) : Prop :=
  ∀ Y : D.Obj,
    D.vcomp
      (D.eqToCell (show D.comp (D.comp (B.ε.comp1 Y) (F.map1 (G.map1 (B.ε.comp1 Y)))) (F.map1 (B.η.comp1 (G.obj Y))) =
        D.comp (B.ε.comp1 Y) (F.map1 (C.comp (G.map1 (B.ε.comp1 Y)) (B.η.comp1 (G.obj Y)))) by
          rw [F.map1_comp, D.assoc]))
      (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (F.map2 (B.β.cell Y)))
        (D.eqToCell (show D.comp (B.ε.comp1 Y) (F.map1 (C.id (G.obj Y))) = B.ε.comp1 Y by
          rw [F.map1_id, D.comp_id]))) =
      D.vcomp (D.hcomp (B.ε.natInv (B.ε.comp1 Y)) (D.id₂ (F.map1 (B.η.comp1 (G.obj Y)))))
        (D.vcomp (D.eqToCell (D.assoc _ _ _))
          (D.vcomp (D.hcomp (D.id₂ (B.ε.comp1 Y)) (B.α.cell (G.obj Y)))
            (D.eqToCell (D.comp_id _))))

/-- A biadjunction is coherent (Gurski) when it satisfies both swallowtail equations. -/
def IsCoherentBiadjunction {C D : StrictTwoCat}
    {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
    (B : Biadjunction F G) : Prop :=
  SatisfiesFirstSwallowtail B ∧ SatisfiesSecondSwallowtail B

/-- The delooping 2-category `B²(ℤ/2ℤ)` with one object, one 1-cell, and `Bool` (XOR) as 2-cells. -/
def z2Delooping : StrictTwoCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  Cell := fun _ _ => Bool
  id₂ := fun _ => false
  vcomp := fun a b => xor a b
  id₂_vcomp := fun a => by cases a <;> rfl
  vcomp_id₂ := fun a => by cases a <;> rfl
  vcomp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  hcomp := fun a b => xor a b
  hcomp_id₂ := fun _ _ => rfl
  interchange := fun a₁ a₂ b₁ b₂ => by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  hcomp_id_left := fun {A B f g} a => by cases f; cases g; cases a <;> rfl
  hcomp_id_right := fun {A B f g} a => by cases f; cases g; cases a <;> rfl
  hcomp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/--
Main theorem for MathOverflow 396019 (*Coherence for biadjunctions*):
1. Equivalence of the two swallowtail equations: for every biadjunction `B`,
   `SatisfiesFirstSwallowtail B ↔ SatisfiesSecondSwallowtail B`.
2. Gurski's Coherence Theorem (rectifying `β`): for every biadjunction `B` between strict
   2-categories, there exists a right triangle modification `β'` such that `⟨B.η, B.ε, B.α, β'⟩`
   is a coherent biadjunction, and `β'.cell` is uniquely determined among all right triangle
   modifications satisfying the second swallowtail equation.
3. Dual rectification (rectifying `α`): for every biadjunction `B`, there exists a left
   triangle modification `α'` such that `⟨B.η, B.ε, α', B.β⟩` is a coherent biadjunction,
   and `α'.cell` is uniquely determined among all left triangle modifications satisfying
   the first swallowtail equation.
4. Hom-category 2-cell equivalence: every biadjunction induces an explicit bijection
   `D.Cell u u' ≃ C.Cell (C.comp (G.map1 u) (B.η.comp1 X)) (C.comp (G.map1 u') (B.η.comp1 X))`
   for all `X : C.Obj`, `Y : D.Obj`, and `u u' : D.Hom (F.obj X) Y`.
5. Non-degenerate concrete witnesses in `z2Delooping`:
   - Negative witness: there exists a valid biadjunction on `z2Delooping` violating BOTH
     swallowtail equations;
   - Positive witness: there exists a coherent biadjunction on `z2Delooping` with non-identity
     triangle modifications (`α.cell PUnit.unit ≠ false ∧ β.cell PUnit.unit ≠ false`).
-/
theorem main :
    (∀ {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
      (B : Biadjunction F G),
      SatisfiesFirstSwallowtail B ↔ SatisfiesSecondSwallowtail B) ∧
    (∀ {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
      (B : Biadjunction F G),
      ∃ β' : RightTriangleMod F G B.η B.ε,
        IsCoherentBiadjunction ⟨B.η, B.ε, B.α, β'⟩ ∧
        ∀ β'' : RightTriangleMod F G B.η B.ε,
          SatisfiesSecondSwallowtail ⟨B.η, B.ε, B.α, β''⟩ →
          ∀ Y : D.Obj, β''.cell Y = β'.cell Y) ∧
    (∀ {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
      (B : Biadjunction F G),
      ∃ α' : LeftTriangleMod F G B.η B.ε,
        IsCoherentBiadjunction ⟨B.η, B.ε, α', B.β⟩ ∧
        ∀ α'' : LeftTriangleMod F G B.η B.ε,
          SatisfiesFirstSwallowtail ⟨B.η, B.ε, α'', B.β⟩ →
          ∀ X : C.Obj, α''.cell X = α'.cell X) ∧
    (∀ {C D : StrictTwoCat} {F : StrictTwoFunctor C D} {G : StrictTwoFunctor D C}
      (B : Biadjunction F G) (X : C.Obj) (Y : D.Obj) (u u' : D.Hom (F.obj X) Y),
      Nonempty (D.Cell u u' ≃
        C.Cell (C.comp (G.map1 u) (B.η.comp1 X)) (C.comp (G.map1 u') (B.η.comp1 X)))) ∧
    (∃ B_inc : Biadjunction (StrictTwoFunctor.id z2Delooping) (StrictTwoFunctor.id z2Delooping),
      ¬ SatisfiesFirstSwallowtail B_inc ∧ ¬ SatisfiesSecondSwallowtail B_inc) ∧
    (∃ B_coh : Biadjunction (StrictTwoFunctor.id z2Delooping) (StrictTwoFunctor.id z2Delooping),
      IsCoherentBiadjunction B_coh ∧
      B_coh.α.cell PUnit.unit ≠ z2Delooping.id₂ PUnit.unit ∧
      B_coh.β.cell PUnit.unit ≠ z2Delooping.id₂ PUnit.unit) := by
  sorry

end OMA.S_mo_396019
