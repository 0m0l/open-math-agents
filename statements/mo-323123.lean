import Mathlib.Init

/-!
# MathOverflow 323123: Compact Generation of Co-Module Categories

This file formalizes from first principles the theory of comonads, Eilenberg–Moore
comodule categories, directed colimits, and compact objects underlying MathOverflow 323123:

1. For any comonad $A$ on a locally small category $\mathcal{C}$, the forgetful functor
   $U : \mathrm{coMod}_A \to \mathcal{C}$ is left adjoint to the cofree comodule functor
   $F : \mathcal{C} \to \mathrm{coMod}_A$ ($U \dashv F$), and therefore $U$ preserves all
   directed colimits.
2. When $A$ preserves directed colimits, $U$ creates directed colimits in $\mathrm{coMod}_A$,
   $F$ preserves directed colimits, and a comodule $M \in \mathrm{coMod}_A$ is compact if and
   only if its underlying object $U(M)$ is compact in $\mathcal{C}$ (establishing both the
   author's compactness descent $M \text{ compact} \Rightarrow U(M) \text{ compact}$ and the
   1-categorical converse via filtered-colimit/equalizer commutativity).
3. When $A$ preserves directed colimits and sends compact objects to compact objects, the
   cofree functor $F$ sends compact objects to compact objects in $\mathrm{coMod}_A$.
4. Concrete contrast in $\mathbf{Type}$ via product comonads $A_S(X) = X \times S$:
   for $S = \mathrm{Bool}$, $F(\mathbf{1})$ is compact in $\mathrm{coMod}_{A_{\mathrm{Bool}}}$;
   for $S = \mathbb{N}$, $A_{\mathbb{N}}$ preserves all directed colimits and $\mathbf{1}$ is
   compact in $\mathbf{Type}$, yet $F(\mathbf{1})$ is NOT compact in $\mathrm{coMod}_{A_{\mathbb{N}}}$.
-/

namespace OMA.S_mo_323123

universe u

/-- A locally small category with objects in `Type (u + 1)` and morphisms in `Type u`. -/
structure Cat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A comonad `(A, ε, Δ)` on a category `C`. -/
structure Comonad (C : Cat.{u}) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)
  counit : ∀ X : C.Obj, C.Hom (obj X) X
  counit_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (counit X) = C.comp (counit Y) (map f)
  comult : ∀ X : C.Obj, C.Hom (obj X) (obj (obj X))
  comult_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map (map f)) (comult X) = C.comp (comult Y) (map f)
  left_counit : ∀ X : C.Obj, C.comp (counit (obj X)) (comult X) = C.id (obj X)
  right_counit : ∀ X : C.Obj, C.comp (map (counit X)) (comult X) = C.id (obj X)
  coassoc : ∀ X : C.Obj,
    C.comp (comult (obj X)) (comult X) = C.comp (map (comult X)) (comult X)

/-- An `A`-comodule `(X, ρ : X → A(X))` in `C`. -/
structure Comod {C : Cat.{u}} (A : Comonad C) where
  carrier : C.Obj
  coact : C.Hom carrier (A.obj carrier)
  counit_law : C.comp (A.counit carrier) coact = C.id carrier
  coassoc_law : C.comp (A.comult carrier) coact = C.comp (A.map coact) coact

/-- A morphism of `A`-comodules. -/
structure ComodHom {C : Cat.{u}} {A : Comonad C} (M N : Comod A) where
  hom : C.Hom M.carrier N.carrier
  comm : C.comp (A.map hom) M.coact = C.comp N.coact hom

/-- The Eilenberg–Moore category `coMod_A` of `A`-comodules. -/
def ComodCat {C : Cat.{u}} (A : Comonad C) : Cat.{u} where
  Obj := Comod A
  Hom M N := ComodHom M N
  id M :=
    { hom := C.id M.carrier
      comm := by rw [A.map_id, C.id_comp, C.comp_id] }
  comp g f :=
    { hom := C.comp g.hom f.hom
      comm := by
        rw [A.map_comp, C.comp_assoc, f.comm, ← C.comp_assoc, g.comm, C.comp_assoc] }
  id_comp f := by
    cases f
    dsimp
    congr 1
    exact C.id_comp _
  comp_id f := by
    cases f
    dsimp
    congr 1
    exact C.comp_id _
  comp_assoc h g f := by
    cases h; cases g; cases f
    dsimp
    congr 1
    exact C.comp_assoc _ _ _

/-- The cofree `A`-comodule `F(X) = (A(X), Δ_X)`. -/
def cofreeComod {C : Cat.{u}} (A : Comonad C) (X : C.Obj) : Comod A where
  carrier := A.obj X
  coact := A.comult X
  counit_law := A.left_counit X
  coassoc_law := A.coassoc X

/-- Action of the cofree comodule functor `F` on a morphism `f : X → Y`. -/
def cofreeMap {C : Cat.{u}} (A : Comonad C) {X Y : C.Obj} (f : C.Hom X Y) :
    ComodHom (cofreeComod A X) (cofreeComod A Y) where
  hom := A.map f
  comm := A.comult_nat f

/-- A nonempty directed preorder indexing filtered/directed colimits. -/
structure DirectedPoset where
  Idx : Type u
  le : Idx → Idx → Prop
  base : Idx
  refl : ∀ i : Idx, le i i
  trans : ∀ {i j k : Idx}, le i j → le j k → le i k
  directed : ∀ i j : Idx, ∃ k : Idx, le i k ∧ le j k

/-- A diagram indexed by a directed preorder `I` in a category `C`. -/
structure Diagram (I : DirectedPoset.{u}) (C : Cat.{u}) where
  obj : I.Idx → C.Obj
  map : ∀ {i j : I.Idx}, I.le i j → C.Hom (obj i) (obj j)
  map_refl : ∀ i : I.Idx, map (I.refl i) = C.id (obj i)
  map_trans : ∀ {i j k : I.Idx} (h₁ : I.le i j) (h₂ : I.le j k),
    map (I.trans h₁ h₂) = C.comp (map h₂) (map h₁)

/-- A cocone under a directed diagram `D`. -/
structure Cocone {I : DirectedPoset.{u}} {C : Cat.{u}} (D : Diagram I C) where
  pt : C.Obj
  inj : ∀ i : I.Idx, C.Hom (D.obj i) pt
  compat : ∀ {i j : I.Idx} (h : I.le i j), C.comp (inj j) (D.map h) = inj i

/-- Universal property of a colimit cocone `c` for a directed diagram `D`. -/
structure IsColimit {I : DirectedPoset.{u}} {C : Cat.{u}} (D : Diagram I C) (c : Cocone D) where
  desc : ∀ c' : Cocone D, C.Hom c.pt c'.pt
  fac : ∀ (c' : Cocone D) (i : I.Idx), C.comp (desc c') (c.inj i) = c'.inj i
  uniq : ∀ (c' : Cocone D) (u : C.Hom c.pt c'.pt),
    (∀ i : I.Idx, C.comp u (c.inj i) = c'.inj i) → u = desc c'

/-- Image of a diagram `D` in `C` under a comonad `A`. -/
def mapDiagramComonad {I : DirectedPoset.{u}} {C : Cat.{u}}
    (A : Comonad C) (D : Diagram I C) : Diagram I C where
  obj i := A.obj (D.obj i)
  map h := A.map (D.map h)
  map_refl i := by rw [D.map_refl, A.map_id]
  map_trans h₁ h₂ := by rw [D.map_trans, A.map_comp]

/-- Image of a cocone `c` under a comonad `A`. -/
def mapCoconeComonad {I : DirectedPoset.{u}} {C : Cat.{u}}
    (A : Comonad C) {D : Diagram I C} (c : Cocone D) :
    Cocone (mapDiagramComonad A D) where
  pt := A.obj c.pt
  inj i := A.map (c.inj i)
  compat h := by
    dsimp [mapDiagramComonad]
    rw [← A.map_comp, c.compat h]

/-- Underlying diagram `U(D)` in `C` of a diagram `D` in `coMod_A`. -/
def forgetDiagram {I : DirectedPoset.{u}} {C : Cat.{u}}
    (A : Comonad C) (D : Diagram I (ComodCat A)) : Diagram I C where
  obj i := (D.obj i).carrier
  map h := (D.map h).hom
  map_refl i := congrArg ComodHom.hom (D.map_refl i)
  map_trans h₁ h₂ := congrArg ComodHom.hom (D.map_trans h₁ h₂)

/-- Underlying cocone `U(c)` in `C` of a cocone `c` in `coMod_A`. -/
def forgetCocone {I : DirectedPoset.{u}} {C : Cat.{u}}
    (A : Comonad C) {D : Diagram I (ComodCat A)} (c : Cocone D) :
    Cocone (forgetDiagram A D) where
  pt := c.pt.carrier
  inj i := (c.inj i).hom
  compat h := congrArg ComodHom.hom (c.compat h)

/-- Cofree image diagram `F(D)` in `coMod_A` of a diagram `D` in `C`. -/
def cofreeDiagram {I : DirectedPoset.{u}} {C : Cat.{u}}
    (A : Comonad C) (D : Diagram I C) : Diagram I (ComodCat A) where
  obj i := cofreeComod A (D.obj i)
  map h := cofreeMap A (D.map h)
  map_refl i := by
    dsimp [cofreeMap, cofreeComod, ComodCat]
    congr 1
    rw [D.map_refl, A.map_id]
  map_trans h₁ h₂ := by
    dsimp [cofreeMap, cofreeComod, ComodCat]
    congr 1
    rw [D.map_trans h₁ h₂, A.map_comp]

/-- Cofree image cocone `F(c)` in `coMod_A` of a cocone `c` in `C`. -/
def cofreeCocone {I : DirectedPoset.{u}} {C : Cat.{u}}
    (A : Comonad C) {D : Diagram I C} (c : Cocone D) :
    Cocone (cofreeDiagram A D) where
  pt := cofreeComod A c.pt
  inj i := cofreeMap A (c.inj i)
  compat h := by
    dsimp [cofreeMap, cofreeDiagram, cofreeComod, ComodCat]
    congr 1
    rw [← A.map_comp, c.compat h]

/-- A comonad `A` preserves directed colimits if it carries every directed colimit cocone
    to a colimit cocone. -/
def PreservesDirectedColimits {C : Cat.{u}} (A : Comonad C) : Prop :=
  ∀ {I : DirectedPoset.{u}} {D : Diagram I C} {c : Cocone D},
    Nonempty (IsColimit D c) → Nonempty (IsColimit (mapDiagramComonad A D) (mapCoconeComonad A c))

/-- An object `X` in `C` is compact (finitely presentable) if `Hom(X, -)` preserves directed
    colimits: every morphism `X → colim D` factors through some `D_i`, and any two factorizations
    agreeing in the colimit already agree at some later stage `j ≥ i`. -/
def IsCompact (C : Cat.{u}) (X : C.Obj) : Prop :=
  ∀ {I : DirectedPoset.{u}} {D : Diagram I C} {c : Cocone D},
    Nonempty (IsColimit D c) →
    (∀ f : C.Hom X c.pt, ∃ (i : I.Idx) (g : C.Hom X (D.obj i)), C.comp (c.inj i) g = f) ∧
    (∀ (i : I.Idx) (g₁ g₂ : C.Hom X (D.obj i)),
      C.comp (c.inj i) g₁ = C.comp (c.inj i) g₂ →
      ∃ (j : I.Idx) (h : I.le i j), C.comp (D.map h) g₁ = C.comp (D.map h) g₂)

/-- The category `TypeCat` of types in `Type 0` and functions. -/
def TypeCat : Cat.{0} where
  Obj := Type 0
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The product comonad `A_S(X) = X × S` on `TypeCat`. -/
def prodComonad (S : Type 0) : Comonad TypeCat where
  obj X := X × S
  map f p := (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  counit _ p := p.1
  counit_nat _ := rfl
  comult _ p := (p, p.2)
  comult_nat _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl
  coassoc _ := rfl

/--
Main Theorem (MathOverflow 323123 — Compact Generation of Co-Module Categories):
1. **Fundamental adjunction `U ⊣ F` and colimit preservation by `U`**:
   For every comonad `A` on `C`, `ComodHom M (cofreeComod A X) ≃ C.Hom M.carrier X`
   naturally in `M` and `X`, and `U` preserves all directed colimits.
2. **Creation of directed colimits & exact compactness characterization**:
   Whenever `A` preserves directed colimits:
   - `F` preserves directed colimits;
   - `U` creates directed colimits in `coMod_A`;
   - for every comodule `M : Comod A`, `IsCompact (ComodCat A) M ↔ IsCompact C M.carrier`.
3. **Cofree preservation of compact objects**:
   Whenever `A` preserves directed colimits and sends compact objects to compact objects,
   `cofreeComod A X` is compact in `coMod_A` for every compact `X` in `C`.
4. **Sharp contrast in `TypeCat` for product comonads `X ↦ X × S`**:
   Both `prodComonad Bool` and `prodComonad Nat` preserve all directed colimits and `PUnit`
   is compact in `TypeCat`; `cofreeComod (prodComonad Bool) PUnit` is compact in
   `ComodCat (prodComonad Bool)`, whereas `cofreeComod (prodComonad Nat) PUnit` is NOT
   compact in `ComodCat (prodComonad Nat)`.
-/
theorem main :
    -- Part 1: Fundamental adjunction U ⊣ F and preservation of directed colimits by U
    ((∀ {C : Cat.{u}} (A : Comonad C),
        ∃ (toF : ∀ {M : Comod A} {X : C.Obj}, ComodHom M (cofreeComod A X) → C.Hom M.carrier X)
          (invF : ∀ {M : Comod A} {X : C.Obj}, C.Hom M.carrier X → ComodHom M (cofreeComod A X)),
          (∀ {M : Comod A} {X : C.Obj} (α : ComodHom M (cofreeComod A X)), invF (toF α) = α) ∧
          (∀ {M : Comod A} {X : C.Obj} (f : C.Hom M.carrier X), toF (invF f) = f) ∧
          (∀ {M : Comod A} {X Y : C.Obj} (k : C.Hom X Y) (α : ComodHom M (cofreeComod A X)),
            toF ((ComodCat A).comp (cofreeMap A k) α) = C.comp k (toF α))) ∧
     (∀ {C : Cat.{u}} (A : Comonad C) {I : DirectedPoset.{u}}
        {D : Diagram I (ComodCat A)} {c : Cocone D},
        Nonempty (IsColimit D c) →
        Nonempty (IsColimit (forgetDiagram A D) (forgetCocone A c)))) ∧
    -- Part 2: When A preserves directed colimits: F preserves directed colimits,
    -- U creates directed colimits, and M is compact in coMod_A ↔ U(M) is compact in C
    (∀ {C : Cat.{u}} (A : Comonad C), PreservesDirectedColimits A →
      (∀ {I : DirectedPoset.{u}} {D : Diagram I C} {c : Cocone D},
        Nonempty (IsColimit D c) →
        Nonempty (IsColimit (cofreeDiagram A D) (cofreeCocone A c))) ∧
      (∀ {I : DirectedPoset.{u}} (D : Diagram I (ComodCat A)) (c : Cocone (forgetDiagram A D)),
        Nonempty (IsColimit (forgetDiagram A D) c) →
        ∃ (M : Comod A) (cLift : Cocone D),
          M.carrier = c.pt ∧ Nonempty (IsColimit D cLift)) ∧
      (∀ M : Comod A, IsCompact (ComodCat A) M ↔ IsCompact C M.carrier)) ∧
    -- Part 3: Cofree preservation of compact objects when A preserves directed colimits and compacts
    (∀ {C : Cat.{u}} (A : Comonad C),
      PreservesDirectedColimits A →
      (∀ X : C.Obj, IsCompact C X → IsCompact C (A.obj X)) →
      ∀ X : C.Obj, IsCompact C X → IsCompact (ComodCat A) (cofreeComod A X)) ∧
    -- Part 4: Concrete contrast in TypeCat (Bool vs Nat product comonads)
    (PreservesDirectedColimits (prodComonad Bool) ∧
     PreservesDirectedColimits (prodComonad Nat) ∧
     IsCompact TypeCat PUnit ∧
     IsCompact (ComodCat (prodComonad Bool)) (cofreeComod (prodComonad Bool) PUnit) ∧
     ¬ IsCompact (ComodCat (prodComonad Nat)) (cofreeComod (prodComonad Nat) PUnit)) := by
  sorry

end OMA.S_mo_323123
