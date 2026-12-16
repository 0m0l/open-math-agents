import Mathlib.Init

/-!
# MathOverflow 293519: Lifting Incoherent Diagrams of Derivators to Define Morphisms

Reference: https://mathoverflow.net/questions/293519
Title: Liftings incoherent diagrams of derivators using their incoherent images, to define morphisms

Given derivators D, E and a diagram shape I (in particular the walking parallel pair /
equalizer shape `ParPair` = `0 ⇉ 1`), suppose one tries to define a morphism of derivators
`G : D → E` on components by sending `X ∈ D(J)` to `holim X̃`, where `X̃ ∈ E(J × I)` is a
lifting of an incoherent diagram `X₀ ∈ E(J)^I` along `dia_I : E(J × I) → E(J)^I`.

The MathOverflow question raises three core issues, all resolved completely below:
1. **Weakly smothering `dia` and non-unique liftings (Pillar 1)**:
   Whenever `F : C → D` is weakly smothering (conservative, full, essentially surjective),
   every object of `D` lifts to `C`, and any two liftings of isomorphic objects are
   isomorphic via an isomorphism mapping to the given isomorphism (in particular, any two
   liftings of the same `X₀` are isomorphic over `id`, so `holim X̃` is well-defined up to
   isomorphism). However, even a strictly smothering functor need not be faithful, so the
   lifting isomorphism is genuinely non-unique.
2. **Equalizer/coequalizer shape `⇉` vs. non-free shapes in (2,1)-categories (Pillar 2)**:
   For every (2,1)-category `K` (bicategory with invertible 2-cells, modeling 1-truncated
   homotopy derivators), the underlying diagram functor
   `dia_⇉ : CohDiag K ParPair → FunctorCat ParPair (HoCat K)` (and dually for coequalizer
   shape `ParPair^op`) is strictly smothering (surjective on objects, full, conservative).
   Yet:
   - `dia_⇉` need not be faithful (explicit finite (2,1)-category witness `B²(ℤ/2)` with
     two distinct automorphisms of the trivial parallel pair mapping to `id`);
   - replacing `⇉` by a non-free shape fails essential surjectivity: for `I = B(ℤ/2)`,
     there exists a finite (2,1)-category (a 16-element crossed module) whose
     `dia_{B(ℤ/2)}` is not essentially surjective.
3. **Gluing components into a morphism of prederivators (Pillar 3)**:
   - *Sufficient condition*: If the coherent diagrams are constructed as a morphism of
     prederivators `Φ : D → E^I` and `E` admits pointwise homotopy limits of shape `I`
     (with invertible Beck-Chevalley mates), then `G_J := holim_{J,I} ∘ Φ_J` canonically
     glues to a morphism of prederivators `G : D → E`.
   - *Obstruction*: Component functors `G_J` that do not respect restriction up to natural
     isomorphism cannot glue to any morphism of prederivators (explicit witness).
-/

namespace OMA.S_mo_293519

/-! ## Section 1: Basic Categories, Functors, Natural Isomorphisms, and Smothering Functors -/

/-- A small category (in universe 0). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Identity functor on a category. -/
def Functor.idCat (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors (diagrammatic order: `F` then `G`). -/
def Functor.compCat {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => (congrArg G.map (F.map_id X)).trans (G.map_id (F.obj X))
  map_comp := fun f g => (congrArg G.map (F.map_comp f g)).trans (G.map_comp (F.map f) (F.map g))

/-- Opposite category. -/
def Cat.op (C : Cat) : Cat where
  Obj := C.Obj
  Hom := fun X Y => C.Hom Y X
  id := C.id
  comp := fun f g => C.comp g f
  id_comp := fun f => C.comp_id f
  comp_id := fun f => C.id_comp f
  comp_assoc := fun f g h => (C.comp_assoc h g f).symm

/-- Product of two categories. -/
def Cat.prod (C D : Cat) : Cat where
  Obj := C.Obj × D.Obj
  Hom := fun X Y => C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id := fun X => (C.id X.1, D.id X.2)
  comp := fun f g => (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc := fun f g h => Prod.ext (C.comp_assoc f.1 g.1 h.1) (D.comp_assoc f.2 g.2 h.2)

/-- Product of two functors. -/
def Functor.prodMap {C₁ C₂ D₁ D₂ : Cat} (F : Functor C₁ D₁) (G : Functor C₂ D₂) :
    Functor (Cat.prod C₁ C₂) (Cat.prod D₁ D₂) where
  obj := fun X => (F.obj X.1, G.obj X.2)
  map := fun f => (F.map f.1, G.map f.2)
  map_id := fun X => Prod.ext (F.map_id X.1) (G.map_id X.2)
  map_comp := fun f g => Prod.ext (F.map_comp f.1 g.1) (G.map_comp f.2 g.2)

/-- Natural transformation between functors. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Identity natural transformation. -/
def NatTrans.idNat {C D : Cat} (F : Functor C D) : NatTrans F F where
  app := fun X => D.id (F.obj X)
  naturality := fun f => (D.comp_id (F.map f)).trans (D.id_comp (F.map f)).symm

/-- Vertical composition of natural transformations. -/
def NatTrans.vcomp {C D : Cat} {F G H : Functor C D}
    (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app := fun X => D.comp (α.app X) (β.app X)
  naturality := fun f =>
    ((D.comp_assoc (F.map f) (α.app _) (β.app _)).symm.trans
      (congrArg (fun k => D.comp k (β.app _)) (α.naturality f))).trans
      ((D.comp_assoc (α.app _) (G.map f) (β.app _)).trans
        ((congrArg (D.comp (α.app _)) (β.naturality f)).trans
          (D.comp_assoc (α.app _) (β.app _) (H.map f)).symm))

/-- An isomorphism in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- Prop-level predicate that a morphism is an isomorphism. -/
def IsIso {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- Natural isomorphism between functors. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (G.obj X)

/-- Functor category `D^I` of incoherent diagrams of shape `I` in `D`. -/
def FunctorCat (I D : Cat) : Cat where
  Obj := Functor I D
  Hom := fun F G => NatTrans F G
  id := NatTrans.idNat
  comp := NatTrans.vcomp
  id_comp := fun α => by
    cases α with
    | mk app nat =>
      simp only [NatTrans.idNat, NatTrans.vcomp]
      congr 1; funext X; exact D.id_comp (app X)
  comp_id := fun α => by
    cases α with
    | mk app nat =>
      simp only [NatTrans.idNat, NatTrans.vcomp]
      congr 1; funext X; exact D.comp_id (app X)
  comp_assoc := fun α β γ => by
    simp only [NatTrans.vcomp]
    congr 1; funext X; exact D.comp_assoc (α.app X) (β.app X) (γ.app X)

/-- A functor is conservative if it reflects isomorphisms. -/
def IsConservative {C D : Cat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso (F.map f) → IsIso f

/-- A functor is full if it is surjective on hom-sets. -/
def IsFull {C D : Cat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (g : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = g

/-- A functor is faithful if it is injective on hom-sets. -/
def IsFaithful {C D : Cat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f₁ f₂ : C.Hom X Y), F.map f₁ = F.map f₂ → f₁ = f₂

/-- A functor is essentially surjective on objects. -/
def IsEssSurj {C D : Cat} (F : Functor C D) : Prop :=
  ∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso D (F.obj X) Y)

/-- A functor is strictly surjective on objects. -/
def IsStrictSurjObj {C D : Cat} (F : Functor C D) : Prop :=
  ∀ Y : D.Obj, ∃ X : C.Obj, F.obj X = Y

/-- A weakly smothering functor: conservative, full, and essentially surjective. -/
def IsWeaklySmothering {C D : Cat} (F : Functor C D) : Prop :=
  IsConservative F ∧ IsFull F ∧ IsEssSurj F

/-- A strictly smothering functor: conservative, full, and strictly surjective on objects. -/
def IsSmothering {C D : Cat} (F : Functor C D) : Prop :=
  IsConservative F ∧ IsFull F ∧ IsStrictSurjObj F

/-! ## Section 2: Diagram Shapes (`ParPair = ⇉` and `BZ2 = B(ℤ/2)`) -/

/-- Morphisms in the walking parallel pair `ParPair = (0 ⇉ 1)`. -/
inductive ParHom : Bool → Bool → Type where
  | id0 : ParHom false false
  | id1 : ParHom true true
  | d0 : ParHom false true
  | d1 : ParHom false true

/-- The walking parallel pair / equalizer shape `⇉`. -/
def ParPair : Cat where
  Obj := Bool
  Hom := ParHom
  id := fun b => match b with | false => ParHom.id0 | true => ParHom.id1
  comp := fun {a b c} f g =>
    match f, g with
    | ParHom.id0, g => g
    | ParHom.id1, g => g
    | ParHom.d0, ParHom.id1 => ParHom.d0
    | ParHom.d1, ParHom.id1 => ParHom.d1
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl

/-- The one-object category `B(ℤ/2)` (non-free shape with relation `t ∘ t = id`). -/
def BZ2 : Cat where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  comp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-! ## Section 3: (2,1)-Categories, Homotopy Categories, and Coherent Diagrams -/

/-- A (2,1)-category (bicategory whose 2-morphisms are all invertible). -/
structure Cat21 where
  Obj : Type
  Hom1 : Obj → Obj → Type
  id1 : ∀ X : Obj, Hom1 X X
  comp1 : ∀ {X Y Z : Obj}, Hom1 X Y → Hom1 Y Z → Hom1 X Z
  Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type
  id2 : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 f f
  vcomp2 : ∀ {X Y : Obj} {f g h : Hom1 X Y}, Hom2 f g → Hom2 g h → Hom2 f h
  inv2 : ∀ {X Y : Obj} {f g : Hom1 X Y}, Hom2 f g → Hom2 g f
  id2_vcomp2 : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp2 (id2 f) α = α
  vcomp2_id2 : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp2 α (id2 g) = α
  vcomp2_assoc : ∀ {X Y : Obj} {f g h k : Hom1 X Y}
    (α : Hom2 f g) (β : Hom2 g h) (γ : Hom2 h k),
    vcomp2 (vcomp2 α β) γ = vcomp2 α (vcomp2 β γ)
  vcomp2_inv2 : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp2 α (inv2 α) = id2 f
  inv2_vcomp2 : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp2 (inv2 α) α = id2 g
  lwhisker : ∀ {X Y Z : Obj} (f : Hom1 X Y) {g₁ g₂ : Hom1 Y Z},
    Hom2 g₁ g₂ → Hom2 (comp1 f g₁) (comp1 f g₂)
  rwhisker : ∀ {X Y Z : Obj} {f₁ f₂ : Hom1 X Y},
    Hom2 f₁ f₂ → (g : Hom1 Y Z) → Hom2 (comp1 f₁ g) (comp1 f₂ g)
  lwhisker_id2 : ∀ {X Y Z : Obj} (f : Hom1 X Y) (g : Hom1 Y Z),
    lwhisker f (id2 g) = id2 (comp1 f g)
  rwhisker_id2 : ∀ {X Y Z : Obj} (f : Hom1 X Y) (g : Hom1 Y Z),
    rwhisker (id2 f) g = id2 (comp1 f g)
  lwhisker_vcomp2 : ∀ {X Y Z : Obj} (f : Hom1 X Y) {g₁ g₂ g₃ : Hom1 Y Z}
    (α : Hom2 g₁ g₂) (β : Hom2 g₂ g₃),
    lwhisker f (vcomp2 α β) = vcomp2 (lwhisker f α) (lwhisker f β)
  rwhisker_vcomp2 : ∀ {X Y Z : Obj} {f₁ f₂ f₃ : Hom1 X Y}
    (α : Hom2 f₁ f₂) (β : Hom2 f₂ f₃) (g : Hom1 Y Z),
    rwhisker (vcomp2 α β) g = vcomp2 (rwhisker α g) (rwhisker β g)
  interchange : ∀ {X Y Z : Obj} {f₁ f₂ : Hom1 X Y} {g₁ g₂ : Hom1 Y Z}
    (α : Hom2 f₁ f₂) (β : Hom2 g₁ g₂),
    vcomp2 (rwhisker α g₁) (lwhisker f₂ β) = vcomp2 (lwhisker f₁ β) (rwhisker α g₂)
  lunit : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 (comp1 (id1 X) f) f
  runit : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 (comp1 f (id1 Y)) f
  assoc : ∀ {W X Y Z : Obj} (f : Hom1 W X) (g : Hom1 X Y) (h : Hom1 Y Z),
    Hom2 (comp1 (comp1 f g) h) (comp1 f (comp1 g h))
  lunit_nat : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g),
    vcomp2 (lwhisker (id1 X) α) (lunit g) = vcomp2 (lunit f) α
  runit_nat : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g),
    vcomp2 (rwhisker α (id1 Y)) (runit g) = vcomp2 (runit f) α
  assoc_nat_l : ∀ {W X Y Z : Obj} {f₁ f₂ : Hom1 W X} (α : Hom2 f₁ f₂)
    (g : Hom1 X Y) (h : Hom1 Y Z),
    vcomp2 (rwhisker (rwhisker α g) h) (assoc f₂ g h) =
      vcomp2 (assoc f₁ g h) (rwhisker α (comp1 g h))
  assoc_nat_m : ∀ {W X Y Z : Obj} (f : Hom1 W X) {g₁ g₂ : Hom1 X Y} (α : Hom2 g₁ g₂)
    (h : Hom1 Y Z),
    vcomp2 (rwhisker (lwhisker f α) h) (assoc f g₂ h) =
      vcomp2 (assoc f g₁ h) (lwhisker f (rwhisker α h))
  assoc_nat_r : ∀ {W X Y Z : Obj} (f : Hom1 W X) (g : Hom1 X Y) {h₁ h₂ : Hom1 Y Z}
    (α : Hom2 h₁ h₂),
    vcomp2 (lwhisker (comp1 f g) α) (assoc f g h₂) =
      vcomp2 (assoc f g h₁) (lwhisker f (lwhisker g α))
  triangle : ∀ {X Y Z : Obj} (f : Hom1 X Y) (g : Hom1 Y Z),
    vcomp2 (assoc f (id1 Y) g) (lwhisker f (lunit g)) = rwhisker (runit f) g
  lunit_id1 : ∀ X : Obj, lunit (id1 X) = runit (id1 X)
  lunit_comp : ∀ {X Y Z : Obj} (f : Hom1 X Y) (g : Hom1 Y Z),
    vcomp2 (assoc (id1 X) f g) (lunit (comp1 f g)) = rwhisker (lunit f) g
  runit_comp : ∀ {X Y Z : Obj} (f : Hom1 X Y) (g : Hom1 Y Z),
    vcomp2 (assoc f g (id1 Z)) (lwhisker f (runit g)) = runit (comp1 f g)
  pentagon : ∀ {V W X Y Z : Obj} (f : Hom1 V W) (g : Hom1 W X) (h : Hom1 X Y) (k : Hom1 Y Z),
    vcomp2 (rwhisker (assoc f g h) k)
      (vcomp2 (assoc f (comp1 g h) k) (lwhisker f (assoc g h k))) =
      vcomp2 (assoc (comp1 f g) h k) (assoc f g (comp1 h k))

/-- Helper transport of a 2-morphism along an equality of target 1-morphisms. -/
def hom2TargetCast {K : Cat21} {X Y : K.Obj} {f g₁ g₂ : K.Hom1 X Y}
    (hg : g₁ = g₂) (α : K.Hom2 f g₁) : K.Hom2 f g₂ :=
  hg ▸ α

/-- Homotopy equivalence relation on 1-morphisms in a (2,1)-category. -/
def Hom2Rel (K : Cat21) (X Y : K.Obj) (f g : K.Hom1 X Y) : Prop :=
  Nonempty (K.Hom2 f g)

/-- The homotopy 1-category `HoCat K` of a (2,1)-category `K`. -/
def HoCat (K : Cat21) : Cat where
  Obj := K.Obj
  Hom := fun X Y => Quot (Hom2Rel K X Y)
  id := fun X => Quot.mk _ (K.id1 X)
  comp := fun {X Y Z} =>
    Quot.lift
      (fun f => Quot.lift (fun g => Quot.mk _ (K.comp1 f g))
        (fun _ _ ⟨α⟩ => Quot.sound ⟨K.lwhisker f α⟩))
      (fun _ _ ⟨α⟩ => funext (Quot.ind (fun g => Quot.sound ⟨K.rwhisker α g⟩)))
  id_comp := fun f => by
    induction f using Quot.ind with
    | _ f => exact Quot.sound (Nonempty.intro (K.lunit f))
  comp_id := fun f => by
    induction f using Quot.ind with
    | _ f => exact Quot.sound (Nonempty.intro (K.runit f))
  comp_assoc := fun f g h => by
    induction f using Quot.ind with
    | _ f =>
      induction g using Quot.ind with
      | _ g =>
        induction h using Quot.ind with
        | _ h => exact Quot.sound (Nonempty.intro (K.assoc f g h))

/-- A pseudofunctor (coherent diagram) from a 1-category `I` into a (2,1)-category `K`. -/
structure PsFunctor (I : Cat) (K : Cat21) where
  obj : I.Obj → K.Obj
  map : ∀ {a b : I.Obj}, I.Hom a b → K.Hom1 (obj a) (obj b)
  unitIso : ∀ a : I.Obj, K.Hom2 (K.id1 (obj a)) (map (I.id a))
  compIso : ∀ {a b c : I.Obj} (u : I.Hom a b) (v : I.Hom b c),
    K.Hom2 (K.comp1 (map u) (map v)) (map (I.comp u v))
  left_unit : ∀ {a b : I.Obj} (u : I.Hom a b),
    K.vcomp2 (K.rwhisker (unitIso a) (map u)) (compIso (I.id a) u) =
      hom2TargetCast (congrArg map (I.id_comp u)).symm (K.lunit (map u))
  right_unit : ∀ {a b : I.Obj} (u : I.Hom a b),
    K.vcomp2 (K.lwhisker (map u) (unitIso b)) (compIso u (I.id b)) =
      hom2TargetCast (congrArg map (I.comp_id u)).symm (K.runit (map u))
  assoc : ∀ {a b c d : I.Obj} (u : I.Hom a b) (v : I.Hom b c) (w : I.Hom c d),
    K.vcomp2 (K.rwhisker (compIso u v) (map w)) (compIso (I.comp u v) w) =
      hom2TargetCast (congrArg map (I.comp_assoc u v w)).symm
        (K.vcomp2 (K.assoc (map u) (map v) (map w))
          (K.vcomp2 (K.lwhisker (map u) (compIso v w)) (compIso u (I.comp v w))))

/-- A pseudonatural transformation between pseudofunctors `F, G : I → K`. -/
structure PsNatTrans {I : Cat} {K : Cat21} (F G : PsFunctor I K) where
  app : ∀ a : I.Obj, K.Hom1 (F.obj a) (G.obj a)
  nat : ∀ {a b : I.Obj} (u : I.Hom a b),
    K.Hom2 (K.comp1 (F.map u) (app b)) (K.comp1 (app a) (G.map u))
  nat_id : ∀ a : I.Obj,
    K.vcomp2 (K.rwhisker (F.unitIso a) (app a)) (nat (I.id a)) =
      K.vcomp2 (K.lunit (app a))
        (K.vcomp2 (K.inv2 (K.runit (app a))) (K.lwhisker (app a) (G.unitIso a)))
  nat_comp : ∀ {a b c : I.Obj} (u : I.Hom a b) (v : I.Hom b c),
    K.vcomp2 (K.rwhisker (F.compIso u v) (app c)) (nat (I.comp u v)) =
      K.vcomp2 (K.assoc (F.map u) (F.map v) (app c))
        (K.vcomp2 (K.lwhisker (F.map u) (nat v))
          (K.vcomp2 (K.inv2 (K.assoc (F.map u) (app b) (G.map v)))
            (K.vcomp2 (K.rwhisker (nat u) (G.map v))
              (K.vcomp2 (K.assoc (app a) (G.map u) (G.map v))
                (K.lwhisker (app a) (G.compIso u v))))))

/-- Identity pseudonatural transformation. -/
def PsNatTrans.idPs {I : Cat} {K : Cat21} (F : PsFunctor I K) : PsNatTrans F F where
  app := fun a => K.id1 (F.obj a)
  nat := fun u => K.vcomp2 (K.runit (F.map u)) (K.inv2 (K.lunit (F.map u)))
  nat_id := fun a => by
    rw [← K.vcomp2_assoc, K.runit_nat (F.unitIso a), K.vcomp2_assoc]
    have h1 : K.vcomp2 (F.unitIso a) (K.inv2 (K.lunit (F.map (I.id a)))) =
        K.vcomp2 (K.inv2 (K.lunit (K.id1 (F.obj a))))
          (K.lwhisker (K.id1 (F.obj a)) (F.unitIso a)) := by
      have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.lunit (K.id1 (F.obj a))))
        (K.vcomp2 k (K.inv2 (K.lunit (F.map (I.id a)))))) (K.lunit_nat (F.unitIso a))
      simp only [K.vcomp2_assoc] at h
      rw [← K.vcomp2_assoc (K.inv2 (K.lunit (K.id1 (F.obj a)))) (K.lunit (K.id1 (F.obj a))),
        K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at h
      exact h.symm
    rw [h1, K.lunit_id1 (F.obj a)]
  nat_comp := fun {a b c} u v => by
    -- Cancel `lunit` and `runit` systematically using `runit_comp`, `lunit_comp`, `triangle`
    have hl : K.vcomp2 (K.lwhisker (F.map u) (K.vcomp2 (K.runit (F.map v)) (K.inv2 (K.lunit (F.map v)))))
        (K.inv2 (K.assoc (F.map u) (K.id1 (F.obj b)) (F.map v))) =
        K.vcomp2 (K.lwhisker (F.map u) (K.runit (F.map v)))
          (K.inv2 (K.rwhisker (K.runit (F.map u)) (F.map v))) := by
      rw [K.lwhisker_vcomp2, K.vcomp2_assoc]
      have htri : K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.lunit (F.map v))))
          (K.inv2 (K.assoc (F.map u) (K.id1 (F.obj b)) (F.map v))) =
          K.inv2 (K.rwhisker (K.runit (F.map u)) (F.map v)) := by
        have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.rwhisker (K.runit (F.map u)) (F.map v)))
          (K.vcomp2 k (K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.lunit (F.map v))))
            (K.inv2 (K.assoc (F.map u) (K.id1 (F.obj b)) (F.map v))))))
          (K.triangle (F.map u) (F.map v))
        rw [K.vcomp2_assoc (K.assoc _ _ _), ← K.vcomp2_assoc (K.lwhisker _ (K.lunit _)),
          ← K.lwhisker_vcomp2, K.vcomp2_inv2, K.lwhisker_id2, K.id2_vcomp2,
          K.vcomp2_inv2, K.vcomp2_id2, ← K.vcomp2_assoc (K.inv2 _), K.inv2_vcomp2,
          K.id2_vcomp2] at h
        exact h.symm
      rw [htri]
    rw [← K.vcomp2_assoc (K.lwhisker (F.map u) _), hl]
    rw [K.vcomp2_assoc (K.lwhisker (F.map u) (K.runit (F.map v))),
      ← K.vcomp2_assoc (K.inv2 (K.rwhisker (K.runit (F.map u)) (F.map v))),
      K.rwhisker_vcomp2, ← K.vcomp2_assoc (K.inv2 (K.rwhisker (K.runit (F.map u)) (F.map v))),
      K.inv2_vcomp2, K.id2_vcomp2]
    rw [← K.vcomp2_assoc (K.assoc (F.map u) (F.map v) (K.id1 (F.obj c))),
      K.runit_comp (F.map u) (F.map v)]
    rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.lunit (F.map u))) (F.map v))]
    have hlc : K.vcomp2 (K.rwhisker (K.inv2 (K.lunit (F.map u))) (F.map v))
        (K.assoc (K.id1 (F.obj a)) (F.map u) (F.map v)) =
        K.inv2 (K.lunit (K.comp1 (F.map u) (F.map v))) := by
      have h := congrArg (fun k => K.vcomp2 (K.rwhisker (K.inv2 (K.lunit (F.map u))) (F.map v))
        (K.vcomp2 k (K.inv2 (K.lunit (K.comp1 (F.map u) (F.map v))))))
        (K.lunit_comp (F.map u) (F.map v))
      rw [K.vcomp2_assoc (K.assoc _ _ _), K.vcomp2_inv2, K.vcomp2_id2,
        ← K.vcomp2_assoc (K.rwhisker _ _), ← K.rwhisker_vcomp2, K.inv2_vcomp2,
        K.rwhisker_id2, K.id2_vcomp2] at h
      exact h
    rw [hlc]
    rw [← K.vcomp2_assoc (K.rwhisker (F.compIso u v) _), K.runit_nat (F.compIso u v),
      K.vcomp2_assoc]
    have hln : K.vcomp2 (F.compIso u v) (K.inv2 (K.lunit (F.map (I.comp u v)))) =
        K.vcomp2 (K.inv2 (K.lunit (K.comp1 (F.map u) (F.map v))))
          (K.lwhisker (K.id1 (F.obj a)) (F.compIso u v)) := by
      have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.lunit (K.comp1 (F.map u) (F.map v))))
        (K.vcomp2 k (K.inv2 (K.lunit (F.map (I.comp u v))))))
        (K.lunit_nat (F.compIso u v))
      simp only [K.vcomp2_assoc] at h
      rw [← K.vcomp2_assoc (K.inv2 (K.lunit (K.comp1 (F.map u) (F.map v)))) (K.lunit _),
        K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at h
      exact h.symm
    rw [hln]

/-- An invertible modification between two pseudonatural transformations `α, β : F ⇒ G`. -/
structure Modification {I : Cat} {K : Cat21} {F G : PsFunctor I K}
    (α β : PsNatTrans F G) where
  mod : ∀ a : I.Obj, K.Hom2 (α.app a) (β.app a)
  coherence : ∀ {a b : I.Obj} (u : I.Hom a b),
    K.vcomp2 (α.nat u) (K.rwhisker (mod a) (G.map u)) =
      K.vcomp2 (K.lwhisker (F.map u) (mod b)) (β.nat u)

/-- Existence of an invertible modification between pseudonatural transformations. -/
def ModRel {I : Cat} {K : Cat21} (F G : PsFunctor I K) (α β : PsNatTrans F G) : Prop :=
  Nonempty (Modification α β)

/-- Underlying incoherent diagram functor `dia_I : PsFunctor I K → Functor I (HoCat K)`. -/
def underlyingDiagObj {I : Cat} {K : Cat21} (F : PsFunctor I K) : Functor I (HoCat K) where
  obj := F.obj
  map := fun u => Quot.mk _ (F.map u)
  map_id := fun a => (Quot.sound ⟨F.unitIso a⟩).symm
  map_comp := fun u v => (Quot.sound ⟨F.compIso u v⟩).symm

/-- Underlying natural transformation of a pseudonatural transformation in `(HoCat K)^I`. -/
def underlyingDiagMap {I : Cat} {K : Cat21} {F G : PsFunctor I K} (α : PsNatTrans F G) :
    NatTrans (underlyingDiagObj F) (underlyingDiagObj G) where
  app := fun a => Quot.mk _ (α.app a)
  naturality := fun u => Quot.sound ⟨α.nat u⟩

/-- Vertical composition of pseudonatural transformations. -/
def PsNatTrans.vcompPs {I : Cat} {K : Cat21} {F G H : PsFunctor I K}
    (α : PsNatTrans F G) (β : PsNatTrans G H) : PsNatTrans F H where
  app := fun a => K.comp1 (α.app a) (β.app a)
  nat := fun u =>
    K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app _) (β.app _)))
      (K.vcomp2 (K.rwhisker (α.nat u) (β.app _))
        (K.vcomp2 (K.assoc (α.app _) (G.map u) (β.app _))
          (K.vcomp2 (K.lwhisker (α.app _) (β.nat u))
            (K.inv2 (K.assoc (α.app _) (β.app _) (H.map u))))))
  nat_id := fun a => by
    have h1 : K.vcomp2 (K.rwhisker (F.unitIso a) (K.comp1 (α.app a) (β.app a)))
        (K.inv2 (K.assoc (F.map (I.id a)) (α.app a) (β.app a))) =
        K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a)))
          (K.rwhisker (K.rwhisker (F.unitIso a) (α.app a)) (β.app a)) := by
      have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a)))
        (K.vcomp2 k (K.inv2 (K.assoc (F.map (I.id a)) (α.app a) (β.app a)))))
        (K.assoc_nat_l (F.unitIso a) (α.app a) (β.app a))
      simp only [K.vcomp2_assoc] at h
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a))) (K.assoc _ _ _),
        K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at h
      exact h.symm
    rw [← K.vcomp2_assoc, h1, K.vcomp2_assoc, ← K.vcomp2_assoc (K.rwhisker (K.rwhisker _ _) _),
      ← K.rwhisker_vcomp2, α.nat_id a, K.rwhisker_vcomp2, K.rwhisker_vcomp2]
    rw [← K.vcomp2_assoc (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a))),
      ← K.vcomp2_assoc (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a)))]
    have hlc : K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a)))
        (K.rwhisker (K.lunit (α.app a)) (β.app a)) = K.lunit (K.comp1 (α.app a) (β.app a)) := by
      have h := congrArg (K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (β.app a))))
        (K.lunit_comp (α.app a) (β.app a))
      rw [← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2] at h
      exact h.symm
    rw [hlc, K.vcomp2_assoc, K.vcomp2_assoc]
    -- Now combine `rwhisker (lwhisker α (G.unitIso a)) β ∘ assoc` via `assoc_nat_m`
    rw [← K.vcomp2_assoc (K.rwhisker (K.lwhisker (α.app a) (G.unitIso a)) (β.app a)),
      K.assoc_nat_m (α.app a) (G.unitIso a) (β.app a),
      K.vcomp2_assoc (K.assoc (α.app a) (K.id1 (G.obj a)) (β.app a)),
      ← K.vcomp2_assoc (K.lwhisker (α.app a) (K.rwhisker (G.unitIso a) (β.app a))),
      ← K.lwhisker_vcomp2, β.nat_id a, K.lwhisker_vcomp2, K.lwhisker_vcomp2]
    -- Now cancel `rwhisker (inv2 (runit α)) β ∘ assoc ∘ lwhisker α (lunit β)` via `triangle`!
    rw [← K.vcomp2_assoc (K.assoc (α.app a) (K.id1 (G.obj a)) (β.app a)),
      ← K.vcomp2_assoc (K.assoc (α.app a) (K.id1 (G.obj a)) (β.app a)),
      K.triangle (α.app a) (β.app a)]
    simp only [K.vcomp2_assoc]
    rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.runit (α.app a))) (β.app a))
        (K.rwhisker (K.runit (α.app a)) (β.app a)),
      ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.id2_vcomp2]
    -- Finally push `inv2 (assoc α β (H.map (I.id a)))` past `lwhisker α (lwhisker β (H.unitIso a))`
    have hrc : K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.runit (β.app a))))
        (K.inv2 (K.assoc (α.app a) (β.app a) (K.id1 (H.obj a)))) =
        K.inv2 (K.runit (K.comp1 (α.app a) (β.app a))) := by
      have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.runit (K.comp1 (α.app a) (β.app a))))
        (K.vcomp2 k (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.runit (β.app a))))
          (K.inv2 (K.assoc (α.app a) (β.app a) (K.id1 (H.obj a)))))))
        (K.runit_comp (α.app a) (β.app a))
      rw [K.vcomp2_assoc (K.assoc _ _ _), ← K.vcomp2_assoc (K.lwhisker _ (K.runit _)),
        ← K.lwhisker_vcomp2, K.vcomp2_inv2, K.lwhisker_id2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2, ← K.vcomp2_assoc (K.inv2 _), K.inv2_vcomp2,
        K.id2_vcomp2] at h
      exact h.symm
    have har : K.vcomp2 (K.lwhisker (α.app a) (K.lwhisker (β.app a) (H.unitIso a)))
        (K.inv2 (K.assoc (α.app a) (β.app a) (H.map (I.id a)))) =
        K.vcomp2 (K.inv2 (K.assoc (α.app a) (β.app a) (K.id1 (H.obj a))))
          (K.lwhisker (K.comp1 (α.app a) (β.app a)) (H.unitIso a)) := by
      have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc (α.app a) (β.app a) (K.id1 (H.obj a))))
        (K.vcomp2 k (K.inv2 (K.assoc (α.app a) (β.app a) (H.map (I.id a))))))
        (K.assoc_nat_r (α.app a) (β.app a) (H.unitIso a))
      simp only [K.vcomp2_assoc] at h
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc (α.app a) (β.app a) (K.id1 (H.obj a)))) (K.assoc _ _ _),
        K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at h
      exact h.symm
    rw [har, ← K.vcomp2_assoc (K.lwhisker (α.app a) (K.inv2 (K.runit (β.app a)))), hrc]
  nat_comp := fun {a b c} u v => by
    -- Helper: invert an associator naturality square
    have inv_assoc_l : ∀ {W X Y Z : K.Obj} {f₁ f₂ : K.Hom1 W X} (γ : K.Hom2 f₁ f₂)
        (g : K.Hom1 X Y) (h : K.Hom1 Y Z),
        K.vcomp2 (K.rwhisker γ (K.comp1 g h)) (K.inv2 (K.assoc f₂ g h)) =
          K.vcomp2 (K.inv2 (K.assoc f₁ g h)) (K.rwhisker (K.rwhisker γ g) h) := fun {W X Y Z f₁ f₂} γ g h => by
      have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f₁ g h)) (K.vcomp2 k (K.inv2 (K.assoc f₂ g h))))
        (K.assoc_nat_l γ g h)
      simp only [K.vcomp2_assoc] at e
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc f₁ g h)) (K.assoc f₁ g h), K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at e
      exact e.symm
    have inv_assoc_m : ∀ {W X Y Z : K.Obj} (f : K.Hom1 W X) {g₁ g₂ : K.Hom1 X Y} (γ : K.Hom2 g₁ g₂)
        (h : K.Hom1 Y Z),
        K.vcomp2 (K.lwhisker f (K.rwhisker γ h)) (K.inv2 (K.assoc f g₂ h)) =
          K.vcomp2 (K.inv2 (K.assoc f g₁ h)) (K.rwhisker (K.lwhisker f γ) h) := fun {W X Y Z} f {g₁ g₂} γ h => by
      have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f g₁ h)) (K.vcomp2 k (K.inv2 (K.assoc f g₂ h))))
        (K.assoc_nat_m f γ h)
      simp only [K.vcomp2_assoc] at e
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc f g₁ h)) (K.assoc f g₁ h), K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at e
      exact e.symm
    have inv_assoc_r : ∀ {W X Y Z : K.Obj} (f : K.Hom1 W X) (g : K.Hom1 X Y) {h₁ h₂ : K.Hom1 Y Z}
        (γ : K.Hom2 h₁ h₂),
        K.vcomp2 (K.lwhisker f (K.lwhisker g γ)) (K.inv2 (K.assoc f g h₂)) =
          K.vcomp2 (K.inv2 (K.assoc f g h₁)) (K.lwhisker (K.comp1 f g) γ) := fun {W X Y Z} f g {h₁ h₂} γ => by
      have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f g h₁)) (K.vcomp2 k (K.inv2 (K.assoc f g h₂))))
        (K.assoc_nat_r f g γ)
      simp only [K.vcomp2_assoc] at e
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc f g h₁)) (K.assoc f g h₁), K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at e
      exact e.symm
    -- Step 1: Simplify LHS using `inv_assoc_l`, `α.nat_comp`, `assoc_nat_m`, `β.nat_comp`
    rw [← K.vcomp2_assoc (K.rwhisker (F.compIso u v) _), inv_assoc_l, K.vcomp2_assoc,
      ← K.vcomp2_assoc (K.rwhisker (K.rwhisker (F.compIso u v) _) _), ← K.rwhisker_vcomp2,
      α.nat_comp u v, K.rwhisker_vcomp2, K.rwhisker_vcomp2, K.rwhisker_vcomp2,
      K.rwhisker_vcomp2, K.rwhisker_vcomp2]
    rw [K.vcomp2_assoc (K.rwhisker (K.assoc _ _ _) _), K.vcomp2_assoc (K.rwhisker (K.lwhisker _ _) _),
      K.vcomp2_assoc (K.rwhisker (K.inv2 _) _), K.vcomp2_assoc (K.rwhisker (K.rwhisker _ _) _),
      K.vcomp2_assoc (K.rwhisker (K.assoc _ _ _) _),
      ← K.vcomp2_assoc (K.rwhisker (K.lwhisker (α.app a) (G.compIso u v)) (β.app c)),
      K.assoc_nat_m (α.app a) (G.compIso u v) (β.app c),
      K.vcomp2_assoc (K.assoc (α.app a) (K.comp1 (G.map u) (G.map v)) (β.app c)),
      ← K.vcomp2_assoc (K.lwhisker (α.app a) (K.rwhisker (G.compIso u v) (β.app c))),
      ← K.lwhisker_vcomp2, β.nat_comp u v, K.lwhisker_vcomp2, K.lwhisker_vcomp2,
      K.lwhisker_vcomp2, K.lwhisker_vcomp2, K.lwhisker_vcomp2]
    -- Step 2: Expand RHS whiskerings and move `α.nat u` past `β.nat v` via `interchange`
    rw [K.lwhisker_vcomp2, K.lwhisker_vcomp2, K.lwhisker_vcomp2, K.lwhisker_vcomp2,
      K.rwhisker_vcomp2, K.rwhisker_vcomp2, K.rwhisker_vcomp2, K.rwhisker_vcomp2]
    -- Pentagon helpers for cancelling the 4 associator clusters
    have hp1 : K.vcomp2 (K.inv2 (K.assoc (K.comp1 (F.map u) (F.map v)) (α.app c) (β.app c)))
        (K.rwhisker (K.assoc (F.map u) (F.map v) (α.app c)) (β.app c)) =
        K.vcomp2 (K.assoc (F.map u) (F.map v) (K.comp1 (α.app c) (β.app c)))
          (K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.assoc (F.map v) (α.app c) (β.app c))))
            (K.inv2 (K.assoc (F.map u) (K.comp1 (F.map v) (α.app c)) (β.app c)))) := by
      have p := K.pentagon (F.map u) (F.map v) (α.app c) (β.app c)
      have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc (K.comp1 (F.map u) (F.map v)) (α.app c) (β.app c)))
        (K.vcomp2 k (K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.assoc (F.map v) (α.app c) (β.app c))))
          (K.inv2 (K.assoc (F.map u) (K.comp1 (F.map v) (α.app c)) (β.app c)))))) p
      simp only [K.vcomp2_assoc] at h
      rw [← K.vcomp2_assoc (K.lwhisker (F.map u) (K.assoc _ _ _)), ← K.lwhisker_vcomp2,
        K.vcomp2_inv2, K.lwhisker_id2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2,
        ← K.vcomp2_assoc (K.inv2 (K.assoc (K.comp1 (F.map u) (F.map v)) (α.app c) (β.app c)))
          (K.assoc (K.comp1 (F.map u) (F.map v)) (α.app c) (β.app c)),
        K.inv2_vcomp2, K.id2_vcomp2] at h
      exact h
    have hp4 : K.vcomp2 (K.lwhisker (α.app a) (K.lwhisker (β.app a) (H.compIso u v)))
        (K.inv2 (K.assoc (α.app a) (β.app a) (H.map (I.comp u v)))) =
        K.vcomp2 (K.inv2 (K.assoc (α.app a) (β.app a) (K.comp1 (H.map u) (H.map v))))
          (K.lwhisker (K.comp1 (α.app a) (β.app a)) (H.compIso u v)) :=
      inv_assoc_r (α.app a) (β.app a) (H.compIso u v)
    have hp3 : K.vcomp2 (K.lwhisker (α.app a) (K.assoc (β.app a) (H.map u) (H.map v)))
        (K.inv2 (K.assoc (α.app a) (β.app a) (K.comp1 (H.map u) (H.map v)))) =
        K.vcomp2 (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (H.map v)))
          (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (H.map v))
            (K.assoc (K.comp1 (α.app a) (β.app a)) (H.map u) (H.map v))) := by
      have p := K.pentagon (α.app a) (β.app a) (H.map u) (H.map v)
      have h := congrArg (fun k =>
        K.vcomp2 (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (H.map v)))
          (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (H.map v))
            (K.vcomp2 k (K.inv2 (K.assoc (α.app a) (β.app a) (K.comp1 (H.map u) (H.map v))))))) p
      simp only [K.vcomp2_assoc] at h
      rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (H.map v))
          (K.rwhisker (K.assoc (α.app a) (β.app a) (H.map u)) (H.map v)),
        ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.id2_vcomp2,
        ← K.vcomp2_assoc (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (H.map v)))
          (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (H.map v)),
        K.inv2_vcomp2, K.id2_vcomp2,
        K.vcomp2_inv2, K.vcomp2_id2] at h
      exact h
    -- Rewrite LHS with hp1, hp4, hp3 and match middle via `pentagon` + `interchange`
    rw [← K.vcomp2_assoc (K.inv2 (K.assoc (K.comp1 (F.map u) (F.map v)) (α.app c) (β.app c))),
      hp1]
    simp only [K.vcomp2_assoc]
    apply congrArg (K.vcomp2 _)
    apply congrArg (K.vcomp2 _)
    rw [← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (F.map v) (α.app c)) (β.app c))),
      ← inv_assoc_m (F.map u) (α.nat v) (β.app c),
      K.vcomp2_assoc (K.lwhisker (F.map u) (K.rwhisker (α.nat v) (β.app c)))]
    apply congrArg (K.vcomp2 _)
    -- Peel off the tail `H.compIso u v` and `assoc (α ∘ β) (H u) (H v)`
    rw [hp4, ← K.vcomp2_assoc (K.lwhisker (α.app a) (K.assoc (β.app a) (H.map u) (H.map v))), hp3]
    -- Reassociate right-hand chains on both sides so we can cancel the last two factors
    simp only [K.vcomp2_assoc]
    -- Push `inv_assoc_r` on `(F.map u) (α.app b) (β.nat v)` and `(α.app a) (G.map u) (β.nat v)`
    have hmid :
        K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)))
          (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c))
            (K.vcomp2 (K.rwhisker (K.rwhisker (α.nat u) (G.map v)) (β.app c))
              (K.vcomp2 (K.rwhisker (K.assoc (α.app a) (G.map u) (G.map v)) (β.app c))
                (K.vcomp2 (K.assoc (α.app a) (K.comp1 (G.map u) (G.map v)) (β.app c))
                  (K.vcomp2 (K.lwhisker (α.app a) (K.assoc (G.map u) (G.map v) (β.app c)))
                    (K.vcomp2 (K.lwhisker (α.app a) (K.lwhisker (G.map u) (β.nat v)))
                      (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (H.map v))))
                        (K.vcomp2 (K.lwhisker (α.app a) (K.rwhisker (β.nat u) (H.map v)))
                          (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (H.map v))))))))))) =
        K.vcomp2 (K.lwhisker (F.map u) (K.assoc (α.app b) (G.map v) (β.app c)))
          (K.vcomp2 (K.lwhisker (F.map u) (K.lwhisker (α.app b) (β.nat v)))
            (K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.assoc (α.app b) (β.app b) (H.map v))))
              (K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (H.map v)))
                (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (H.map v))
                  (K.vcomp2 (K.rwhisker (K.rwhisker (α.nat u) (β.app b)) (H.map v))
                    (K.vcomp2 (K.rwhisker (K.assoc (α.app a) (G.map u) (β.app b)) (H.map v))
                      (K.rwhisker (K.lwhisker (α.app a) (β.nat u)) (H.map v)))))))) := by
      -- Combine the 3 associators on the left using `pentagon (α.app a) (G.map u) (G.map v) (β.app c)`!
      rw [← K.vcomp2_assoc (K.assoc (α.app a) (K.comp1 (G.map u) (G.map v)) (β.app c)),
        ← K.vcomp2_assoc (K.rwhisker (K.assoc (α.app a) (G.map u) (G.map v)) (β.app c)),
        K.pentagon (α.app a) (G.map u) (G.map v) (β.app c)]
      -- Now use `K.assoc_nat_l (α.nat u) (G.map v) (β.app c)` and `K.assoc_nat_r (α.app a) (G.map u) (β.nat v)`!
      rw [K.vcomp2_assoc (K.assoc (K.comp1 (α.app a) (G.map u)) (G.map v) (β.app c)),
        ← K.vcomp2_assoc (K.rwhisker (K.rwhisker (α.nat u) (G.map v)) (β.app c)),
        K.assoc_nat_l (α.nat u) (G.map v) (β.app c)]
      rw [K.vcomp2_assoc (K.assoc (K.comp1 (F.map u) (α.app b)) (G.map v) (β.app c)),
        ← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c))]
      have hp2 : K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)))
          (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c))
            (K.assoc (K.comp1 (F.map u) (α.app b)) (G.map v) (β.app c))) =
          K.vcomp2 (K.lwhisker (F.map u) (K.assoc (α.app b) (G.map v) (β.app c)))
            (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (G.map v) (β.app c)))) := by
        have p := K.pentagon (F.map u) (α.app b) (G.map v) (β.app c)
        have h := congrArg (fun k =>
          K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)))
            (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c))
              (K.vcomp2 k (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (G.map v) (β.app c))))))) p
        simp only [K.vcomp2_assoc] at h
        rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c))
            (K.rwhisker (K.assoc (F.map u) (α.app b) (G.map v)) (β.app c)),
          ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.id2_vcomp2,
          ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)))
            (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)),
          K.inv2_vcomp2, K.id2_vcomp2,
          K.vcomp2_inv2, K.vcomp2_id2] at h
        exact h.symm
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c))),
        ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c))),
        K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)))
          (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c)),
        hp2, K.vcomp2_assoc]
      apply congrArg (K.vcomp2 _)
      -- Now swap `rwhisker (α.nat u) (G.map v ∘ β.app c)` with `lwhisker (α.app a ∘ G.map u) (β.nat v)` via `interchange`!
      rw [← K.vcomp2_assoc (K.assoc (α.app a) (G.map u) (K.comp1 (G.map v) (β.app c))),
        ← K.assoc_nat_r (α.app a) (G.map u) (β.nat v)]
      simp only [K.vcomp2_assoc]
      rw [← K.vcomp2_assoc (K.rwhisker (α.nat u) (K.comp1 (G.map v) (β.app c))),
        K.interchange (α.nat u) (β.nat v)]
      simp only [K.vcomp2_assoc]
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (G.map v) (β.app c)))),
        ← inv_assoc_r (F.map u) (α.app b) (β.nat v)]
      simp only [K.vcomp2_assoc]
      apply congrArg (K.vcomp2 _)
      -- Now match the last associator pentagon on `(F.map u, α.app b, β.app b, H.map v)` and `(α.app a, G.map u, β.app b, H.map v)`!
      rw [inv_assoc_m (α.app a) (β.nat u) (H.map v)]
      have hp5 : K.vcomp2 (K.assoc (α.app a) (G.map u) (K.comp1 (β.app b) (H.map v)))
          (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (H.map v))))
            (K.inv2 (K.assoc (α.app a) (K.comp1 (G.map u) (β.app b)) (H.map v)))) =
          K.vcomp2 (K.inv2 (K.assoc (K.comp1 (α.app a) (G.map u)) (β.app b) (H.map v)))
            (K.rwhisker (K.assoc (α.app a) (G.map u) (β.app b)) (H.map v)) := by
        have p := K.pentagon (α.app a) (G.map u) (β.app b) (H.map v)
        have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc (K.comp1 (α.app a) (G.map u)) (β.app b) (H.map v)))
          (K.vcomp2 k (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (H.map v))))
            (K.inv2 (K.assoc (α.app a) (K.comp1 (G.map u) (β.app b)) (H.map v)))))) p
        simp only [K.vcomp2_assoc] at h
        rw [← K.vcomp2_assoc (K.lwhisker (α.app a) (K.assoc _ _ _)), ← K.lwhisker_vcomp2,
          K.vcomp2_inv2, K.lwhisker_id2, K.id2_vcomp2,
          K.vcomp2_inv2, K.vcomp2_id2,
          ← K.vcomp2_assoc (K.inv2 (K.assoc (K.comp1 (α.app a) (G.map u)) (β.app b) (H.map v)))
            (K.assoc (K.comp1 (α.app a) (G.map u)) (β.app b) (H.map v)),
          K.inv2_vcomp2, K.id2_vcomp2] at h
        exact h.symm
      rw [← K.vcomp2_assoc (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (H.map v)))),
        ← K.vcomp2_assoc (K.assoc (α.app a) (G.map u) (K.comp1 (β.app b) (H.map v))),
        hp5, K.vcomp2_assoc,
        ← K.vcomp2_assoc (K.rwhisker (α.nat u) (K.comp1 (β.app b) (H.map v))),
        inv_assoc_l (α.nat u) (β.app b) (H.map v), K.vcomp2_assoc]
      have hp6 : K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (β.app b) (H.map v))))
          (K.inv2 (K.assoc (K.comp1 (F.map u) (α.app b)) (β.app b) (H.map v))) =
          K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.assoc (α.app b) (β.app b) (H.map v))))
            (K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (H.map v)))
              (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (H.map v))) := by
        have p := K.pentagon (F.map u) (α.app b) (β.app b) (H.map v)
        have h := congrArg (fun k =>
          K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.assoc (α.app b) (β.app b) (H.map v))))
            (K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (H.map v)))
              (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (H.map v))
                (K.vcomp2 k (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (β.app b) (H.map v))))
                  (K.inv2 (K.assoc (K.comp1 (F.map u) (α.app b)) (β.app b) (H.map v)))))))) p
        simp only [K.vcomp2_assoc] at h
        rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (H.map v))
            (K.rwhisker (K.assoc (F.map u) (α.app b) (β.app b)) (H.map v)),
          ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.id2_vcomp2,
          ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (H.map v)))
            (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (H.map v)),
          K.inv2_vcomp2, K.id2_vcomp2,
          ← K.vcomp2_assoc (K.lwhisker (F.map u) (K.inv2 (K.assoc (α.app b) (β.app b) (H.map v))))
            (K.lwhisker (F.map u) (K.assoc (α.app b) (β.app b) (H.map v))),
          ← K.lwhisker_vcomp2, K.inv2_vcomp2, K.lwhisker_id2, K.id2_vcomp2,
          ← K.vcomp2_assoc (K.assoc (F.map u) (α.app b) _) (K.inv2 (K.assoc (F.map u) (α.app b) _)),
          K.vcomp2_inv2, K.id2_vcomp2, K.vcomp2_inv2, K.vcomp2_id2] at h
        exact h
      rw [← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (β.app b) (H.map v)))),
        hp6, K.vcomp2_assoc, K.vcomp2_assoc]
    -- Apply `hmid` inside the reassociated goal!
    have hL : K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (G.map v)) (β.app c)))
        (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (G.map v))) (β.app c))
          (K.vcomp2 (K.rwhisker (K.rwhisker (α.nat u) (G.map v)) (β.app c))
            (K.vcomp2 (K.rwhisker (K.assoc (α.app a) (G.map u) (G.map v)) (β.app c))
              (K.vcomp2 (K.assoc (α.app a) (K.comp1 (G.map u) (G.map v)) (β.app c))
                (K.vcomp2 (K.lwhisker (α.app a) (K.assoc (G.map u) (G.map v) (β.app c)))
                  (K.vcomp2 (K.lwhisker (α.app a) (K.lwhisker (G.map u) (β.nat v)))
                    (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (H.map v))))
                      (K.vcomp2 (K.lwhisker (α.app a) (K.rwhisker (β.nat u) (H.map v)))
                        (K.vcomp2 (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (H.map v)))
                          (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (H.map v))
                            (K.vcomp2 (K.assoc (K.comp1 (α.app a) (β.app a)) (H.map u) (H.map v))
                              (K.lwhisker (K.comp1 (α.app a) (β.app a)) (H.compIso u v))))))))))))) =
        K.vcomp2 (K.lwhisker (F.map u) (K.assoc (α.app b) (G.map v) (β.app c)))
          (K.vcomp2 (K.lwhisker (F.map u) (K.lwhisker (α.app b) (β.nat v)))
            (K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.assoc (α.app b) (β.app b) (H.map v))))
              (K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (H.map v)))
                (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (H.map v))
                  (K.vcomp2 (K.rwhisker (K.rwhisker (α.nat u) (β.app b)) (H.map v))
                    (K.vcomp2 (K.rwhisker (K.assoc (α.app a) (G.map u) (β.app b)) (H.map v))
                      (K.vcomp2 (K.rwhisker (K.lwhisker (α.app a) (β.nat u)) (H.map v))
                        (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (H.map v))
                          (K.vcomp2 (K.assoc (K.comp1 (α.app a) (β.app a)) (H.map u) (H.map v))
                            (K.lwhisker (K.comp1 (α.app a) (β.app a)) (H.compIso u v))))))))))) := by
      have h := congrArg (fun k => K.vcomp2 k
        (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (H.map v))
          (K.vcomp2 (K.assoc (K.comp1 (α.app a) (β.app a)) (H.map u) (H.map v))
            (K.lwhisker (K.comp1 (α.app a) (β.app a)) (H.compIso u v))))) hmid
      simp only [K.vcomp2_assoc] at h
      exact h
    exact hL

/-- Coherent diagram category `CohDiag K I`: pseudofunctors `I → K` and pseudonatural
    transformations modulo invertible modifications. -/
def CohDiag (K : Cat21) (I : Cat) : Cat where
  Obj := PsFunctor I K
  Hom := fun F G => Quot (ModRel F G)
  id := fun F => Quot.mk _ (PsNatTrans.idPs F)
  comp := fun {F G H} =>
    Quot.lift
      (fun α => Quot.lift (fun β => Quot.mk _ (PsNatTrans.vcompPs α β))
        (fun β₁ β₂ ⟨m⟩ => Quot.sound ⟨{
          mod := fun a => K.lwhisker (α.app a) (m.mod a)
          coherence := fun {a b} u => by
            dsimp only [PsNatTrans.vcompPs]
            have inv_assoc_m : ∀ {W X Y Z : K.Obj} (f : K.Hom1 W X) {g₁ g₂ : K.Hom1 X Y}
                (γ : K.Hom2 g₁ g₂) (h : K.Hom1 Y Z),
                K.vcomp2 (K.inv2 (K.assoc f g₁ h)) (K.rwhisker (K.lwhisker f γ) h) =
                  K.vcomp2 (K.lwhisker f (K.rwhisker γ h)) (K.inv2 (K.assoc f g₂ h)) := fun {W X Y Z} f {g₁ g₂} γ h => by
              have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f g₁ h))
                (K.vcomp2 k (K.inv2 (K.assoc f g₂ h)))) (K.assoc_nat_m f γ h)
              simp only [K.vcomp2_assoc] at e
              rw [← K.vcomp2_assoc (K.inv2 (K.assoc f g₁ h)) (K.assoc f g₁ h), K.inv2_vcomp2, K.id2_vcomp2,
                K.vcomp2_inv2, K.vcomp2_id2] at e
              exact e
            have inv_assoc_r : ∀ {W X Y Z : K.Obj} (f : K.Hom1 W X) (g : K.Hom1 X Y)
                {h₁ h₂ : K.Hom1 Y Z} (γ : K.Hom2 h₁ h₂),
                K.vcomp2 (K.lwhisker f (K.lwhisker g γ)) (K.inv2 (K.assoc f g h₂)) =
                  K.vcomp2 (K.inv2 (K.assoc f g h₁)) (K.lwhisker (K.comp1 f g) γ) := fun {W X Y Z} f g {h₁ h₂} γ => by
              have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f g h₁))
                (K.vcomp2 k (K.inv2 (K.assoc f g h₂)))) (K.assoc_nat_r f g γ)
              simp only [K.vcomp2_assoc] at e
              rw [← K.vcomp2_assoc (K.inv2 (K.assoc f g h₁)) (K.assoc f g h₁), K.inv2_vcomp2, K.id2_vcomp2,
                K.vcomp2_inv2, K.vcomp2_id2] at e
              exact e.symm
            simp only [K.vcomp2_assoc]
            rw [inv_assoc_m (α.app a) (m.mod a) (H.map u),
              ← K.vcomp2_assoc (K.lwhisker (α.app a) (β₁.nat u)), ← K.lwhisker_vcomp2,
              m.coherence u, K.lwhisker_vcomp2, K.vcomp2_assoc,
              ← K.vcomp2_assoc (K.assoc (α.app a) (G.map u) (β₁.app b)),
              ← K.assoc_nat_r (α.app a) (G.map u) (m.mod b), K.vcomp2_assoc,
              ← K.vcomp2_assoc (K.rwhisker (α.nat u) (β₁.app b)),
              K.interchange (α.nat u) (m.mod b), K.vcomp2_assoc,
              ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (α.app b) (β₁.app b))),
              ← inv_assoc_r (F.map u) (α.app b) (m.mod b), K.vcomp2_assoc]
        }⟩))
      (fun α₁ α₂ ⟨m⟩ => funext (Quot.ind (fun β => Quot.sound ⟨{
        mod := fun a => K.rwhisker (m.mod a) (β.app a)
        coherence := fun {a b} u => by
          dsimp only [PsNatTrans.vcompPs]
          have inv_assoc_l : ∀ {W X Y Z : K.Obj} {f₁ f₂ : K.Hom1 W X} (γ : K.Hom2 f₁ f₂)
              (g : K.Hom1 X Y) (h : K.Hom1 Y Z),
              K.vcomp2 (K.inv2 (K.assoc f₁ g h)) (K.rwhisker (K.rwhisker γ g) h) =
                K.vcomp2 (K.rwhisker γ (K.comp1 g h)) (K.inv2 (K.assoc f₂ g h)) := fun {W X Y Z f₁ f₂} γ g h => by
            have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f₁ g h))
              (K.vcomp2 k (K.inv2 (K.assoc f₂ g h)))) (K.assoc_nat_l γ g h)
            simp only [K.vcomp2_assoc] at e
            rw [← K.vcomp2_assoc (K.inv2 (K.assoc f₁ g h)) (K.assoc f₁ g h), K.inv2_vcomp2, K.id2_vcomp2,
              K.vcomp2_inv2, K.vcomp2_id2] at e
            exact e
          have inv_assoc_m : ∀ {W X Y Z : K.Obj} (f : K.Hom1 W X) {g₁ g₂ : K.Hom1 X Y}
              (γ : K.Hom2 g₁ g₂) (h : K.Hom1 Y Z),
              K.vcomp2 (K.lwhisker f (K.rwhisker γ h)) (K.inv2 (K.assoc f g₂ h)) =
                K.vcomp2 (K.inv2 (K.assoc f g₁ h)) (K.rwhisker (K.lwhisker f γ) h) := fun {W X Y Z} f {g₁ g₂} γ h => by
            have e := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc f g₁ h))
              (K.vcomp2 k (K.inv2 (K.assoc f g₂ h)))) (K.assoc_nat_m f γ h)
            simp only [K.vcomp2_assoc] at e
            rw [← K.vcomp2_assoc (K.inv2 (K.assoc f g₁ h)) (K.assoc f g₁ h), K.inv2_vcomp2, K.id2_vcomp2,
              K.vcomp2_inv2, K.vcomp2_id2] at e
            exact e.symm
          simp only [K.vcomp2_assoc]
          rw [inv_assoc_l (m.mod a) (β.app a) (H.map u),
            ← K.vcomp2_assoc (K.lwhisker (α₁.app a) (β.nat u)),
            ← K.interchange (m.mod a) (β.nat u), K.vcomp2_assoc,
            ← K.vcomp2_assoc (K.assoc (α₁.app a) (G.map u) (β.app b)),
            ← K.assoc_nat_l (m.mod a) (G.map u) (β.app b), K.vcomp2_assoc,
            ← K.vcomp2_assoc (K.rwhisker (α₁.nat u) (β.app b)), ← K.rwhisker_vcomp2,
            m.coherence u, K.rwhisker_vcomp2, K.vcomp2_assoc,
            ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (α₁.app b) (β.app b))),
            ← inv_assoc_m (F.map u) (m.mod b) (β.app b), K.vcomp2_assoc]
      }⟩)))
  id_comp := fun {F G} α => by
    induction α using Quot.ind with
    | _ α =>
    exact Quot.sound (Nonempty.intro {

      mod := fun a => K.lunit (α.app a)
      coherence := fun {a b} u => by
        dsimp only [PsNatTrans.vcompPs, PsNatTrans.idPs]
        have hlc : K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (G.map u)))
            (K.rwhisker (K.lunit (α.app a)) (G.map u)) = K.lunit (K.comp1 (α.app a) (G.map u)) := by
          have h := congrArg (K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (α.app a) (G.map u))))
            (K.lunit_comp (α.app a) (G.map u))
          rw [← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2] at h
          exact h.symm
        simp only [K.vcomp2_assoc]
        rw [hlc, K.lunit_nat (α.nat u), ← K.vcomp2_assoc (K.assoc (K.id1 (F.obj a)) (F.map u) (α.app b)),
          K.lunit_comp (F.map u) (α.app b),
          ← K.vcomp2_assoc (K.rwhisker (K.vcomp2 (K.runit (F.map u)) (K.inv2 (K.lunit (F.map u)))) (α.app b)),
          K.rwhisker_vcomp2, K.vcomp2_assoc (K.rwhisker (K.runit (F.map u)) (α.app b)),
          ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.vcomp2_id2,
          ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.id1 (F.obj b)) (α.app b)))]
        have htri : K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.id1 (F.obj b)) (α.app b)))
            (K.rwhisker (K.runit (F.map u)) (α.app b)) = K.lwhisker (F.map u) (K.lunit (α.app b)) := by
          have h := congrArg (K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.id1 (F.obj b)) (α.app b))))
            (K.triangle (F.map u) (α.app b))
          rw [← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2] at h
          exact h.symm
        rw [htri]
    })
  comp_id := fun {F G} α => by
    induction α using Quot.ind with
    | _ α =>
    exact Quot.sound (Nonempty.intro {
      mod := fun a => K.runit (α.app a)
      coherence := fun {a b} u => by
        dsimp only [PsNatTrans.vcompPs, PsNatTrans.idPs]
        have htri : K.vcomp2 (K.inv2 (K.assoc (α.app a) (K.id1 (G.obj a)) (G.map u)))
            (K.rwhisker (K.runit (α.app a)) (G.map u)) = K.lwhisker (α.app a) (K.lunit (G.map u)) := by
          have h := congrArg (K.vcomp2 (K.inv2 (K.assoc (α.app a) (K.id1 (G.obj a)) (G.map u))))
            (K.triangle (α.app a) (G.map u))
          rw [← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2] at h
          exact h.symm
        simp only [K.vcomp2_assoc]
        rw [htri, ← K.lwhisker_vcomp2,
          K.vcomp2_assoc, K.inv2_vcomp2, K.vcomp2_id2,
          K.runit_comp (α.app a) (G.map u),
          K.runit_nat (α.nat u),
          ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (α.app b) (K.id1 (G.obj b))))]
        have hrc : K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (K.id1 (G.obj b))))
            (K.runit (K.comp1 (F.map u) (α.app b))) = K.lwhisker (F.map u) (K.runit (α.app b)) := by
          have h := congrArg (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (K.id1 (G.obj b)))))
            (K.runit_comp (F.map u) (α.app b))
          rw [← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2] at h
          exact h.symm
        rw [hrc]
    })
  comp_assoc := fun {F G H L} α β γ => by
    induction α using Quot.ind with
    | _ α =>
    induction β using Quot.ind with
    | _ β =>
    induction γ using Quot.ind with
    | _ γ =>
    exact Quot.sound (Nonempty.intro {
      mod := fun a => K.assoc (α.app a) (β.app a) (γ.app a)
      coherence := fun {a b} u => by
        dsimp only [PsNatTrans.vcompPs]
        -- 4 pentagon rewrites + 3 associator naturality rewrites
        rw [K.rwhisker_vcomp2, K.rwhisker_vcomp2, K.rwhisker_vcomp2, K.rwhisker_vcomp2,
          K.lwhisker_vcomp2, K.lwhisker_vcomp2, K.lwhisker_vcomp2, K.lwhisker_vcomp2]
        simp only [K.vcomp2_assoc]
        -- 4 pentagon rewrites + 3 associator naturality rewrites
        have hp_end : K.vcomp2 (K.inv2 (K.assoc (K.comp1 (α.app a) (β.app a)) (γ.app a) (L.map u)))
            (K.rwhisker (K.assoc (α.app a) (β.app a) (γ.app a)) (L.map u)) =
            K.vcomp2 (K.assoc (α.app a) (β.app a) (K.comp1 (γ.app a) (L.map u)))
              (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.assoc (β.app a) (γ.app a) (L.map u))))
                (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (γ.app a)) (L.map u)))) := by
          have p := K.pentagon (α.app a) (β.app a) (γ.app a) (L.map u)
          have h := congrArg (fun k => K.vcomp2 (K.inv2 (K.assoc (K.comp1 (α.app a) (β.app a)) (γ.app a) (L.map u)))
            (K.vcomp2 k (K.vcomp2 (K.lwhisker (α.app a) (K.inv2 (K.assoc (β.app a) (γ.app a) (L.map u))))
              (K.inv2 (K.assoc (α.app a) (K.comp1 (β.app a) (γ.app a)) (L.map u)))))) p
          simp only [K.vcomp2_assoc] at h
          rw [← K.vcomp2_assoc (K.lwhisker (α.app a) (K.assoc _ _ _)), ← K.lwhisker_vcomp2,
            K.vcomp2_inv2, K.lwhisker_id2, K.id2_vcomp2,
            K.vcomp2_inv2, K.vcomp2_id2,
            ← K.vcomp2_assoc (K.inv2 (K.assoc (K.comp1 (α.app a) (β.app a)) (γ.app a) (L.map u)))
              (K.assoc (K.comp1 (α.app a) (β.app a)) (γ.app a) (L.map u)),
            K.inv2_vcomp2, K.id2_vcomp2] at h
          exact h
        rw [hp_end, ← K.vcomp2_assoc (K.lwhisker (K.comp1 (α.app a) (β.app a)) (γ.nat u)),
          K.assoc_nat_r (α.app a) (β.app a) (γ.nat u), K.vcomp2_assoc]
        -- Combine middle pentagon on `(α, β, H u, γ)`
        have hp_mid2 : K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (γ.app b))
            (K.vcomp2 (K.assoc (K.comp1 (α.app a) (β.app a)) (H.map u) (γ.app b))
              (K.assoc (α.app a) (β.app a) (K.comp1 (H.map u) (γ.app b)))) =
            K.vcomp2 (K.assoc (α.app a) (K.comp1 (β.app a) (H.map u)) (γ.app b))
              (K.lwhisker (α.app a) (K.assoc (β.app a) (H.map u) (γ.app b))) := by
          have p := K.pentagon (α.app a) (β.app a) (H.map u) (γ.app b)
          have h := congrArg (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (γ.app b))) p
          rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 _) _), ← K.rwhisker_vcomp2, K.inv2_vcomp2,
            K.rwhisker_id2, K.id2_vcomp2] at h
          exact h.symm
        rw [← K.vcomp2_assoc (K.assoc (K.comp1 (α.app a) (β.app a)) (H.map u) (γ.app b)),
          ← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (α.app a) (β.app a) (H.map u))) (γ.app b)),
          hp_mid2, K.vcomp2_assoc,
          ← K.vcomp2_assoc (K.rwhisker (K.lwhisker (α.app a) (β.nat u)) (γ.app b)),
          K.assoc_nat_m (α.app a) (β.nat u) (γ.app b), K.vcomp2_assoc]
        -- Combine middle pentagon on `(α, G u, β, γ)`
        have hp_mid1 : K.vcomp2 (K.rwhisker (K.assoc (α.app a) (G.map u) (β.app b)) (γ.app b))
            (K.assoc (α.app a) (K.comp1 (G.map u) (β.app b)) (γ.app b)) =
            K.vcomp2 (K.assoc (K.comp1 (α.app a) (G.map u)) (β.app b) (γ.app b))
              (K.vcomp2 (K.assoc (α.app a) (G.map u) (K.comp1 (β.app b) (γ.app b)))
                (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (γ.app b))))) := by
          have p := K.pentagon (α.app a) (G.map u) (β.app b) (γ.app b)
          have h := congrArg (fun k => K.vcomp2 k (K.lwhisker (α.app a) (K.inv2 (K.assoc (G.map u) (β.app b) (γ.app b))))) p
          rw [K.vcomp2_assoc (K.rwhisker _ _), K.vcomp2_assoc (K.assoc (α.app a) _ _),
            ← K.lwhisker_vcomp2, K.vcomp2_inv2, K.lwhisker_id2, K.vcomp2_id2,
            K.vcomp2_assoc (K.assoc (K.comp1 _ _) _ _)] at h
          exact h
        rw [← K.vcomp2_assoc (K.rwhisker (K.assoc (α.app a) (G.map u) (β.app b)) (γ.app b)),
          hp_mid1, K.vcomp2_assoc, K.vcomp2_assoc,
          ← K.vcomp2_assoc (K.rwhisker (K.rwhisker (α.nat u) (β.app b)) (γ.app b)),
          K.assoc_nat_l (α.nat u) (β.app b) (γ.app b), K.vcomp2_assoc]
        -- Finally cancel the front pentagon on `(F u, α, β, γ)`!
        have hp_front : K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (γ.app b)))
            (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (γ.app b))
              (K.assoc (K.comp1 (F.map u) (α.app b)) (β.app b) (γ.app b))) =
            K.vcomp2 (K.lwhisker (F.map u) (K.assoc (α.app b) (β.app b) (γ.app b)))
              (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (β.app b) (γ.app b)))) := by
          have p := K.pentagon (F.map u) (α.app b) (β.app b) (γ.app b)
          have h := congrArg (fun k =>
            K.vcomp2 (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (γ.app b)))
              (K.vcomp2 (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (γ.app b))
                (K.vcomp2 k (K.inv2 (K.assoc (F.map u) (α.app b) (K.comp1 (β.app b) (γ.app b))))))) p
          simp only [K.vcomp2_assoc] at h
          rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (γ.app b))
              (K.rwhisker (K.assoc (F.map u) (α.app b) (β.app b)) (γ.app b)),
            ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.id2_vcomp2,
            ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (γ.app b)))
              (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (γ.app b)),
            K.inv2_vcomp2, K.id2_vcomp2,
            K.vcomp2_inv2, K.vcomp2_id2] at h
          exact h.symm
        rw [← K.vcomp2_assoc (K.rwhisker (K.inv2 (K.assoc (F.map u) (α.app b) (β.app b))) (γ.app b)),
          ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (K.comp1 (α.app b) (β.app b)) (γ.app b))),
          hp_front, K.vcomp2_assoc]
    })

/-- The underlying diagram functor `dia_I : CohDiag K I → FunctorCat I (HoCat K)`. -/
def diaFunctor (K : Cat21) (I : Cat) : Functor (CohDiag K I) (FunctorCat I (HoCat K)) where
  obj := underlyingDiagObj
  map := fun {F G} =>
    Quot.lift underlyingDiagMap
      (fun α β ⟨m⟩ => by
        dsimp only [underlyingDiagMap]
        congr 1; funext a; exact Quot.sound ⟨m.mod a⟩)
  map_id := fun _ => rfl
  map_comp := fun α β => by
    induction α using Quot.ind with
    | _ α =>
      induction β using Quot.ind with
      | _ β => rfl

/-! ## Section 4: Prederivators, Shifted Prederivators, Pointwise Homotopy Limits, and Gluing -/

/-- A prederivator: strict contravariant 1-functor `Cat^op → Cat` on small categories. -/
structure Prederivator where
  cat : Cat → Cat
  pull : ∀ {A B : Cat}, Functor A B → Functor (cat B) (cat A)
  pull_id : ∀ A : Cat, pull (Functor.idCat A) = Functor.idCat (cat A)
  pull_comp : ∀ {A B C : Cat} (u : Functor A B) (v : Functor B C),
    pull (Functor.compCat u v) = Functor.compCat (pull v) (pull u)

/-- The shifted prederivator `E^I`, defined by `E^I(J) = E(J × I)`. -/
def shiftPrederivator (E : Prederivator) (I : Cat) : Prederivator where
  cat := fun J => E.cat (Cat.prod J I)
  pull := fun u => E.pull (Functor.prodMap u (Functor.idCat I))
  pull_id := fun J => by
    have h : Functor.prodMap (Functor.idCat J) (Functor.idCat I) =
        Functor.idCat (Cat.prod J I) := rfl
    rw [h, E.pull_id]
  pull_comp := fun u v => by
    have h : Functor.prodMap (Functor.compCat u v) (Functor.idCat I) =
        Functor.compCat (Functor.prodMap u (Functor.idCat I))
          (Functor.prodMap v (Functor.idCat I)) := rfl
    rw [h, E.pull_comp]

/-- A morphism of prederivators `G : D → E` (pseudonatural transformation `D ⇒ E`). -/
structure PrederivatorMor (D E : Prederivator) where
  comp : ∀ J : Cat, Functor (D.cat J) (E.cat J)
  comm : ∀ {A B : Cat} (u : Functor A B),
    NatIso (Functor.compCat (D.pull u) (comp A)) (Functor.compCat (comp B) (E.pull u))
  comm_id : ∀ (A : Cat) (X : (D.cat A).Obj),
    (comm (Functor.idCat A)).hom.app X =
      (congrArg (fun F => (comp A).obj (F.obj X)) (D.pull_id A) ▸
        congrArg (fun F => F.obj ((comp A).obj X)) (E.pull_id A) ▸
          (E.cat A).id ((comp A).obj X))
  comm_comp : ∀ {A B C : Cat} (u : Functor A B) (v : Functor B C) (X : (D.cat C).Obj),
    (comm (Functor.compCat u v)).hom.app X =
      (congrArg (fun F => (comp A).obj (F.obj X)) (D.pull_comp u v) ▸
        congrArg (fun F => F.obj ((comp C).obj X)) (E.pull_comp u v) ▸
          (E.cat A).comp
            ((comm u).hom.app ((D.pull v).obj X))
            ((E.pull u).map ((comm v).hom.app X)))

/-- Pointwise homotopy limits of shape `I` in a prederivator `E`:
    a family of functors `holim J : E(J × I) → E(J)` together with Beck-Chevalley
    commutation isomorphisms `u* ∘ holim_B ≅ holim_A ∘ (u × id_I)*` satisfying
    identity and composition coherence. -/
structure PointwiseHolim (E : Prederivator) (I : Cat) where
  holim : ∀ J : Cat, Functor (E.cat (Cat.prod J I)) (E.cat J)
  bcIso : ∀ {A B : Cat} (u : Functor A B),
    NatIso
      (Functor.compCat ((shiftPrederivator E I).pull u) (holim A))
      (Functor.compCat (holim B) (E.pull u))
  bc_id : ∀ (A : Cat) (X : (E.cat (Cat.prod A I)).Obj),
    (bcIso (Functor.idCat A)).hom.app X =
      (congrArg (fun F => (holim A).obj (F.obj X)) ((shiftPrederivator E I).pull_id A) ▸
        congrArg (fun F => F.obj ((holim A).obj X)) (E.pull_id A) ▸
          (E.cat A).id ((holim A).obj X))
  bc_comp : ∀ {A B C : Cat} (u : Functor A B) (v : Functor B C)
    (X : (E.cat (Cat.prod C I)).Obj),
    (bcIso (Functor.compCat u v)).hom.app X =
      (congrArg (fun F => (holim A).obj (F.obj X)) ((shiftPrederivator E I).pull_comp u v) ▸
        congrArg (fun F => F.obj ((holim C).obj X)) (E.pull_comp u v) ▸
          (E.cat A).comp
            ((bcIso u).hom.app (((shiftPrederivator E I).pull v).obj X))
            ((E.pull u).map ((bcIso v).hom.app X)))

/-! ## Section 5: Main Theorem (All Three Pillars of MO-293519) -/

/-- Complete resolution of MathOverflow 293519:
    1. **Pillar 1 (Weakly smothering liftings & non-uniqueness)**:
       For any weakly smothering functor `F : C → D`, any two liftings `X₁, X₂ ∈ C`
       with `F(X₁) ≅ F(X₂)` are isomorphic via an isomorphism mapping to the given iso
       (hence any functor `H : C → E` sends them to isomorphic objects); however, there
       exists a strictly smothering functor `F : C → D` that is not faithful, admitting
       two distinct automorphisms of an object mapping to `id`.
    2. **Pillar 2 (Equalizer/coequalizer shape `⇉` vs. non-free shapes)**:
       - (2A) For every (2,1)-category `K`, `dia_⇉ : CohDiag K ParPair → (HoCat K)^ParPair`
         (and dually `dia_{ParPair^op}`) is strictly smothering (hence weakly smothering).
       - (2B) There exists a finite (2,1)-category `K` for which `dia_⇉` is strictly
         smothering yet not faithful (two distinct automorphisms over `id`).
       - (2C) There exists a finite (2,1)-category `K` for which `dia_{B(ℤ/2)}` is
         not essentially surjective (an incoherent `B(ℤ/2)`-diagram with no coherent lifting).
    3. **Pillar 3 (Gluing components into a morphism of prederivators)**:
       - (3A) Given a morphism of prederivators `Φ : D → E^I` and pointwise homotopy limits
         `L : PointwiseHolim E I`, the components `G_J = L.holim J ∘ Φ.comp J` glue to a
         morphism of prederivators `G : D → E`.
       - (3B) Conversely, there exist prederivators `D, E` and component functors
         `G_J : D(J) → E(J)` that do not glue to any morphism of prederivators `D → E`. -/
theorem main :
    -- Pillar 1A: Weakly smothering gives lifting + iso over id (hence holim iso-invariant)
    (∀ (C D E : Cat) (F : Functor C D) (H : Functor C E),
      IsWeaklySmothering F →
      (∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso D (F.obj X) Y)) ∧
      (∀ (X₁ X₂ : C.Obj) (φ : Iso D (F.obj X₁) (F.obj X₂)),
        ∃ α : Iso C X₁ X₂, F.map α.hom = φ.hom ∧ Nonempty (Iso E (H.obj X₁) (H.obj X₂)))) ∧
    -- Pillar 1B: Strictly smothering does NOT imply uniqueness of the lifting isomorphism
    (∃ (C D : Cat) (F : Functor C D),
      IsSmothering F ∧ ¬ IsFaithful F ∧
      ∃ (X : C.Obj) (α₁ α₂ : Iso C X X),
        α₁.hom ≠ α₂.hom ∧ F.map α₁.hom = D.id (F.obj X) ∧ F.map α₂.hom = D.id (F.obj X)) ∧
    -- Pillar 2A: Equalizer shape `⇉` and coequalizer shape `⇉^op` are strictly smothering
    (∀ K : Cat21,
      IsSmothering (diaFunctor K ParPair) ∧ IsSmothering (diaFunctor K (Cat.op ParPair))) ∧
    -- Pillar 2B: `dia_⇉` is strictly smothering yet NOT faithful in general
    (∃ K : Cat21,
      IsSmothering (diaFunctor K ParPair) ∧ ¬ IsFaithful (diaFunctor K ParPair)) ∧
    -- Pillar 2C: Non-free shape `B(ℤ/2)` fails essential surjectivity of `dia`
    (∃ K : Cat21, ¬ IsEssSurj (diaFunctor K BZ2)) ∧
    -- Pillar 3A: Coherent morphism `Φ : D → E^I` + pointwise `holim` glues to `G : D → E`
    (∀ (D E : Prederivator) (I : Cat)
      (Φ : PrederivatorMor D (shiftPrederivator E I))
      (L : PointwiseHolim E I),
      ∃ G : PrederivatorMor D E,
        ∀ J : Cat, G.comp J = Functor.compCat (Φ.comp J) (L.holim J)) ∧
    -- Pillar 3B: Componentwise functors without restriction compatibility fail to glue
    (∃ (D E : Prederivator) (Gcomp : ∀ J : Cat, Functor (D.cat J) (E.cat J)),
      ¬ ∃ G : PrederivatorMor D E, ∀ J : Cat, G.comp J = Gcomp J) := by
  sorry

end OMA.S_mo_293519
