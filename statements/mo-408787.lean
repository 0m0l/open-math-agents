import Mathlib.Logic.Equiv.Defs

/-
Formalization of MathOverflow 408787:
"Calculation of the homotopy colimit of a diagram of spaces"
Reference: https://mathoverflow.net/questions/408787

For a small category I and the model category V = Gpd of small groupoids
(modeling homotopy 1-types, where weak equivalences are equivalences of
groupoids, projective trivial fibrations are objectwise surjective-on-objects
fully faithful functors, and coends int^{i in I} X(i) x D(i) are constructed
explicitly as quotient groupoids), we characterize the diagrams D : I^op -> Gpd
such that the coend int^{i in I} X(i) x D(i) computes hocolim_I X:

(1) Necessity (Co-Yoneda Criterion): for every small category I, every diagram
    D : I^op -> Gpd, and every i in I, the coend int^j I(i, j) x D(j) with the
    discrete representable diagram I(i, -) is canonically isomorphic (hence
    equivalent) to D(i). Thus computing hocolim on representables forces D to
    be objectwise contractible (D(i) ~ 1 for every i in I).
(2) Sufficiency & Uniqueness (Projective Cofibrant Replacement Theorem): for
    every small category I and any two diagrams D1, D2 : I^op -> Gpd that are
    projective cofibrant and objectwise contractible, D1 and D2 are homotopy
    equivalent in [I^op, Gpd] and induce an equivalence of groupoids
    int^i X(i) x D1(i) ~ int^i X(i) x D2(i) for EVERY diagram X : I -> Gpd.
(3) Positive Witness (Span / Suspension): on the span category I = (b <- a -> c),
    there exists a projective cofibrant, objectwise contractible diagram
    D_bar : I^op -> Gpd and a diagram X : I -> Gpd (the S^0 suspension span)
    whose coend int^i X(i) x D_bar(i) is NOT contractible (carrying a genuine
    non-trivial loop of S^1).
(4) Negative Witness (Objectwise Contractibility Alone Fails): on the same
    span category I and same diagram X, the constant terminal diagram
    D_* : I^op -> Gpd is objectwise contractible, yet D_* is NOT projective
    cofibrant, its coend int^i X(i) x D_*(i) IS contractible, and therefore
    int^i X(i) x D_*(i) is NOT equivalent to int^i X(i) x D_bar(i).
-/

namespace OMA.S_mo_408787

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b} (u : Hom a b), comp (id b) u = u
  comp_id : ∀ {a b} (u : Hom a b), comp u (id a) = u
  comp_assoc : ∀ {a b c d} (w : Hom c d) (v : Hom b c) (u : Hom a b),
    comp (comp w v) u = comp w (comp v u)

/-- The opposite category I^op of a small category I. -/
def opCat (I : SmallCat) : SmallCat where
  Obj := I.Obj
  Hom := fun a b => I.Hom b a
  id := fun a => I.id a
  comp := fun v u => I.comp u v
  id_comp := fun u => I.comp_id u
  comp_id := fun u => I.id_comp u
  comp_assoc := fun w v u => (I.comp_assoc u v w).symm

/-- A functor between small categories. -/
structure CatFunctor (A B : SmallCat) where
  obj : A.Obj → B.Obj
  map : {a b : A.Obj} → A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ a, map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c} (v : A.Hom b c) (u : A.Hom a b),
    map (A.comp v u) = B.comp (map v) (map u)

/-- Identity functor on a small category. -/
def CatFunctor.id (A : SmallCat) : CatFunctor A A where
  obj := fun a => a
  map := fun u => u
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors between small categories. -/
def CatFunctor.comp {A B C : SmallCat} (G : CatFunctor B C) (F : CatFunctor A B) :
    CatFunctor A C where
  obj := fun a => G.obj (F.obj a)
  map := fun u => G.map (F.map u)
  map_id := fun a => by rw [F.map_id, G.map_id]
  map_comp := fun v u => by rw [F.map_comp, G.map_comp]

/-- A small groupoid. -/
structure SmallGpd where
  toCat : SmallCat
  inv : {a b : toCat.Obj} → toCat.Hom a b → toCat.Hom b a
  inv_comp : ∀ {a b} (u : toCat.Hom a b), toCat.comp (inv u) u = toCat.id a
  comp_inv : ∀ {a b} (u : toCat.Hom a b), toCat.comp u (inv u) = toCat.id b

/-- A functor between small groupoids. -/
abbrev GpdFunctor (G H : SmallGpd) : Type := CatFunctor G.toCat H.toCat

/-- A weak equivalence (categorical equivalence) of small groupoids:
    essentially surjective on objects and fully faithful. -/
structure IsWeakEquivGpd {G H : SmallGpd} (F : GpdFunctor G H) : Prop where
  essSurj : ∀ y : H.toCat.Obj, ∃ x : G.toCat.Obj, Nonempty (H.toCat.Hom (F.obj x) y)
  full : ∀ (x₁ x₂ : G.toCat.Obj) (u : H.toCat.Hom (F.obj x₁) (F.obj x₂)),
    ∃ v : G.toCat.Hom x₁ x₂, F.map v = u
  faithful : ∀ (x₁ x₂ : G.toCat.Obj) (v₁ v₂ : G.toCat.Hom x₁ x₂),
    F.map v₁ = F.map v₂ → v₁ = v₂

/-- Two small groupoids have the same homotopy type (are weakly equivalent)
    if there exists a weak equivalence between them. -/
def WeaklyEquivGpd (G H : SmallGpd) : Prop :=
  ∃ F : GpdFunctor G H, IsWeakEquivGpd F

/-- A small groupoid G is contractible (weakly equivalent to the point) iff it
    is inhabited and has a unique morphism between any two objects. -/
structure IsContractibleGpd (G : SmallGpd) : Prop where
  inhab : Nonempty G.toCat.Obj
  hom_exists : ∀ x y : G.toCat.Obj, Nonempty (G.toCat.Hom x y)
  hom_unique : ∀ {x y : G.toCat.Obj} (u v : G.toCat.Hom x y), u = v

/-- A trivial fibration in the folk model structure on Gpd: surjective on
    objects and fully faithful. -/
structure IsTrivFibration {G H : SmallGpd} (p : GpdFunctor G H) : Prop where
  surjObj : ∀ y : H.toCat.Obj, ∃ x : G.toCat.Obj, p.obj x = y
  full : ∀ (x₁ x₂ : G.toCat.Obj) (u : H.toCat.Hom (p.obj x₁) (p.obj x₂)),
    ∃ v : G.toCat.Hom x₁ x₂, p.map v = u
  faithful : ∀ (x₁ x₂ : G.toCat.Obj) (v₁ v₂ : G.toCat.Hom x₁ x₂),
    p.map v₁ = p.map v₂ → v₁ = v₂

/-- A diagram B -> Gpd valued in small groupoids. -/
structure GpdDiagram (B : SmallCat) where
  obj : B.Obj → SmallGpd
  map : {b₁ b₂ : B.Obj} → B.Hom b₁ b₂ → GpdFunctor (obj b₁) (obj b₂)
  map_id : ∀ b, map (B.id b) = CatFunctor.id (obj b).toCat
  map_comp : ∀ {b₁ b₂ b₃} (v : B.Hom b₂ b₃) (u : B.Hom b₁ b₂),
    map (B.comp v u) = CatFunctor.comp (map v) (map u)

/-- A natural transformation between diagrams on B. -/
structure DiagramNatTrans {B : SmallCat} (X Y : GpdDiagram B) where
  app : (b : B.Obj) → GpdFunctor (X.obj b) (Y.obj b)
  naturality : ∀ {b₁ b₂} (u : B.Hom b₁ b₂),
    CatFunctor.comp (Y.map u) (app b₁) = CatFunctor.comp (app b₂) (X.map u)

/-- Composition of natural transformations between diagrams on B. -/
def DiagramNatTrans.comp {B : SmallCat} {X Y Z : GpdDiagram B}
    (β : DiagramNatTrans Y Z) (α : DiagramNatTrans X Y) : DiagramNatTrans X Z where
  app := fun b => CatFunctor.comp (β.app b) (α.app b)
  naturality := fun {b₁ b₂} u => by
    calc CatFunctor.comp (Z.map u) (CatFunctor.comp (β.app b₁) (α.app b₁))
        = CatFunctor.comp (CatFunctor.comp (Z.map u) (β.app b₁)) (α.app b₁) := rfl
      _ = CatFunctor.comp (CatFunctor.comp (β.app b₂) (Y.map u)) (α.app b₁) := by rw [β.naturality u]
      _ = CatFunctor.comp (β.app b₂) (CatFunctor.comp (Y.map u) (α.app b₁)) := rfl
      _ = CatFunctor.comp (β.app b₂) (CatFunctor.comp (α.app b₂) (X.map u)) := by rw [α.naturality u]
      _ = CatFunctor.comp (CatFunctor.comp (β.app b₂) (α.app b₂)) (X.map u) := rfl

/-- A projective trivial fibration in [B, Gpd] is an objectwise trivial fibration. -/
def IsProjTrivFibration {B : SmallCat} {E D : GpdDiagram B} (p : DiagramNatTrans E D) : Prop :=
  ∀ b : B.Obj, IsTrivFibration (p.app b)

/-- A diagram D in [B, Gpd] is projective cofibrant if it has the left lifting
    property with respect to all projective trivial fibrations. -/
def IsProjCofibrant {B : SmallCat} (D : GpdDiagram B) : Prop :=
  ∀ (E F : GpdDiagram B) (p : DiagramNatTrans E F),
    IsProjTrivFibration p →
    ∀ (g : DiagramNatTrans D F),
      ∃ (ℓ : DiagramNatTrans D E), DiagramNatTrans.comp p ℓ = g

/-- A diagram D in [B, Gpd] is objectwise contractible if D(b) is contractible
    for every b in B. -/
def IsObjContractible {B : SmallCat} (D : GpdDiagram B) : Prop :=
  ∀ b : B.Obj, IsContractibleGpd (D.obj b)

/-- Discrete groupoid on a type α (only identity morphisms). -/
def DiscreteGpd (α : Type) : SmallGpd where
  toCat := {
    Obj := α
    Hom := fun a b => PLift (a = b)
    id := fun _ => ⟨rfl⟩
    comp := fun v u => ⟨u.down.trans v.down⟩
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl
  }
  inv := fun u => ⟨u.down.symm⟩
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Discrete representable diagram I(i0, -) : I -> Gpd. -/
def repDiagram (I : SmallCat) (i₀ : I.Obj) : GpdDiagram I where
  obj := fun j => DiscreteGpd (I.Hom i₀ j)
  map := fun {j₁ j₂} u => {
    obj := fun w => I.comp u w
    map := fun h => ⟨congrArg (I.comp u) h.down⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  map_id := fun j => by
    have hgen : ∀ (f g : I.Hom i₀ j → I.Hom i₀ j) (h : f = g),
        ({ obj := f, map := fun m => ⟨congrArg f m.down⟩, map_id := fun _ => rfl,
           map_comp := fun _ _ => rfl } : GpdFunctor (DiscreteGpd (I.Hom i₀ j)) (DiscreteGpd (I.Hom i₀ j))) =
        { obj := g, map := fun m => ⟨congrArg g m.down⟩, map_id := fun _ => rfl,
          map_comp := fun _ _ => rfl } := fun f g h => by cases h; rfl
    exact hgen _ _ (funext (fun w => I.id_comp w))
  map_comp := fun {j₁ j₂ j₃} v u => by
    have hgen : ∀ (f g : I.Hom i₀ j₁ → I.Hom i₀ j₃) (h : f = g),
        ({ obj := f, map := fun m => ⟨congrArg f m.down⟩, map_id := fun _ => rfl,
           map_comp := fun _ _ => rfl } : GpdFunctor (DiscreteGpd (I.Hom i₀ j₁)) (DiscreteGpd (I.Hom i₀ j₃))) =
        { obj := g, map := fun m => ⟨congrArg g m.down⟩, map_id := fun _ => rfl,
          map_comp := fun _ _ => rfl } := fun f g h => by cases h; rfl
    exact hgen _ _ (funext (fun w => I.comp_assoc v u w))

/-! ### Explicit Coend Groupoid int^{i in I} X(i) x D(i) -/

/-- Raw object pairs (i, (x, d)) before coend identification. -/
abbrev CoendObjRaw {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) : Type :=
  Σ i : I.Obj, (X.obj i).toCat.Obj × (D.obj i).toCat.Obj

/-- Equivalence relation on raw object pairs generated by the coend relation
    (i, (x, D(u)(d))) ~ (j, (X(u)(x), d)) for u : i -> j in I. -/
inductive CoendObjEqv {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) :
    CoendObjRaw X D → CoendObjRaw X D → Prop
  | refl (p : CoendObjRaw X D) : CoendObjEqv X D p p
  | symm {p q : CoendObjRaw X D} : CoendObjEqv X D p q → CoendObjEqv X D q p
  | trans {p q r : CoendObjRaw X D} :
      CoendObjEqv X D p q → CoendObjEqv X D q r → CoendObjEqv X D p r
  | step {i j : I.Obj} (u : I.Hom i j) (x : (X.obj i).toCat.Obj) (d : (D.obj j).toCat.Obj) :
      CoendObjEqv X D ⟨i, (x, (D.map u).obj d)⟩ ⟨j, ((X.map u).obj x, d)⟩

/-- Setoid for objects of the coend groupoid. -/
def coendObjSetoid {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) :
    Setoid (CoendObjRaw X D) where
  r := CoendObjEqv X D
  iseqv := ⟨CoendObjEqv.refl, CoendObjEqv.symm, CoendObjEqv.trans⟩

/-- Object type of the coend groupoid int^{i in I} X(i) x D(i). -/
abbrev CoendObj {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) : Type :=
  Quotient (coendObjSetoid X D)

/-- Paths of product morphisms in the coend groupoid. -/
inductive CoendPath {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) :
    CoendObj X D → CoendObj X D → Type
  | nil (a : CoendObj X D) : CoendPath X D a a
  | cons {a b c : CoendObj X D} (i : I.Obj)
      {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
      {d₁ d₂ : (D.obj i).toCat.Obj} (md : (D.obj i).toCat.Hom d₁ d₂)
      (h1 : a = Quotient.mk (coendObjSetoid X D) ⟨i, (x₁, d₁)⟩)
      (h2 : b = Quotient.mk (coendObjSetoid X D) ⟨i, (x₂, d₂)⟩)
      (rest : CoendPath X D b c) : CoendPath X D a c

/-- Concatenation of coend paths (first u : a -> b, then v : b -> c). -/
def CoendPath.append {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    {a b c : CoendObj X D} : CoendPath X D a b → CoendPath X D b c → CoendPath X D a c
  | .nil _, v => v
  | .cons i mx md h1 h2 rest, v => .cons i mx md h1 h2 (rest.append v)

/-- Reversal (formal inverse) of a coend path. -/
def CoendPath.rev {I : SmallCat} {X : GpdDiagram I} {D : GpdDiagram (opCat I)}
    {a b : CoendObj X D} : CoendPath X D a b → CoendPath X D b a
  | .nil a => .nil a
  | .cons i mx md h1 h2 rest =>
      rest.rev.append (.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil _))

/-- Congruence relation on coend paths encoding product identity, product
    composition, and coend dinaturality. -/
inductive CoendHomRel {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) :
    {a b : CoendObj X D} → CoendPath X D a b → CoendPath X D a b → Prop
  | refl {a b} (p : CoendPath X D a b) : CoendHomRel X D p p
  | symm {a b} {p q : CoendPath X D a b} : CoendHomRel X D p q → CoendHomRel X D q p
  | trans {a b} {p q r : CoendPath X D a b} :
      CoendHomRel X D p q → CoendHomRel X D q r → CoendHomRel X D p r
  | congr_append {a b c} {p₁ p₂ : CoendPath X D a b} {q₁ q₂ : CoendPath X D b c} :
      CoendHomRel X D p₁ p₂ → CoendHomRel X D q₁ q₂ →
      CoendHomRel X D (p₁.append q₁) (p₂.append q₂)
  | id_gen (i : I.Obj) (x : (X.obj i).toCat.Obj) (d : (D.obj i).toCat.Obj) :
      CoendHomRel X D
        (.cons i ((X.obj i).toCat.id x) ((D.obj i).toCat.id d) rfl rfl (.nil _))
        (.nil (Quotient.mk (coendObjSetoid X D) ⟨i, (x, d)⟩))
  | comp_gen (i : I.Obj) {x₁ x₂ x₃ : (X.obj i).toCat.Obj}
      (mx₁ : (X.obj i).toCat.Hom x₁ x₂) (mx₂ : (X.obj i).toCat.Hom x₂ x₃)
      {d₁ d₂ d₃ : (D.obj i).toCat.Obj}
      (md₁ : (D.obj i).toCat.Hom d₁ d₂) (md₂ : (D.obj i).toCat.Hom d₂ d₃) :
      CoendHomRel X D
        (.cons i mx₁ md₁ rfl rfl (.cons i mx₂ md₂ rfl rfl (.nil _)))
        (.cons i ((X.obj i).toCat.comp mx₂ mx₁) ((D.obj i).toCat.comp md₂ md₁) rfl rfl (.nil _))
  | dinat_gen {i j : I.Obj} (u : I.Hom i j)
      {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
      {d₁ d₂ : (D.obj j).toCat.Obj} (md : (D.obj j).toCat.Hom d₁ d₂) :
      CoendHomRel X D
        (.cons i mx ((D.map u).map md) rfl rfl (.nil _))
        (.cons j ((X.map u).map mx) md
          (Quotient.sound (CoendObjEqv.step u x₁ d₁))
          (Quotient.sound (CoendObjEqv.step u x₂ d₂))
          (.nil _))

/-- Setoid for morphisms of the coend groupoid. -/
def coendHomSetoid {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I))
    (a b : CoendObj X D) : Setoid (CoendPath X D a b) where
  r := CoendHomRel X D
  iseqv := ⟨CoendHomRel.refl, CoendHomRel.symm, CoendHomRel.trans⟩

/-- The coend groupoid int^{i in I} X(i) x D(i). -/
def CoendGpd {I : SmallCat} (X : GpdDiagram I) (D : GpdDiagram (opCat I)) : SmallGpd where
  toCat := {
    Obj := CoendObj X D
    Hom := fun a b => Quotient (coendHomSetoid X D a b)
    id := fun a => Quotient.mk _ (.nil a)
    comp := fun {a b c} v u =>
      Quotient.liftOn₂ u v (fun p q => Quotient.mk _ (p.append q))
        (fun _ _ _ _ hp hq => Quotient.sound (CoendHomRel.congr_append hp hq))
    id_comp := fun u =>
      Quotient.inductionOn u (fun p => by
        have h : ∀ {a b} (q : CoendPath X D a b), q.append (.nil b) = q := by
          intro a b q; induction q with
          | nil _ => rfl
          | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
        exact congrArg (Quotient.mk _) (h p))
    comp_id := fun u => Quotient.inductionOn u (fun _ => rfl)
    comp_assoc := fun w v u =>
      Quotient.inductionOn₃ u v w (fun p q r => by
        have h : ∀ {a b c d} (p : CoendPath X D a b) (q : CoendPath X D b c)
            (r : CoendPath X D c d), (p.append q).append r = p.append (q.append r) := by
          intro a b c d p q r; induction p with
          | nil _ => rfl
          | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
        exact congrArg (Quotient.mk _) (h p q r).symm)
  }
  inv := fun {a b} u =>
    Quotient.liftOn u (fun p => Quotient.mk _ p.rev) (fun p q hpq => by
      have happ_nil : ∀ {x y} (r : CoendPath X D x y), r.append (.nil y) = r := by
        intro x y r; induction r with
        | nil _ => rfl
        | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
      have happ_assoc : ∀ {x y z w} (r₁ : CoendPath X D x y) (r₂ : CoendPath X D y z)
          (r₃ : CoendPath X D z w), (r₁.append r₂).append r₃ = r₁.append (r₂.append r₃) := by
        intro x y z w r₁ r₂ r₃; induction r₁ with
        | nil _ => rfl
        | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
      have hrev_app : ∀ {x y z} (r₁ : CoendPath X D x y) (r₂ : CoendPath X D y z),
          (r₁.append r₂).rev = r₂.rev.append r₁.rev := by
        intro x y z r₁ r₂; induction r₁ with
        | nil _ => exact (happ_nil r₂.rev).symm
        | cons i mx md h1 h2 rest ih =>
          simp only [CoendPath.append, CoendPath.rev, ih, happ_assoc]
      have hstep_inv_left : ∀ {x y} (i : I.Obj)
          {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
          {d₁ d₂ : (D.obj i).toCat.Obj} (md : (D.obj i).toCat.Hom d₁ d₂)
          (h1 : x = Quotient.mk (coendObjSetoid X D) ⟨i, (x₁, d₁)⟩)
          (h2 : y = Quotient.mk (coendObjSetoid X D) ⟨i, (x₂, d₂)⟩),
          CoendHomRel X D
            ((CoendPath.cons i mx md h1 h2 (.nil y)).append
              (.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil x)))
            (.nil x) := by
        intro x y i x₁ x₂ mx d₁ d₂ md h1 h2
        cases h1; cases h2
        apply CoendHomRel.trans (CoendHomRel.comp_gen i mx ((X.obj i).inv mx) md ((D.obj i).inv md))
        rw [(X.obj i).inv_comp mx, (D.obj i).inv_comp md]
        exact CoendHomRel.id_gen i x₁ d₁
      have hstep_inv_right : ∀ {x y} (i : I.Obj)
          {x₁ x₂ : (X.obj i).toCat.Obj} (mx : (X.obj i).toCat.Hom x₁ x₂)
          {d₁ d₂ : (D.obj i).toCat.Obj} (md : (D.obj i).toCat.Hom d₁ d₂)
          (h1 : x = Quotient.mk (coendObjSetoid X D) ⟨i, (x₁, d₁)⟩)
          (h2 : y = Quotient.mk (coendObjSetoid X D) ⟨i, (x₂, d₂)⟩),
          CoendHomRel X D
            ((CoendPath.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil x)).append
              (.cons i mx md h1 h2 (.nil y)))
            (.nil y) := by
        intro x y i x₁ x₂ mx d₁ d₂ md h1 h2
        cases h1; cases h2
        apply CoendHomRel.trans (CoendHomRel.comp_gen i ((X.obj i).inv mx) mx ((D.obj i).inv md) md)
        rw [(X.obj i).comp_inv mx, (D.obj i).comp_inv md]
        exact CoendHomRel.id_gen i x₂ d₂
      have hrev_left : ∀ {x y} (r : CoendPath X D x y),
          CoendHomRel X D (r.append r.rev) (.nil x) := by
        intro x y r; induction r with
        | nil _ => exact CoendHomRel.refl _
        | cons i mx md h1 h2 rest ih =>
          have hsplit : (CoendPath.cons i mx md h1 h2 rest).append
              (CoendPath.cons i mx md h1 h2 rest).rev =
              ((CoendPath.cons i mx md h1 h2 (.nil _)).append (rest.append rest.rev)).append
              (.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil _)) := by
            simp only [CoendPath.append, CoendPath.rev, happ_assoc]
          rw [hsplit]
          apply CoendHomRel.trans (CoendHomRel.congr_append
            (CoendHomRel.congr_append (CoendHomRel.refl _) ih) (CoendHomRel.refl _))
          rw [happ_nil]
          exact hstep_inv_left i mx md h1 h2
      have hrev_right : ∀ {x y} (r : CoendPath X D x y),
          CoendHomRel X D (r.rev.append r) (.nil y) := by
        intro x y r; induction r with
        | nil _ => exact CoendHomRel.refl _
        | cons i mx md h1 h2 rest ih =>
          have hsplit : (CoendPath.cons i mx md h1 h2 rest).rev.append
              (CoendPath.cons i mx md h1 h2 rest) =
              rest.rev.append
                (((CoendPath.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil _)).append
                  (.cons i mx md h1 h2 (.nil _))).append rest) := by
            simp only [CoendPath.rev, CoendPath.append, happ_assoc]
          rw [hsplit]
          apply CoendHomRel.trans (CoendHomRel.congr_append (CoendHomRel.refl _)
            (CoendHomRel.congr_append (hstep_inv_right i mx md h1 h2) (CoendHomRel.refl _)))
          exact ih
      apply Quotient.sound
      -- If p ~ q then p.rev ~ p.rev · q · q.rev ~ p.rev · p · q.rev ~ q.rev
      have h1 : CoendHomRel X D p.rev (p.rev.append (q.append q.rev)) := by
        have ha : p.rev = p.rev.append (.nil _) := (happ_nil p.rev).symm
        conv => lhs; rw [ha]
        exact CoendHomRel.congr_append (CoendHomRel.refl _) (CoendHomRel.symm (hrev_left q))
      have h2 : CoendHomRel X D (p.rev.append (q.append q.rev)) ((p.rev.append p).append q.rev) := by
        rw [← happ_assoc]
        exact CoendHomRel.congr_append
          (CoendHomRel.congr_append (CoendHomRel.refl _) (CoendHomRel.symm hpq))
          (CoendHomRel.refl _)
      have h3 : CoendHomRel X D ((p.rev.append p).append q.rev) q.rev :=
        CoendHomRel.congr_append (hrev_right p) (CoendHomRel.refl _)
      exact CoendHomRel.trans h1 (CoendHomRel.trans h2 h3))
  inv_comp := fun {a b} u =>
    Quotient.inductionOn u (fun p => by
      have happ_nil : ∀ {x y} (r : CoendPath X D x y), r.append (.nil y) = r := by
        intro x y r; induction r with
        | nil _ => rfl
        | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
      have happ_assoc : ∀ {x y z w} (r₁ : CoendPath X D x y) (r₂ : CoendPath X D y z)
          (r₃ : CoendPath X D z w), (r₁.append r₂).append r₃ = r₁.append (r₂.append r₃) := by
        intro x y z w r₁ r₂ r₃; induction r₁ with
        | nil _ => rfl
        | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
      have hrev_left : ∀ {x y} (r : CoendPath X D x y),
          CoendHomRel X D (r.append r.rev) (.nil x) := by
        intro x y r; induction r with
        | nil _ => exact CoendHomRel.refl _
        | cons i mx md h1 h2 rest ih =>
          have hsplit : (CoendPath.cons i mx md h1 h2 rest).append
              (CoendPath.cons i mx md h1 h2 rest).rev =
              ((CoendPath.cons i mx md h1 h2 (.nil _)).append (rest.append rest.rev)).append
              (.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil _)) := by
            simp only [CoendPath.append, CoendPath.rev, happ_assoc]
          rw [hsplit]
          apply CoendHomRel.trans (CoendHomRel.congr_append
            (CoendHomRel.congr_append (CoendHomRel.refl _) ih) (CoendHomRel.refl _))
          rw [happ_nil]
          cases h1; cases h2
          apply CoendHomRel.trans (CoendHomRel.comp_gen i mx ((X.obj i).inv mx) md ((D.obj i).inv md))
          rw [(X.obj i).inv_comp mx, (D.obj i).inv_comp md]
          exact CoendHomRel.id_gen i _ _
      exact Quotient.sound (hrev_left p))
  comp_inv := fun {a b} u =>
    Quotient.inductionOn u (fun p => by
      have happ_assoc : ∀ {x y z w} (r₁ : CoendPath X D x y) (r₂ : CoendPath X D y z)
          (r₃ : CoendPath X D z w), (r₁.append r₂).append r₃ = r₁.append (r₂.append r₃) := by
        intro x y z w r₁ r₂ r₃; induction r₁ with
        | nil _ => rfl
        | cons i mx md h1 h2 rest ih => simp only [CoendPath.append, ih]
      have hrev_right : ∀ {x y} (r : CoendPath X D x y),
          CoendHomRel X D (r.rev.append r) (.nil y) := by
        intro x y r; induction r with
        | nil _ => exact CoendHomRel.refl _
        | cons i mx md h1 h2 rest ih =>
          have hsplit : (CoendPath.cons i mx md h1 h2 rest).rev.append
              (CoendPath.cons i mx md h1 h2 rest) =
              rest.rev.append
                (((CoendPath.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil _)).append
                  (.cons i mx md h1 h2 (.nil _))).append rest) := by
            simp only [CoendPath.rev, CoendPath.append, happ_assoc]
          rw [hsplit]
          have hstep : CoendHomRel X D
              ((CoendPath.cons i ((X.obj i).inv mx) ((D.obj i).inv md) h2 h1 (.nil _)).append
                (.cons i mx md h1 h2 (.nil _)))
              (.nil _) := by
            cases h1; cases h2
            apply CoendHomRel.trans (CoendHomRel.comp_gen i ((X.obj i).inv mx) mx ((D.obj i).inv md) md)
            rw [(X.obj i).comp_inv mx, (D.obj i).comp_inv md]
            exact CoendHomRel.id_gen i _ _
          apply CoendHomRel.trans (CoendHomRel.congr_append (CoendHomRel.refl _)
            (CoendHomRel.congr_append hstep (CoendHomRel.refl _)))
          exact ih
      exact Quotient.sound (hrev_right p))

/-- Main theorem for MathOverflow 408787:
    Characterization of diagrams D : I^op -> Gpd whose coend int^i X(i) x D(i)
    computes hocolim_I X. -/
theorem main :
    -- (1) Necessity (Co-Yoneda): coend with representable I(i0, -) recovers D(i0),
    --     so computing hocolim on representables forces D to be objectwise contractible.
    (∀ (I : SmallCat) (D : GpdDiagram (opCat I)),
      (∀ i₀ : I.Obj, WeaklyEquivGpd (CoendGpd (repDiagram I i₀) D) (D.obj i₀)) ∧
      ((∀ i₀ : I.Obj, IsContractibleGpd (CoendGpd (repDiagram I i₀) D)) →
        IsObjContractible D))
    ∧
    -- (2) Sufficiency & Uniqueness: any two projective cofibrant, objectwise
    --     contractible diagrams D1, D2 : I^op -> Gpd yield equivalent coends
    --     for every diagram X : I -> Gpd.
    (∀ (I : SmallCat) (D₁ D₂ : GpdDiagram (opCat I)),
      IsProjCofibrant D₁ → IsObjContractible D₁ →
      IsProjCofibrant D₂ → IsObjContractible D₂ →
      ∀ (X : GpdDiagram I),
        WeaklyEquivGpd (CoendGpd X D₁) (CoendGpd X D₂))
    ∧
    -- (3) & (4) Non-degenerate Positive & Negative Witnesses on the same span
    --     category I = (b <- a -> c) and suspension diagram X:
    --     D_bar is projective cofibrant & objectwise contractible with non-contractible
    --     coend (hocolim = S^1), whereas constant D_* is objectwise contractible
    --     yet NOT projective cofibrant and has contractible coend (ordinary colim = *),
    --     hence CoendGpd X D_bar is NOT equivalent to CoendGpd X D_*.
    (∃ (I : SmallCat) (X : GpdDiagram I) (D_bar D_star : GpdDiagram (opCat I)),
      IsProjCofibrant D_bar ∧
      IsObjContractible D_bar ∧
      ¬ IsContractibleGpd (CoendGpd X D_bar) ∧
      IsObjContractible D_star ∧
      ¬ IsProjCofibrant D_star ∧
      IsContractibleGpd (CoendGpd X D_star) ∧
      ¬ WeaklyEquivGpd (CoendGpd X D_bar) (CoendGpd X D_star)) := by
  sorry

end OMA.S_mo_408787
