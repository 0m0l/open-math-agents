import Mathlib.Logic.Equiv.Defs

/-!
# Adelman's and Freyd's Free Abelian Categories on an Additive Category (MO-454117)

Let `A` be an additive category.
- Adelman's construction `adelmanCat A` has objects composable pairs `A₀ → B₀ → C₀` in `A`,
  and morphisms triples `(α, β, γ)` forming two commutative squares modulo the additive congruence
  `(α₁, β₁, γ₁) ~ (α₂, β₂, γ₂)` iff `∃ δ : B₀ → A₁, ∃ ε : C₀ → B₁, β₁ - β₂ = f₁ ∘ δ + ε ∘ g₀`.
- Freyd's construction `freydCat A := fpCat (fpCat A)` iterates the category of finitely
  presented additive functors `fpCat B = (Bᵒᵖ)^[1] / ~`, whose objects are morphisms `u : X → Y`
  in `B` and whose morphisms are commutative squares `(p, q)` in `Bᵒᵖ` modulo homotopy
  `p₁ - p₂ = h ∘ u₂`.

We state that for every additive category `A`, there is an equivalence of categories
`CatEquiv (adelmanCat A) (freydCat A).toCat` compatible with the canonical embeddings of `A`,
together with a nondegenerate witness showing `AdditiveCat` has nontrivial instances.
-/

namespace OMA.S_mo_454117

/-- A category (objects and morphisms in `Type`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def funId (C : Cat) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors. -/
def funComp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- An isomorphism in a category `C`. -/
structure CatIso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A natural isomorphism between two functors `F, G : C → D`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, CatIso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- An equivalence of categories between `C` and `D`. -/
structure CatEquiv (C D : Cat) where
  toFun : Functor C D
  invFun : Functor D C
  unitIso : NatIso (funId C) (funComp invFun toFun)
  counitIso : NatIso (funComp toFun invFun) (funId D)

/-- An additive category: a preadditive category with a zero object and binary biproducts. -/
structure AdditiveCat where
  toCat : Cat
  zero : ∀ X Y : toCat.Obj, toCat.Hom X Y
  add : ∀ {X Y : toCat.Obj}, toCat.Hom X Y → toCat.Hom X Y → toCat.Hom X Y
  neg : ∀ {X Y : toCat.Obj}, toCat.Hom X Y → toCat.Hom X Y
  add_assoc : ∀ {X Y : toCat.Obj} (f g h : toCat.Hom X Y),
    add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : toCat.Obj} (f : toCat.Hom X Y),
    add (zero X Y) f = f
  add_comm : ∀ {X Y : toCat.Obj} (f g : toCat.Hom X Y),
    add f g = add g f
  add_neg : ∀ {X Y : toCat.Obj} (f : toCat.Hom X Y),
    add f (neg f) = zero X Y
  comp_add_left : ∀ {X Y Z : toCat.Obj} (h₁ h₂ : toCat.Hom Y Z) (f : toCat.Hom X Y),
    toCat.comp (add h₁ h₂) f = add (toCat.comp h₁ f) (toCat.comp h₂ f)
  comp_add_right : ∀ {X Y Z : toCat.Obj} (h : toCat.Hom Y Z) (f₁ f₂ : toCat.Hom X Y),
    toCat.comp h (add f₁ f₂) = add (toCat.comp h f₁) (toCat.comp h f₂)
  zeroObj : toCat.Obj
  zeroObj_id : toCat.id zeroObj = zero zeroObj zeroObj
  biprod : toCat.Obj → toCat.Obj → toCat.Obj
  inl : ∀ X Y : toCat.Obj, toCat.Hom X (biprod X Y)
  inr : ∀ X Y : toCat.Obj, toCat.Hom Y (biprod X Y)
  fst : ∀ X Y : toCat.Obj, toCat.Hom (biprod X Y) X
  snd : ∀ X Y : toCat.Obj, toCat.Hom (biprod X Y) Y
  fst_inl : ∀ X Y : toCat.Obj, toCat.comp (fst X Y) (inl X Y) = toCat.id X
  snd_inr : ∀ X Y : toCat.Obj, toCat.comp (snd X Y) (inr X Y) = toCat.id Y
  fst_inr : ∀ X Y : toCat.Obj, toCat.comp (fst X Y) (inr X Y) = zero Y X
  snd_inl : ∀ X Y : toCat.Obj, toCat.comp (snd X Y) (inl X Y) = zero X Y
  biprod_id : ∀ X Y : toCat.Obj,
    add (toCat.comp (inl X Y) (fst X Y)) (toCat.comp (inr X Y) (snd X Y)) = toCat.id (biprod X Y)

/-- Subtraction in an additive category. -/
def AdditiveCat.sub (A : AdditiveCat) {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.toCat.Hom X Y :=
  A.add f (A.neg g)

/-- Helper: `f + 0 = f` in an additive category. -/
def AdditiveCat.add_zero_pf (A : AdditiveCat) {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.add f (A.zero X Y) = f := by
  rw [A.add_comm, A.zero_add]

/-- Helper: `0 ∘ f = 0` in an additive category. -/
def AdditiveCat.zero_comp_pf (A : AdditiveCat) {X Y Z : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.toCat.comp (A.zero Y Z) f = A.zero X Z := by
  have h1 : A.add (A.toCat.comp (A.zero Y Z) f) (A.toCat.comp (A.zero Y Z) f) =
      A.toCat.comp (A.zero Y Z) f := by
    rw [← A.comp_add_left, A.zero_add]
  have h2 := congrArg (fun t => A.add t (A.neg (A.toCat.comp (A.zero Y Z) f))) h1
  rw [A.add_assoc, A.add_neg, A.add_zero_pf] at h2
  exact h2

/-- Helper: `h ∘ 0 = 0` in an additive category. -/
def AdditiveCat.comp_zero_pf (A : AdditiveCat) {X Y Z : A.toCat.Obj} (h : A.toCat.Hom Y Z) :
    A.toCat.comp h (A.zero X Y) = A.zero X Z := by
  have h1 : A.add (A.toCat.comp h (A.zero X Y)) (A.toCat.comp h (A.zero X Y)) =
      A.toCat.comp h (A.zero X Y) := by
    rw [← A.comp_add_right, A.zero_add]
  have h2 := congrArg (fun t => A.add t (A.neg (A.toCat.comp h (A.zero X Y)))) h1
  rw [A.add_assoc, A.add_neg, A.add_zero_pf] at h2
  exact h2

/-- Helper: `(-h) ∘ f = -(h ∘ f)`. -/
def AdditiveCat.neg_comp_pf (A : AdditiveCat) {X Y Z : A.toCat.Obj}
    (h : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (A.neg h) f = A.neg (A.toCat.comp h f) := by
  have h1 : A.add (A.toCat.comp h f) (A.toCat.comp (A.neg h) f) = A.zero X Z := by
    rw [← A.comp_add_left, A.add_neg, A.zero_comp_pf]
  have h2 := congrArg (fun t => A.add (A.neg (A.toCat.comp h f)) t) h1
  rw [← A.add_assoc, A.add_comm (A.neg (A.toCat.comp h f)), A.add_neg, A.zero_add,
    A.add_zero_pf] at h2
  exact h2

/-- Helper: `h ∘ (-f) = -(h ∘ f)`. -/
def AdditiveCat.comp_neg_pf (A : AdditiveCat) {X Y Z : A.toCat.Obj}
    (h : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp h (A.neg f) = A.neg (A.toCat.comp h f) := by
  have h1 : A.add (A.toCat.comp h f) (A.toCat.comp h (A.neg f)) = A.zero X Z := by
    rw [← A.comp_add_right, A.add_neg, A.comp_zero_pf]
  have h2 := congrArg (fun t => A.add (A.neg (A.toCat.comp h f)) t) h1
  rw [← A.add_assoc, A.add_comm (A.neg (A.toCat.comp h f)), A.add_neg, A.zero_add,
    A.add_zero_pf] at h2
  exact h2

/-- Helper: `-(f + g) = (-f) + (-g)`. -/
def AdditiveCat.neg_add_pf (A : AdditiveCat) {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.neg (A.add f g) = A.add (A.neg f) (A.neg g) := by
  have h1 : A.add (A.add f g) (A.add (A.neg f) (A.neg g)) = A.zero X Y := by
    rw [A.add_assoc, ← A.add_assoc g, A.add_comm g (A.neg f), A.add_assoc (A.neg f),
      A.add_neg, A.add_zero_pf, A.add_neg]
  have h2 := congrArg (fun t => A.add (A.neg (A.add f g)) t) h1
  rw [← A.add_assoc, A.add_comm (A.neg (A.add f g)), A.add_neg, A.zero_add,
    A.add_zero_pf] at h2
  exact h2.symm

/-- Helper: `f - g = 0` when `f = g`. -/
def AdditiveCat.sub_self_pf (A : AdditiveCat) {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.sub f f = A.zero X Y :=
  A.add_neg f

/-- Helper: `(-f) - (-g) = -(f - g)`. -/
def AdditiveCat.neg_sub_pf (A : AdditiveCat) {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.sub (A.neg f) (A.neg g) = A.neg (A.sub f g) := by
  unfold AdditiveCat.sub
  rw [A.neg_add_pf]

/-- Helper: `(-(-f)) = f`. -/
def AdditiveCat.neg_neg_pf (A : AdditiveCat) {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.neg (A.neg f) = f := by
  have h1 : A.add (A.neg f) f = A.zero X Y := by rw [A.add_comm, A.add_neg]
  have h2 := congrArg (fun t => A.add (A.neg (A.neg f)) t) h1
  rw [← A.add_assoc, A.add_comm (A.neg (A.neg f)), A.add_neg, A.zero_add, A.add_zero_pf] at h2
  exact h2.symm

/-- Helper: `(f₁ - f₂) + (g₁ - g₂) = (f₁ + g₁) - (f₂ + g₂)`. -/
def AdditiveCat.sub_add_sub_pf (A : AdditiveCat) {X Y : A.toCat.Obj}
    (f₁ f₂ g₁ g₂ : A.toCat.Hom X Y) :
    A.add (A.sub f₁ f₂) (A.sub g₁ g₂) = A.sub (A.add f₁ g₁) (A.add f₂ g₂) := by
  unfold AdditiveCat.sub
  rw [A.neg_add_pf, A.add_assoc, ← A.add_assoc (A.neg f₂), A.add_comm (A.neg f₂) g₁,
    A.add_assoc g₁, ← A.add_assoc]

/-- Helper: `(h₁ - h₂) ∘ f = h₁ ∘ f - h₂ ∘ f`. -/
def AdditiveCat.sub_comp_pf (A : AdditiveCat) {X Y Z : A.toCat.Obj}
    (h₁ h₂ : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (A.sub h₁ h₂) f = A.sub (A.toCat.comp h₁ f) (A.toCat.comp h₂ f) := by
  unfold AdditiveCat.sub
  rw [A.comp_add_left, A.neg_comp_pf]

/-- Helper: `h ∘ (f₁ - f₂) = h ∘ f₁ - h ∘ f₂`. -/
def AdditiveCat.comp_sub_pf (A : AdditiveCat) {X Y Z : A.toCat.Obj}
    (h : A.toCat.Hom Y Z) (f₁ f₂ : A.toCat.Hom X Y) :
    A.toCat.comp h (A.sub f₁ f₂) = A.sub (A.toCat.comp h f₁) (A.toCat.comp h f₂) := by
  unfold AdditiveCat.sub
  rw [A.comp_add_right, A.comp_neg_pf]

/-! ### Adelman's Free Abelian Category `adelmanCat A` -/

/-- Objects of Adelman's category `A^[2] / ~`: composable pairs `objA → objB → objC`. -/
structure AdelmanObj (A : AdditiveCat) where
  objA : A.toCat.Obj
  objB : A.toCat.Obj
  objC : A.toCat.Obj
  f : A.toCat.Hom objA objB
  g : A.toCat.Hom objB objC

/-- Pre-morphisms in Adelman's category: commutative ladder triples `(α, β, γ)`. -/
structure AdelmanPreHom (A : AdditiveCat) (X Y : AdelmanObj A) where
  α : A.toCat.Hom X.objA Y.objA
  β : A.toCat.Hom X.objB Y.objB
  γ : A.toCat.Hom X.objC Y.objC
  sq1 : A.toCat.comp Y.f α = A.toCat.comp β X.f
  sq2 : A.toCat.comp Y.g β = A.toCat.comp γ X.g

/-- Adelman's congruence: `(α₁, β₁, γ₁) ~ (α₂, β₂, γ₂)` iff `β₁ - β₂ = f' ∘ δ + ε ∘ g`. -/
def AdelmanRel (A : AdditiveCat) {X Y : AdelmanObj A}
    (m₁ m₂ : AdelmanPreHom A X Y) : Prop :=
  ∃ (δ : A.toCat.Hom X.objB Y.objA) (ε : A.toCat.Hom X.objC Y.objB),
    A.sub m₁.β m₂.β = A.add (A.toCat.comp Y.f δ) (A.toCat.comp ε X.g)

/-- Morphisms in Adelman's category are `AdelmanPreHom` modulo `AdelmanRel`. -/
def AdelmanHom (A : AdditiveCat) (X Y : AdelmanObj A) : Type :=
  Quot (@AdelmanRel A X Y)

/-- Identity pre-morphism in Adelman's category. -/
def adelmanPreId (A : AdditiveCat) (X : AdelmanObj A) : AdelmanPreHom A X X where
  α := A.toCat.id X.objA
  β := A.toCat.id X.objB
  γ := A.toCat.id X.objC
  sq1 := by rw [A.toCat.comp_id, A.toCat.id_comp]
  sq2 := by rw [A.toCat.comp_id, A.toCat.id_comp]

/-- Composition of pre-morphisms in Adelman's category. -/
def adelmanPreComp (A : AdditiveCat) {X Y Z : AdelmanObj A}
    (m₂ : AdelmanPreHom A Y Z) (m₁ : AdelmanPreHom A X Y) : AdelmanPreHom A X Z where
  α := A.toCat.comp m₂.α m₁.α
  β := A.toCat.comp m₂.β m₁.β
  γ := A.toCat.comp m₂.γ m₁.γ
  sq1 := by rw [← A.toCat.assoc, m₂.sq1, A.toCat.assoc, m₁.sq1, ← A.toCat.assoc]
  sq2 := by rw [← A.toCat.assoc, m₂.sq2, A.toCat.assoc, m₁.sq2, ← A.toCat.assoc]

/-- Adelman's free abelian category `A^[2] / ~` as a `Cat`. -/
def adelmanCat (A : AdditiveCat) : Cat where
  Obj := AdelmanObj A
  Hom := AdelmanHom A
  id X := Quot.mk _ (adelmanPreId A X)
  comp {X Y Z} :=
    Quot.lift₂ (fun m₂ m₁ => Quot.mk _ (adelmanPreComp A m₂ m₁))
      (fun m₂ m₁ m₁' h => by
        apply Quot.sound
        rcases h with ⟨δ, ε, hβ⟩
        refine ⟨A.toCat.comp m₂.α δ, A.toCat.comp m₂.β ε, ?_⟩
        change A.sub (A.toCat.comp m₂.β m₁.β) (A.toCat.comp m₂.β m₁'.β) = _
        rw [← A.comp_sub_pf, hβ, A.comp_add_right, ← A.toCat.assoc, ← m₂.sq1,
          A.toCat.assoc, ← A.toCat.assoc, ← A.toCat.assoc])
      (fun m₂ m₂' m₁ h => by
        apply Quot.sound
        rcases h with ⟨δ, ε, hβ⟩
        refine ⟨A.toCat.comp δ m₁.β, A.toCat.comp ε m₁.γ, ?_⟩
        change A.sub (A.toCat.comp m₂.β m₁.β) (A.toCat.comp m₂'.β m₁.β) = _
        rw [← A.sub_comp_pf, hβ, A.comp_add_left, A.toCat.assoc, A.toCat.assoc, m₁.sq2,
          ← A.toCat.assoc, ← A.toCat.assoc])
  id_comp {X Y} f := by
    induction f using Quot.ind with | _ m =>
    apply Quot.sound
    refine ⟨A.zero X.objB Y.objA, A.zero X.objC Y.objB, ?_⟩
    change A.sub (A.toCat.comp (A.toCat.id Y.objB) m.β) m.β = _
    rw [A.toCat.id_comp, A.sub_self_pf, A.comp_zero_pf, A.zero_comp_pf, A.zero_add]
  comp_id {X Y} f := by
    induction f using Quot.ind with | _ m =>
    apply Quot.sound
    refine ⟨A.zero X.objB Y.objA, A.zero X.objC Y.objB, ?_⟩
    change A.sub (A.toCat.comp m.β (A.toCat.id X.objB)) m.β = _
    rw [A.toCat.comp_id, A.sub_self_pf, A.comp_zero_pf, A.zero_comp_pf, A.zero_add]
  assoc {W X Y Z} h g f := by
    induction h using Quot.ind with | _ m₃ =>
    induction g using Quot.ind with | _ m₂ =>
    induction f using Quot.ind with | _ m₁ =>
    apply Quot.sound
    refine ⟨A.zero W.objB Z.objA, A.zero W.objC Z.objB, ?_⟩
    change A.sub (A.toCat.comp (A.toCat.comp m₃.β m₂.β) m₁.β)
      (A.toCat.comp m₃.β (A.toCat.comp m₂.β m₁.β)) = _
    rw [A.toCat.assoc, A.sub_self_pf, A.comp_zero_pf, A.zero_comp_pf, A.zero_add]

/-- Canonical embedding `A → adelmanCat A`, sending `X ↦ (0 → X → 0)`. -/
def adelmanEmbed (A : AdditiveCat) : Functor A.toCat (adelmanCat A) where
  obj X := AdelmanObj.mk A.zeroObj X A.zeroObj (A.zero A.zeroObj X) (A.zero X A.zeroObj)
  map {X Y} f := Quot.mk _ (AdelmanPreHom.mk
    (A.zero A.zeroObj A.zeroObj) f (A.zero A.zeroObj A.zeroObj)
    (by rw [A.comp_zero_pf, A.comp_zero_pf])
    (by rw [A.zero_comp_pf, A.zero_comp_pf]))
  map_id X := by
    apply Quot.sound
    refine ⟨A.zero X A.zeroObj, A.zero A.zeroObj X, ?_⟩
    change A.sub (A.toCat.id X) (A.toCat.id X) = _
    rw [A.sub_self_pf, A.comp_zero_pf, A.zero_add]
  map_comp g f := by
    apply Quot.sound
    refine ⟨A.zero _ A.zeroObj, A.zero A.zeroObj _, ?_⟩
    change A.sub (A.toCat.comp g f) (A.toCat.comp g f) = _
    rw [A.sub_self_pf, A.comp_zero_pf, A.zero_add]

/-! ### Freyd's Category `fpCat B = (Bᵒᵖ)^[1] / ~` and `freydCat A = fpCat (fpCat A)` -/

/-- Objects of `fpCat B = (Bᵒᵖ)^[1] / ~`: morphisms `u : dom → cod` in `B`. -/
structure FpObj (B : AdditiveCat) where
  dom : B.toCat.Obj
  cod : B.toCat.Obj
  u : B.toCat.Hom dom cod

/-- Pre-morphisms `X → Y` in `fpCat B`: commutative squares in `Bᵒᵖ`, i.e.
    `p : Y.dom → X.dom` and `q : Y.cod → X.cod` with `X.u ∘ p = q ∘ Y.u`. -/
structure FpPreHom (B : AdditiveCat) (X Y : FpObj B) where
  p : B.toCat.Hom Y.dom X.dom
  q : B.toCat.Hom Y.cod X.cod
  sq : B.toCat.comp X.u p = B.toCat.comp q Y.u

/-- Homotopy congruence on `FpPreHom`: `(p₁, q₁) ~ (p₂, q₂)` iff `∃ h, p₁ - p₂ = h ∘ Y.u`. -/
def FpRel (B : AdditiveCat) {X Y : FpObj B} (m₁ m₂ : FpPreHom B X Y) : Prop :=
  ∃ h : B.toCat.Hom Y.cod X.dom, B.sub m₁.p m₂.p = B.toCat.comp h Y.u

/-- Morphisms in `fpCat B`. -/
def FpHom (B : AdditiveCat) (X Y : FpObj B) : Type :=
  Quot (@FpRel B X Y)

/-- Identity pre-morphism in `fpCat B`. -/
def fpPreId (B : AdditiveCat) (X : FpObj B) : FpPreHom B X X where
  p := B.toCat.id X.dom
  q := B.toCat.id X.cod
  sq := by rw [B.toCat.comp_id, B.toCat.id_comp]

/-- Composition of pre-morphisms in `fpCat B` (contravariant in `B`). -/
def fpPreComp (B : AdditiveCat) {X Y Z : FpObj B}
    (m₂ : FpPreHom B Y Z) (m₁ : FpPreHom B X Y) : FpPreHom B X Z where
  p := B.toCat.comp m₁.p m₂.p
  q := B.toCat.comp m₁.q m₂.q
  sq := by rw [← B.toCat.assoc, m₁.sq, B.toCat.assoc, m₂.sq, ← B.toCat.assoc]

/-- Zero pre-morphism in `fpCat B`. -/
def fpPreZero (B : AdditiveCat) (X Y : FpObj B) : FpPreHom B X Y where
  p := B.zero Y.dom X.dom
  q := B.zero Y.cod X.cod
  sq := by rw [B.comp_zero_pf, B.zero_comp_pf]

/-- Addition of pre-morphisms in `fpCat B`. -/
def fpPreAdd (B : AdditiveCat) {X Y : FpObj B}
    (m₁ m₂ : FpPreHom B X Y) : FpPreHom B X Y where
  p := B.add m₁.p m₂.p
  q := B.add m₁.q m₂.q
  sq := by rw [B.comp_add_right, m₁.sq, m₂.sq, ← B.comp_add_left]

/-- Negation of pre-morphisms in `fpCat B`. -/
def fpPreNeg (B : AdditiveCat) {X Y : FpObj B} (m : FpPreHom B X Y) : FpPreHom B X Y where
  p := B.neg m.p
  q := B.neg m.q
  sq := by rw [B.comp_neg_pf, m.sq, ← B.neg_comp_pf]

/-- Biproduct morphism `u₁ ⊕ u₂ : X₁ ⊕ X₂ → Y₁ ⊕ Y₂` in an additive category. -/
def biprodMap (B : AdditiveCat) {X₁ X₂ Y₁ Y₂ : B.toCat.Obj}
    (u₁ : B.toCat.Hom X₁ Y₁) (u₂ : B.toCat.Hom X₂ Y₂) :
    B.toCat.Hom (B.biprod X₁ X₂) (B.biprod Y₁ Y₂) :=
  B.add (B.toCat.comp (B.inl Y₁ Y₂) (B.toCat.comp u₁ (B.fst X₁ X₂)))
        (B.toCat.comp (B.inr Y₁ Y₂) (B.toCat.comp u₂ (B.snd X₁ X₂)))

/-- The additive category `fpCat B = (Bᵒᵖ)^[1] / ~` of finitely presented additive functors. -/
def fpCat (B : AdditiveCat) : AdditiveCat where
  toCat :=
    { Obj := FpObj B
      Hom := FpHom B
      id X := Quot.mk _ (fpPreId B X)
      comp {X Y Z} :=
        Quot.lift₂ (fun m₂ m₁ => Quot.mk _ (fpPreComp B m₂ m₁))
          (fun m₂ m₁ m₁' h => by
            apply Quot.sound
            rcases h with ⟨k, hk⟩
            refine ⟨B.toCat.comp k m₂.q, ?_⟩
            change B.sub (B.toCat.comp m₁.p m₂.p) (B.toCat.comp m₁'.p m₂.p) = _
            rw [← B.sub_comp_pf, hk, B.toCat.assoc, m₂.sq, ← B.toCat.assoc])
          (fun m₂ m₂' m₁ h => by
            apply Quot.sound
            rcases h with ⟨k, hk⟩
            refine ⟨B.toCat.comp m₁.p k, ?_⟩
            change B.sub (B.toCat.comp m₁.p m₂.p) (B.toCat.comp m₁.p m₂'.p) = _
            rw [← B.comp_sub_pf, hk, ← B.toCat.assoc])
      id_comp {X Y} f := by
        induction f using Quot.ind with | _ m =>
        apply Quot.sound
        refine ⟨B.zero Y.cod X.dom, ?_⟩
        change B.sub (B.toCat.comp m.p (B.toCat.id Y.dom)) m.p = _
        rw [B.toCat.comp_id, B.sub_self_pf, B.zero_comp_pf]
      comp_id {X Y} f := by
        induction f using Quot.ind with | _ m =>
        apply Quot.sound
        refine ⟨B.zero Y.cod X.dom, ?_⟩
        change B.sub (B.toCat.comp (B.toCat.id X.dom) m.p) m.p = _
        rw [B.toCat.id_comp, B.sub_self_pf, B.zero_comp_pf]
      assoc {W X Y Z} h g f := by
        induction h using Quot.ind with | _ m₃ =>
        induction g using Quot.ind with | _ m₂ =>
        induction f using Quot.ind with | _ m₁ =>
        apply Quot.sound
        refine ⟨B.zero Z.cod W.dom, ?_⟩
        change B.sub (B.toCat.comp m₁.p (B.toCat.comp m₂.p m₃.p))
          (B.toCat.comp (B.toCat.comp m₁.p m₂.p) m₃.p) = _
        rw [B.toCat.assoc, B.sub_self_pf, B.zero_comp_pf] }
  zero X Y := Quot.mk _ (fpPreZero B X Y)
  add {X Y} :=
    Quot.lift₂ (fun m₁ m₂ => Quot.mk _ (fpPreAdd B m₁ m₂))
      (fun m₁ m₂ m₂' h => by
        apply Quot.sound
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change B.sub (B.add m₁.p m₂.p) (B.add m₁.p m₂'.p) = _
        rw [← B.sub_add_sub_pf, B.sub_self_pf, B.zero_add, hk])
      (fun m₁ m₁' m₂ h => by
        apply Quot.sound
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change B.sub (B.add m₁.p m₂.p) (B.add m₁'.p m₂.p) = _
        rw [← B.sub_add_sub_pf, B.sub_self_pf, B.add_zero_pf, hk])
  neg {X Y} :=
    Quot.lift (fun m => Quot.mk _ (fpPreNeg B m))
      (fun m₁ m₂ h => by
        apply Quot.sound
        rcases h with ⟨k, hk⟩
        refine ⟨B.neg k, ?_⟩
        change B.sub (B.neg m₁.p) (B.neg m₂.p) = _
        rw [B.neg_sub_pf, hk, B.neg_comp_pf])
  add_assoc {X Y} f g h := by
    induction f using Quot.ind with | _ m₁ =>
    induction g using Quot.ind with | _ m₂ =>
    induction h using Quot.ind with | _ m₃ =>
    apply Quot.sound
    refine ⟨B.zero Y.cod X.dom, ?_⟩
    change B.sub (B.add (B.add m₁.p m₂.p) m₃.p) (B.add m₁.p (B.add m₂.p m₃.p)) = _
    rw [B.add_assoc, B.sub_self_pf, B.zero_comp_pf]
  zero_add {X Y} f := by
    induction f using Quot.ind with | _ m =>
    apply Quot.sound
    refine ⟨B.zero Y.cod X.dom, ?_⟩
    change B.sub (B.add (B.zero Y.dom X.dom) m.p) m.p = _
    rw [B.zero_add, B.sub_self_pf, B.zero_comp_pf]
  add_comm {X Y} f g := by
    induction f using Quot.ind with | _ m₁ =>
    induction g using Quot.ind with | _ m₂ =>
    apply Quot.sound
    refine ⟨B.zero Y.cod X.dom, ?_⟩
    change B.sub (B.add m₁.p m₂.p) (B.add m₂.p m₁.p) = _
    rw [B.add_comm, B.sub_self_pf, B.zero_comp_pf]
  add_neg {X Y} f := by
    induction f using Quot.ind with | _ m =>
    apply Quot.sound
    refine ⟨B.zero Y.cod X.dom, ?_⟩
    change B.sub (B.add m.p (B.neg m.p)) (B.zero Y.dom X.dom) = _
    rw [B.add_neg, B.sub_self_pf, B.zero_comp_pf]
  comp_add_left {X Y Z} h₁ h₂ f := by
    induction h₁ using Quot.ind with | _ m₁ =>
    induction h₂ using Quot.ind with | _ m₂ =>
    induction f using Quot.ind with | _ n =>
    apply Quot.sound
    refine ⟨B.zero Z.cod X.dom, ?_⟩
    change B.sub (B.toCat.comp n.p (B.add m₁.p m₂.p))
      (B.add (B.toCat.comp n.p m₁.p) (B.toCat.comp n.p m₂.p)) = _
    rw [B.comp_add_right, B.sub_self_pf, B.zero_comp_pf]
  comp_add_right {X Y Z} h f₁ f₂ := by
    induction h using Quot.ind with | _ m =>
    induction f₁ using Quot.ind with | _ n₁ =>
    induction f₂ using Quot.ind with | _ n₂ =>
    apply Quot.sound
    refine ⟨B.zero Z.cod X.dom, ?_⟩
    change B.sub (B.toCat.comp (B.add n₁.p n₂.p) m.p)
      (B.add (B.toCat.comp n₁.p m.p) (B.toCat.comp n₂.p m.p)) = _
    rw [B.comp_add_left, B.sub_self_pf, B.zero_comp_pf]
  zeroObj := ⟨B.zeroObj, B.zeroObj, B.zero B.zeroObj B.zeroObj⟩
  zeroObj_id := by
    apply Quot.sound
    refine ⟨B.zero B.zeroObj B.zeroObj, ?_⟩
    change B.sub (B.toCat.id B.zeroObj) (B.zero B.zeroObj B.zeroObj) = _
    rw [B.zeroObj_id, B.sub_self_pf, B.zero_comp_pf]
  biprod X Y := ⟨B.biprod X.dom Y.dom, B.biprod X.cod Y.cod, biprodMap B X.u Y.u⟩
  inl X Y := Quot.mk _
    { p := B.fst X.dom Y.dom
      q := B.fst X.cod Y.cod
      sq := by
        unfold biprodMap
        rw [B.comp_add_right, ← B.toCat.assoc (B.fst X.cod Y.cod), B.fst_inl, B.toCat.id_comp,
          ← B.toCat.assoc (B.fst X.cod Y.cod), B.fst_inr, B.zero_comp_pf, B.add_zero_pf] }
  inr X Y := Quot.mk _
    { p := B.snd X.dom Y.dom
      q := B.snd X.cod Y.cod
      sq := by
        unfold biprodMap
        rw [B.comp_add_right, ← B.toCat.assoc (B.snd X.cod Y.cod), B.snd_inl, B.zero_comp_pf,
          ← B.toCat.assoc (B.snd X.cod Y.cod), B.snd_inr, B.toCat.id_comp, B.zero_add] }
  fst X Y := Quot.mk _
    { p := B.inl X.dom Y.dom
      q := B.inl X.cod Y.cod
      sq := by
        unfold biprodMap
        rw [B.comp_add_left, B.toCat.assoc, B.toCat.assoc, B.fst_inl, B.toCat.comp_id,
          B.toCat.assoc, B.toCat.assoc, B.snd_inl, B.comp_zero_pf, B.comp_zero_pf, B.add_zero_pf] }
  snd X Y := Quot.mk _
    { p := B.inr X.dom Y.dom
      q := B.inr X.cod Y.cod
      sq := by
        unfold biprodMap
        rw [B.comp_add_left, B.toCat.assoc, B.toCat.assoc, B.fst_inr, B.comp_zero_pf,
          B.comp_zero_pf, B.toCat.assoc, B.toCat.assoc, B.snd_inr, B.toCat.comp_id, B.zero_add] }
  fst_inl X Y := by
    apply Quot.sound
    refine ⟨B.zero X.cod X.dom, ?_⟩
    change B.sub (B.toCat.comp (B.fst X.dom Y.dom) (B.inl X.dom Y.dom)) (B.toCat.id X.dom) = _
    rw [B.fst_inl, B.sub_self_pf, B.zero_comp_pf]
  snd_inr X Y := by
    apply Quot.sound
    refine ⟨B.zero Y.cod Y.dom, ?_⟩
    change B.sub (B.toCat.comp (B.snd X.dom Y.dom) (B.inr X.dom Y.dom)) (B.toCat.id Y.dom) = _
    rw [B.snd_inr, B.sub_self_pf, B.zero_comp_pf]
  fst_inr X Y := by
    apply Quot.sound
    refine ⟨B.zero X.cod Y.dom, ?_⟩
    change B.sub (B.toCat.comp (B.snd X.dom Y.dom) (B.inl X.dom Y.dom)) (B.zero X.dom Y.dom) = _
    rw [B.snd_inl, B.sub_self_pf, B.zero_comp_pf]
  snd_inl X Y := by
    apply Quot.sound
    refine ⟨B.zero Y.cod X.dom, ?_⟩
    change B.sub (B.toCat.comp (B.fst X.dom Y.dom) (B.inr X.dom Y.dom)) (B.zero Y.dom X.dom) = _
    rw [B.fst_inr, B.sub_self_pf, B.zero_comp_pf]
  biprod_id X Y := by
    apply Quot.sound
    refine ⟨B.zero (B.biprod X.cod Y.cod) (B.biprod X.dom Y.dom), ?_⟩
    change B.sub (B.add (B.toCat.comp (B.inl X.dom Y.dom) (B.fst X.dom Y.dom))
      (B.toCat.comp (B.inr X.dom Y.dom) (B.snd X.dom Y.dom))) (B.toCat.id (B.biprod X.dom Y.dom)) = _
    rw [B.biprod_id, B.sub_self_pf, B.zero_comp_pf]

/-- Freyd's free abelian category `F(A) = fpCat (fpCat A)`. -/
def freydCat (A : AdditiveCat) : AdditiveCat :=
  fpCat (fpCat A)

/-- Canonical embedding `A → freydCat A`, sending `X ↦ ((X → 0) → (0 → 0))`. -/
def freydEmbed (A : AdditiveCat) : Functor A.toCat (freydCat A).toCat where
  obj X := FpObj.mk
    (FpObj.mk X A.zeroObj (A.zero X A.zeroObj))
    (FpObj.mk A.zeroObj A.zeroObj (A.zero A.zeroObj A.zeroObj))
    (Quot.mk _ (FpPreHom.mk (A.zero A.zeroObj X) (A.zero A.zeroObj A.zeroObj)
      (by rw [A.comp_zero_pf, A.zero_comp_pf])))
  map {X Y} f := Quot.mk _ (FpPreHom.mk
    (Quot.mk _ (FpPreHom.mk f (A.zero A.zeroObj A.zeroObj)
      (by
        change A.toCat.comp (A.zero Y A.zeroObj) f = A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero X A.zeroObj)
        rw [A.zero_comp_pf, A.zero_comp_pf])))
    (Quot.mk _ (FpPreHom.mk (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj)
      (by
        change A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj) =
          A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj)
        rfl)))
    (by
        apply Quot.sound
        refine ⟨A.zero A.zeroObj Y, ?_⟩
        change A.sub (A.toCat.comp f (A.zero A.zeroObj X))
          (A.toCat.comp (A.zero A.zeroObj Y) (A.zero A.zeroObj A.zeroObj)) = _
        rw [A.comp_zero_pf, A.comp_zero_pf, A.sub_self_pf]))
  map_id X := by
    apply Quot.sound
    refine ⟨(fpCat A).zero _ _, ?_⟩
    change (fpCat A).sub _ _ = _
    rw [(fpCat A).zero_comp_pf]
    apply Quot.sound
    refine ⟨A.zero A.zeroObj X, ?_⟩
    change A.sub (A.add (A.toCat.id X) (A.neg (A.toCat.id X))) (A.zero X X) = _
    rw [A.add_neg, A.sub_self_pf, A.zero_comp_pf]
  map_comp {X Y Z} g f := by
    apply Quot.sound
    refine ⟨(fpCat A).zero _ _, ?_⟩
    change (fpCat A).sub _ _ = _
    rw [(fpCat A).zero_comp_pf]
    apply Quot.sound
    refine ⟨A.zero A.zeroObj Z, ?_⟩
    change A.sub (A.add (A.toCat.comp g f) (A.neg (A.toCat.comp g f))) (A.zero X Z) = _
    rw [A.add_neg, A.sub_self_pf, A.zero_comp_pf]

/-- Main theorem (MO-454117):
    (1) For every additive category `A`, Adelman's free abelian category `adelmanCat A` and
        Freyd's free abelian category `freydCat A = fpCat (fpCat A)` are canonically equivalent
        via an equivalence compatible with the canonical embeddings of `A`.
    (2) Nondegenerate witness: there exists an additive category `A` with an object `X`
        whose identity morphism is distinct from the zero morphism. -/
theorem main :
    (∀ A : AdditiveCat,
      ∃ e : CatEquiv (adelmanCat A) (freydCat A).toCat,
        Nonempty (NatIso (funComp e.toFun (adelmanEmbed A)) (freydEmbed A))) ∧
    (∃ A : AdditiveCat, ∃ X : A.toCat.Obj, A.toCat.id X ≠ A.zero X X) := by
  sorry

end OMA.S_mo_454117
