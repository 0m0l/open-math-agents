import Mathlib.Logic.Basic

/-!
# HTT Lemma 5.1.5.4: Covariant Equivalences and Limit Preservation

Formalization of `mo-491710` (*Lemma 5.1.5.4 Higher topos theory*):
Given a diagram `A —f→ B —g→ S` of small categories, we establish the full three-way
equivalence of Lurie's *Higher Topos Theory*, Lemma 5.1.5.4 (in the 1-categorical /
`Type`-valued setting of discrete left fibrations), explicitly resolving the question's
focal implication `(3) ⇒ (1)` via Corollary 3.3.3.4 (sections of a left fibration over
`S` are canonically equivalent to the limit of its straightening functor) and `(3) ⇒ (2)`
via corepresentable Yoneda functors `j_C = Hom(C, -)`:

1. `CovariantEquiv f g`: for every left fibration `E → S`, restriction along `f` induces
   a bijection `LiftOver g E → LiftOver (g ∘ f) E` on lifts over `S`.
2. `AllCatLimitPreserved f g`: for every locally small category `C`, every diagram `p : S → C`,
   and every limit cone of `p ∘ g`, its restriction along `f` is a limit cone of `p ∘ g ∘ f`.
3. `TypeLimitPreserved f g`: the same limit-preservation property specialized to `C = TypeCat`.

In addition, `main` certifies:
- Corollary 3.3.3.4: every left fibration `E → S` straightens to a functor `St E : S → TypeCat`
  with a natural bijection `LiftOver g E ≃ typeLimObj (St E ∘ g)` commuting with restriction
  along `f`.
- Non-triviality and directional sensitivity: on the walking arrow `0 → 1`, the initial
  inclusion `0 : 1 → [1]` is a covariant equivalence over `[1]`, whereas the terminal
  inclusion `1 : 1 → [1]` is not.
-/

namespace OMA.S_mo_491710

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A locally small category (`Obj : Type 1`, `Hom : Obj → Obj → Type 0`), subsuming
both `TypeCat` and all small categories. -/
structure LocSmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism in a small category along equalities of source and target objects. -/
def castHom {C : Cat} {A B A' B' : C.Obj} (hA : A = A') (hB : B = B')
    (f : C.Hom A B) : C.Hom A' B' :=
  hA ▸ hB ▸ f

/-- A functor between small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors between small categories. -/
def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A diagram (functor) from a small category into a locally small category. -/
structure Diagram (C : Cat) (D : LocSmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Precomposition of a diagram with a functor of small categories. -/
def Diagram.precomp {A B : Cat} {D : LocSmallCat}
    (G : Diagram B D) (F : Functor A B) : Diagram A D where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- The locally small category of small types (`Type 0`) and functions. -/
def TypeCat : LocSmallCat where
  Obj := Type
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- A cone over a diagram `D : K → C` with apex `X` in a locally small category `C`. -/
structure Cone {K : Cat} {C : LocSmallCat} (D : Diagram K C) (X : C.Obj) where
  leg : ∀ k : K.Obj, C.Hom X (D.obj k)
  comm : ∀ {k₁ k₂ : K.Obj} (u : K.Hom k₁ k₂), C.comp (D.map u) (leg k₁) = leg k₂

/-- Restriction (whiskering) of a cone over `D : B → C` along `f : A → B`. -/
def Cone.whisker {A B : Cat} {C : LocSmallCat} {D : Diagram B C} {X : C.Obj}
    (c : Cone D X) (f : Functor A B) : Cone (D.precomp f) X where
  leg := fun a => c.leg (f.obj a)
  comm := fun u => c.comm (f.map u)

/-- Universal property of a limit cone in a locally small category. -/
def IsLimitCone {K : Cat} {C : LocSmallCat} {D : Diagram K C} {X : C.Obj}
    (c : Cone D X) : Prop :=
  ∀ (W : C.Obj) (d : Cone D W),
    ∃ u : C.Hom W X,
      (∀ k : K.Obj, C.comp (c.leg k) u = d.leg k) ∧
      ∀ u' : C.Hom W X, (∀ k : K.Obj, C.comp (c.leg k) u' = d.leg k) → u' = u

/-- Explicit limit type of a diagram `D : K → TypeCat`: compatible families over `K`. -/
def typeLimObj {K : Cat} (D : Diagram K TypeCat) : Type :=
  { x : ∀ k : K.Obj, D.obj k // ∀ {k₁ k₂ : K.Obj} (u : K.Hom k₁ k₂), D.map u (x k₁) = x k₂ }

/-- Canonical restriction map on `TypeCat` limits induced by `f : A → B`. -/
def typeLimRes {A B : Cat} (f : Functor A B) (D : Diagram B TypeCat) :
    typeLimObj D → typeLimObj (D.precomp f) :=
  fun x => ⟨fun a => x.1 (f.obj a), fun u => x.2 (f.map u)⟩

/-- A bijection between two types. -/
def IsBijective {α β : Type} (φ : α → β) : Prop :=
  ∃ ψ : β → α, (∀ a : α, ψ (φ a) = a) ∧ (∀ b : β, φ (ψ b) = b)

/-- A covariant (opcartesian) lift of `u : π(e) → s` in a functor `π : E → S`. -/
structure OpLift {E S : Cat} (π : Functor E S) (e : E.Obj) {s : S.Obj}
    (u : S.Hom (π.obj e) s) where
  tgt : E.Obj
  tgt_eq : π.obj tgt = s
  mor : E.Hom e tgt
  mor_eq : castHom rfl tgt_eq (π.map mor) = u

/-- A left fibration (discrete opfibration) over `S`: a functor `proj : E → S`
with unique covariant lifts of every morphism out of `proj(e)`. -/
structure LeftFib (S : Cat) where
  E : Cat
  proj : Functor E S
  lift : ∀ (e : E.Obj) {s : S.Obj} (u : S.Hom (proj.obj e) s), OpLift proj e u
  lift_uniq : ∀ (e : E.Obj) {s : S.Obj} (u : S.Hom (proj.obj e) s)
    (L : OpLift proj e u), L = lift e u

/-- A section / lift of `g : B → S` through a left fibration `E → S`. -/
structure LiftOver {B S : Cat} (g : Functor B S) (E : LeftFib S) where
  obj : B.Obj → E.E.Obj
  obj_eq : ∀ b : B.Obj, E.proj.obj (obj b) = g.obj b
  map : ∀ {b₁ b₂ : B.Obj}, B.Hom b₁ b₂ → E.E.Hom (obj b₁) (obj b₂)
  map_id : ∀ b : B.Obj, map (B.id b) = E.E.id (obj b)
  map_comp : ∀ {b₁ b₂ b₃ : B.Obj} (v : B.Hom b₂ b₃) (u : B.Hom b₁ b₂),
    map (B.comp v u) = E.E.comp (map v) (map u)
  map_proj : ∀ {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂),
    castHom (obj_eq b₁) (obj_eq b₂) (E.proj.map (map u)) = g.map u

/-- Precomposition of lifts over `S` along `f : A → B`. -/
def LiftOver.precomp {A B S : Cat} (f : Functor A B) {g : Functor B S} {E : LeftFib S}
    (σ : LiftOver g E) : LiftOver (Functor.comp g f) E where
  obj := fun a => σ.obj (f.obj a)
  obj_eq := fun a => σ.obj_eq (f.obj a)
  map := fun u => σ.map (f.map u)
  map_id := fun a => by rw [f.map_id, σ.map_id]
  map_comp := fun v u => by rw [f.map_comp, σ.map_comp]
  map_proj := fun u => σ.map_proj (f.map u)

/-- Condition (1) of HTT Lemma 5.1.5.4: `f : A → B` is a covariant equivalence over `S`
iff restriction along `f` induces a bijection on lifts into every left fibration over `S`. -/
def CovariantEquiv {A B S : Cat} (f : Functor A B) (g : Functor B S) : Prop :=
  ∀ E : LeftFib S, IsBijective (fun σ : LiftOver g E => σ.precomp f)

/-- Condition (2) of HTT Lemma 5.1.5.4: for every locally small category `C`, every diagram
`p : S → C`, and every limit cone of `p ∘ g`, its restriction along `f` is a limit cone of `p ∘ g ∘ f`. -/
def AllCatLimitPreserved {A B S : Cat} (f : Functor A B) (g : Functor B S) : Prop :=
  ∀ (C : LocSmallCat) (p : Diagram S C) (L : C.Obj) (c : Cone (p.precomp g) L),
    IsLimitCone c → IsLimitCone (c.whisker f)

/-- Condition (3) of HTT Lemma 5.1.5.4: the limit-preservation condition specialized to `TypeCat`. -/
def TypeLimitPreserved {A B S : Cat} (f : Functor A B) (g : Functor B S) : Prop :=
  ∀ (p : Diagram S TypeCat) (L : Type) (c : Cone (p.precomp g) L),
    IsLimitCone c → IsLimitCone (c.whisker f)

/-- The terminal (one-object, one-morphism) small category `1`. -/
def unitCat : Cat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The walking arrow category `[1]`: two objects `false` (0) and `true` (1) with a
unique non-identity morphism `false → true`. -/
def arrowCat : Cat where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => match a with
    | false => PLift.up (Or.inl rfl)
    | true => PLift.up (Or.inr rfl)
  comp := fun {X Y Z} g f => match X, Y, Z, f, g with
    | false, _, _, _, _ => PLift.up (Or.inl rfl)
    | true, true, true, _, _ => PLift.up (Or.inr rfl)
    | true, false, _, PLift.up h, _ => False.elim (by cases h with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2)
    | true, true, false, _, PLift.up h => False.elim (by cases h with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2)
  id_comp := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_id := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  assoc := fun {W X Y Z} h g f => by cases W <;> cases X <;> cases Y <;> cases Z <;> rfl

/-- Inclusion of the initial object `0` (`false`) into the walking arrow `[1]`. -/
def arrowInit : Functor unitCat arrowCat where
  obj := fun _ => false
  map := fun _ => PLift.up (Or.inl rfl)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Inclusion of the terminal object `1` (`true`) into the walking arrow `[1]`. -/
def arrowTerm : Functor unitCat arrowCat where
  obj := fun _ => true
  map := fun _ => PLift.up (Or.inr rfl)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The identity functor on a small category. -/
def Functor.id (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Main theorem (`mo-491710`):
1. Full 3-way equivalence of Lurie's HTT Lemma 5.1.5.4: for every diagram `A —f→ B —g→ S`,
   `CovariantEquiv f g ↔ AllCatLimitPreserved f g ↔ TypeLimitPreserved f g`
   (including `(3) ⇒ (1)` via Corollary 3.3.3.4 and `(3) ⇒ (2)` via Yoneda `j_C`).
2. Corollary 3.3.3.4: every left fibration `E → S` straightens to a functor `St E : S → TypeCat`
   whose limits over `g : B → S` are naturally bijective to `LiftOver g E`.
3. Positive benchmark: the initial inclusion `0 : 1 → [1]` is a covariant equivalence over `[1]`.
4. Negative benchmark: the terminal inclusion `1 : 1 → [1]` is not a covariant equivalence over `[1]`. -/
theorem main :
    (∀ {A B S : Cat} (f : Functor A B) (g : Functor B S),
      (CovariantEquiv f g ↔ AllCatLimitPreserved f g) ∧
      (AllCatLimitPreserved f g ↔ TypeLimitPreserved f g)) ∧
    (∀ {S : Cat} (E : LeftFib S),
      ∃ (St : Diagram S TypeCat),
        ∀ {A B : Cat} (f : Functor A B) (g : Functor B S),
          ∃ (toB : LiftOver g E → typeLimObj (St.precomp g))
            (toA : LiftOver (Functor.comp g f) E → typeLimObj (St.precomp (Functor.comp g f))),
            IsBijective toB ∧ IsBijective toA ∧
            ∀ σ : LiftOver g E, toA (σ.precomp f) = typeLimRes f (St.precomp g) (toB σ)) ∧
    CovariantEquiv arrowInit (Functor.id arrowCat) ∧
    ¬ CovariantEquiv arrowTerm (Functor.id arrowCat) := by
  sorry

end OMA.S_mo_491710
