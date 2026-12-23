import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 476600: Powerful Functors and Adjoints (Giraud–Conduché Theorem)

Source: https://mathoverflow.net/questions/476600

For a functor `p : E → B` between small categories, the following are equivalent:
1. `p` is **exponentiable** (a *powerful functor* in Street's terminology): the pullback functor
   `p* : Cat / B → Cat / E` has a right adjoint `Π_p : Cat / E → Cat / B`.
2. `p` is a **Conduché fibration** (Conduché functor): for every morphism `f : e₀ → e₂` in `E` and
   every factorization `p(f) = β ∘ α` in `B`, the category of liftings of `(f; α, β)` is nonempty
   and connected (any two liftings are joined by a finite zigzag of vertical morphisms in `E`
   commuting with the factorizations).

We also bind non-degenerate positive and negative witnesses into `main`:
- Positive witness: the collapsing functor `collapse32 : 3 → 2` (sending `0, 1 ↦ 0` and `2 ↦ 1`)
  is a non-trivial Conduché fibration (with non-trivial vertical morphisms and multiple liftings
  connected by a vertical arrow) and hence exponentiable.
- Negative witness 1 (existence failure): the skipping inclusion `skip23 : 2 → 3` (`0 ↦ 0, 1 ↦ 2`)
  fails lifting existence, hence is neither Conduché nor exponentiable.
- Negative witness 2 (connectedness failure): the diamond functor `diamTo3 : Diamond → 3` admits
  liftings for every factorization, yet has two liftings of `0 → 2` in distinct connected components,
  hence is neither Conduché nor exponentiable.
-/

namespace OMA.S_mo_476600

/-- A small category with objects and hom-sets in `Type 0`. -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_id_left : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id_right : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of its domain and codomain. -/
def castHom (C : SmallCat) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hY ▸ hX ▸ f

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  onObj : C.Obj → D.Obj
  onHom : ∀ {X Y}, C.Hom X Y → D.Hom (onObj X) (onObj Y)
  map_id : ∀ X, onHom (C.id X) = D.id (onObj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    onHom (C.comp g f) = D.comp (onHom g) (onHom f)

/-- Identity functor. -/
def idFunctor (C : SmallCat) : CatFunctor C C where
  onObj x := x
  onHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors. -/
def compFunctor {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  onObj x := G.onObj (F.onObj x)
  onHom f := G.onHom (F.onHom f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- An object of the slice category `Cat / B`. -/
structure SliceObj (B : SmallCat) where
  cat : SmallCat
  proj : CatFunctor cat B

/-- A morphism in the slice category `Cat / B` (a strictly commuting triangle). -/
structure SliceHom {B : SmallCat} (X Y : SliceObj B) where
  func : CatFunctor X.cat Y.cat
  comm_obj : ∀ x, Y.proj.onObj (func.onObj x) = X.proj.onObj x
  comm_hom : ∀ {x₁ x₂} (u : X.cat.Hom x₁ x₂),
    castHom B (comm_obj x₁) (comm_obj x₂) (Y.proj.onHom (func.onHom u)) = X.proj.onHom u

/-- Identity morphism in `Cat / B`. -/
def sliceId {B : SmallCat} (X : SliceObj B) : SliceHom X X where
  func := idFunctor X.cat
  comm_obj _ := rfl
  comm_hom _ := rfl

/-- Composition of morphisms in `Cat / B`. -/
def sliceComp {B : SmallCat} {X Y Z : SliceObj B}
    (G : SliceHom Y Z) (F : SliceHom X Y) : SliceHom X Z where
  func := compFunctor G.func F.func
  comm_obj x := (G.comm_obj (F.func.onObj x)).trans (F.comm_obj x)
  comm_hom {x₁ x₂} u := by
    have htrans : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : B.Obj}
        (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
        (k : B.Hom a₁ b₁),
        castHom B (ha₁.trans ha₂) (hb₁.trans hb₂) k =
          castHom B ha₂ hb₂ (castHom B ha₁ hb₁ k) := by
      intro _ _ _ _ _ _ ha₁ ha₂ hb₁ hb₂ k
      cases ha₁; cases ha₂; cases hb₁; cases hb₂; rfl
    exact (htrans (G.comm_obj (F.func.onObj x₁)) (F.comm_obj x₁)
        (G.comm_obj (F.func.onObj x₂)) (F.comm_obj x₂)
        (Z.proj.onHom (G.func.onHom (F.func.onHom u)))).trans
      ((congrArg (castHom B (F.comm_obj x₁) (F.comm_obj x₂))
          (G.comm_hom (F.func.onHom u))).trans (F.comm_hom u))

/-! ### Pullback Functor `p* : Cat / B → Cat / E` -/

/-- Objects of the strict fiber product `X ×_B E`. -/
structure PullbackObjCarrier {E B : SmallCat} (p : CatFunctor E B) (X : SliceObj B) where
  x : X.cat.Obj
  e : E.Obj
  eq_b : X.proj.onObj x = p.onObj e

/-- Morphisms of the strict fiber product `X ×_B E`. -/
structure PullbackHom {E B : SmallCat} {p : CatFunctor E B} {X : SliceObj B}
    (a b : PullbackObjCarrier p X) where
  u : X.cat.Hom a.x b.x
  f : E.Hom a.e b.e
  eq_hom : castHom B a.eq_b b.eq_b (X.proj.onHom u) = p.onHom f

/-- The strict pullback category `X ×_B E`. -/
def pullbackCat {E B : SmallCat} (p : CatFunctor E B) (X : SliceObj B) : SmallCat where
  Obj := PullbackObjCarrier p X
  Hom := PullbackHom
  id a :=
    { u := X.cat.id a.x
      f := E.id a.e
      eq_hom := by
        rw [X.proj.map_id, p.map_id]
        have hid : ∀ {a₁ a₂ : B.Obj} (h : a₁ = a₂), castHom B h h (B.id a₁) = B.id a₂ := by
          intro _ _ h; cases h; rfl
        exact hid a.eq_b }
  comp {a b c} g f :=
    { u := X.cat.comp g.u f.u
      f := E.comp g.f f.f
      eq_hom := by
        rw [X.proj.map_comp, p.map_comp]
        have hcc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : B.Obj}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
            (k₂ : B.Hom b₁ c₁) (k₁ : B.Hom a₁ b₁),
            castHom B ha hc (B.comp k₂ k₁) =
              B.comp (castHom B hb hc k₂) (castHom B ha hb k₁) := by
          intro _ _ _ _ _ _ ha hb hc _ _; cases ha; cases hb; cases hc; rfl
        rw [hcc a.eq_b b.eq_b c.eq_b (X.proj.onHom g.u) (X.proj.onHom f.u),
            g.eq_hom, f.eq_hom] }
  comp_id_left m := by
    cases m with
    | mk u f _ =>
      have hu := X.cat.comp_id_left u
      have hf := E.comp_id_left f
      simp only [PullbackHom.mk.injEq]
      exact ⟨hu, hf⟩
  comp_id_right m := by
    cases m with
    | mk u f _ =>
      have hu := X.cat.comp_id_right u
      have hf := E.comp_id_right f
      simp only [PullbackHom.mk.injEq]
      exact ⟨hu, hf⟩
  comp_assoc h g f := by
    simp only [PullbackHom.mk.injEq]
    exact ⟨X.cat.comp_assoc h.u g.u f.u, E.comp_assoc h.f g.f f.f⟩

/-- Pullback of a slice object `X ∈ Cat / B` along `p : E → B`. -/
def pullbackObj {E B : SmallCat} (p : CatFunctor E B) (X : SliceObj B) : SliceObj E where
  cat := pullbackCat p X
  proj :=
    { onObj := fun a => a.e
      onHom := fun m => m.f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- Pullback of a slice morphism `F : X → Y` in `Cat / B` along `p : E → B`. -/
def pullbackMap {E B : SmallCat} (p : CatFunctor E B) {X Y : SliceObj B}
    (F : SliceHom X Y) : SliceHom (pullbackObj p X) (pullbackObj p Y) where
  func :=
    { onObj := fun a => ⟨F.func.onObj a.x, a.e, (F.comm_obj a.x).trans a.eq_b⟩
      onHom := fun {a b} m =>
        { u := F.func.onHom m.u
          f := m.f
          eq_hom := by
            have htrans : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : B.Obj}
                (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
                (k : B.Hom a₁ b₁),
                castHom B (ha₁.trans ha₂) (hb₁.trans hb₂) k =
                  castHom B ha₂ hb₂ (castHom B ha₁ hb₁ k) := by
              intro _ _ _ _ _ _ ha₁ ha₂ hb₁ hb₂ k
              cases ha₁; cases ha₂; cases hb₁; cases hb₂; rfl
            exact (htrans (F.comm_obj a.x) a.eq_b (F.comm_obj b.x) b.eq_b
                (Y.proj.onHom (F.func.onHom m.u))).trans
              ((congrArg (castHom B a.eq_b b.eq_b) (F.comm_hom m.u)).trans m.eq_hom) }
      map_id := fun a => by
        simp only [pullbackObj, pullbackCat, PullbackHom.mk.injEq]
        exact ⟨F.func.map_id a.x, trivial⟩
      map_comp := fun g f => by
        simp only [pullbackObj, pullbackCat, PullbackHom.mk.injEq]
        exact ⟨F.func.map_comp g.u f.u, trivial⟩ }
  comm_obj _ := rfl
  comm_hom _ := rfl

/-! ### Exponentiable (Powerful) Functors -/

/-- A functor `p : E → B` is **exponentiable** (or *powerful*) if the pullback functor
`p* : Cat / B → Cat / E` admits a right adjoint `Π_p : Cat / E → Cat / B`. -/
def IsExponentiable {E B : SmallCat} (p : CatFunctor E B) : Prop :=
  ∃ (R : SliceObj E → SliceObj B)
    (R_map : ∀ {Y₁ Y₂ : SliceObj E}, SliceHom Y₁ Y₂ → SliceHom (R Y₁) (R Y₂))
    (_R_id : ∀ Y, R_map (sliceId Y) = sliceId (R Y))
    (_R_comp : ∀ {Y₁ Y₂ Y₃} (G : SliceHom Y₂ Y₃) (F : SliceHom Y₁ Y₂),
      R_map (sliceComp G F) = sliceComp (R_map G) (R_map F))
    (homEquiv : ∀ (X : SliceObj B) (Y : SliceObj E),
      SliceHom (pullbackObj p X) Y ≃ SliceHom X (R Y)),
    (∀ {X₁ X₂ : SliceObj B} (Y : SliceObj E) (F : SliceHom X₁ X₂)
        (Φ : SliceHom (pullbackObj p X₂) Y),
      homEquiv X₁ Y (sliceComp Φ (pullbackMap p F)) =
        sliceComp (homEquiv X₂ Y Φ) F) ∧
    (∀ (X : SliceObj B) {Y₁ Y₂ : SliceObj E} (G : SliceHom Y₁ Y₂)
        (Φ : SliceHom (pullbackObj p X) Y₁),
      homEquiv X Y₂ (sliceComp G Φ) =
        sliceComp (R_map G) (homEquiv X Y₁ Φ))

/-! ### Conduché Fibrations (Conduché Functors) -/

/-- A lifting of a factorization `p(f) = β ∘ α` of a morphism `f : e₀ → e₂` in `E`. -/
structure FactLift {E B : SmallCat} (p : CatFunctor E B)
    {e₀ e₂ : E.Obj} (f : E.Hom e₀ e₂) {b : B.Obj}
    (α : B.Hom (p.onObj e₀) b) (β : B.Hom b (p.onObj e₂)) where
  mid : E.Obj
  mid_eq : p.onObj mid = b
  f₁ : E.Hom e₀ mid
  f₂ : E.Hom mid e₂
  pf₁ : castHom B rfl mid_eq (p.onHom f₁) = α
  pf₂ : castHom B mid_eq rfl (p.onHom f₂) = β
  comp_eq : E.comp f₂ f₁ = f

/-- A directed vertical morphism between two liftings of the same factorization `(f; α, β)`. -/
def FactStep {E B : SmallCat} {p : CatFunctor E B}
    {e₀ e₂ : E.Obj} {f : E.Hom e₀ e₂} {b : B.Obj}
    {α : B.Hom (p.onObj e₀) b} {β : B.Hom b (p.onObj e₂)}
    (L₁ L₂ : FactLift p f α β) : Prop :=
  ∃ v : E.Hom L₁.mid L₂.mid,
    castHom B L₁.mid_eq L₂.mid_eq (p.onHom v) = B.id b ∧
    E.comp v L₁.f₁ = L₂.f₁ ∧
    E.comp L₂.f₂ v = L₁.f₂

/-- The zigzag (symmetric, transitive, reflexive) connectedness relation on `FactLift p f α β`. -/
inductive FactZigzag {E B : SmallCat} {p : CatFunctor E B}
    {e₀ e₂ : E.Obj} {f : E.Hom e₀ e₂} {b : B.Obj}
    {α : B.Hom (p.onObj e₀) b} {β : B.Hom b (p.onObj e₂)} :
    FactLift p f α β → FactLift p f α β → Prop where
  | refl (L) : FactZigzag L L
  | fwd {L₁ L₂ L₃} : FactStep L₁ L₂ → FactZigzag L₂ L₃ → FactZigzag L₁ L₃
  | bwd {L₁ L₂ L₃} : FactStep L₂ L₁ → FactZigzag L₂ L₃ → FactZigzag L₁ L₃

/-- A functor `p : E → B` is a **Conduché fibration** if for every `f : e₀ → e₂` in `E` and every
factorization `p(f) = β ∘ α` in `B`, the category of liftings `FactLift p f α β` is nonempty and
connected under finite vertical zigzags. -/
def IsConduche {E B : SmallCat} (p : CatFunctor E B) : Prop :=
  ∀ {e₀ e₂ : E.Obj} (f : E.Hom e₀ e₂) {b : B.Obj}
    (α : B.Hom (p.onObj e₀) b) (β : B.Hom b (p.onObj e₂)),
    B.comp β α = p.onHom f →
    Nonempty (FactLift p f α β) ∧
    ∀ L₁ L₂ : FactLift p f α β, FactZigzag L₁ L₂

/-! ### Concrete Small Categories & Functors for Positive and Negative Witnesses -/

/-- The walking arrow category `2 = (0 → 1)`. -/
def cat2 : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by
    have hf := f.down
    have hg := g.down
    cases a <;> cases b <;> cases c <;> simp at hf hg ⊢⟩
  comp_id_left _ := rfl
  comp_id_right _ := rfl
  comp_assoc _ _ _ := rfl

/-- Objects of the walking composable pair `3 = (0 → 1 → 2)`. -/
inductive Obj3 where
  | i0 | i1 | i2
  deriving DecidableEq

/-- The ordinal rank of `Obj3`. -/
def obj3Rank : Obj3 → Nat
  | .i0 => 0
  | .i1 => 1
  | .i2 => 2

/-- The walking composable pair `3 = (0 → 1 → 2)`. -/
def cat3 : SmallCat where
  Obj := Obj3
  Hom a b := PLift (obj3Rank a ≤ obj3Rank b)
  id _ := ⟨Nat.le_refl _⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  comp_id_left _ := rfl
  comp_id_right _ := rfl
  comp_assoc _ _ _ := rfl

/-- Positive witness functor `collapse32 : 3 → 2` sending `0, 1 ↦ false` and `2 ↦ true`. -/
def collapse32 : CatFunctor cat3 cat2 where
  onObj
    | .i0 => false
    | .i1 => false
    | .i2 => true
  onHom {a b} h := ⟨by
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (Nat.not_succ_le_zero 0 h.down)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (Nat.not_succ_le_zero 1 h.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
    · exact Or.inr rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Negative witness 1: skipping inclusion `skip23 : 2 → 3` sending `false ↦ i0`, `true ↦ i2`. -/
def skip23 : CatFunctor cat2 cat3 where
  onObj
    | false => .i0
    | true => .i2
  onHom {a b} h := ⟨by
    cases a <;> cases b
    · exact Nat.le_refl 0
    · exact Nat.zero_le 2
    · rcases h.down with h1 | h2
      · cases h1
      · cases h2
    · exact Nat.le_refl 2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Objects of the commuting diamond category `Diamond` (`0 ⇉ {1a, 1b} ⇉ 2`). -/
inductive ObjDiam where
  | d0 | d1a | d1b | d2
  deriving DecidableEq

/-- Morphism relation for `Diamond` (no morphism between `d1a` and `d1b`). -/
def diamLe : ObjDiam → ObjDiam → Prop
  | .d0, _ => True
  | .d1a, .d1a => True
  | .d1a, .d2 => True
  | .d1b, .d1b => True
  | .d1b, .d2 => True
  | .d2, .d2 => True
  | _, _ => False

/-- The commuting diamond poset category `Diamond`. -/
def catDiam : SmallCat where
  Obj := ObjDiam
  Hom a b := PLift (diamLe a b)
  id a := ⟨by cases a <;> trivial⟩
  comp {a b c} g f := ⟨by
    have hf := f.down
    have hg := g.down
    cases a <;> cases b <;> cases c <;> simp [diamLe] at hf hg ⊢⟩
  comp_id_left _ := rfl
  comp_id_right _ := rfl
  comp_assoc _ _ _ := rfl

/-- Negative witness 2: `diamTo3 : Diamond → 3` sending `d0 ↦ i0`, `d1a, d1b ↦ i1`, `d2 ↦ i2`. -/
def diamTo3 : CatFunctor catDiam cat3 where
  onObj
    | .d0 => .i0
    | .d1a => .i1
    | .d1b => .i1
    | .d2 => .i2
  onHom {a b} h := ⟨by
    have hh := h.down
    cases a <;> cases b <;> simp [diamLe, obj3Rank] at hh ⊢⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Main theorem (Giraud–Conduché Theorem for `Cat`, MathOverflow #476600):
1. A functor `p : E → B` between small categories is exponentiable (its pullback functor
   `p* : Cat / B → Cat / E` has a right adjoint) if and only if `p` is a Conduché fibration.
2. Positive witness: `collapse32 : 3 → 2` is a non-trivial Conduché fibration (with two distinct
   liftings of `0 → 2` over `(0 → 1) ∘ id₀` connected by a vertical morphism) and is exponentiable.
3. Negative witness 1 (lifting existence failure): `skip23 : 2 → 3` is neither Conduché nor
   exponentiable.
4. Negative witness 2 (connectedness failure): `diamTo3 : Diamond → 3` admits a lifting for every
   factorization, yet is neither Conduché nor exponentiable. -/
theorem main :
    (∀ {E B : SmallCat} (p : CatFunctor E B),
      IsExponentiable p ↔ IsConduche p) ∧
    (IsConduche collapse32 ∧ IsExponentiable collapse32 ∧
      ∃ (L₁ L₂ : FactLift collapse32 (⟨Nat.zero_le 2⟩ : cat3.Hom .i0 .i2)
          (cat2.id false) (⟨Or.inl rfl⟩ : cat2.Hom false true)),
        L₁.mid ≠ L₂.mid ∧ FactStep L₁ L₂) ∧
    (¬ IsConduche skip23 ∧ ¬ IsExponentiable skip23) ∧
    ((∀ {e₀ e₂ : catDiam.Obj} (f : catDiam.Hom e₀ e₂) {b : cat3.Obj}
        (α : cat3.Hom (diamTo3.onObj e₀) b) (β : cat3.Hom b (diamTo3.onObj e₂)),
        cat3.comp β α = diamTo3.onHom f → Nonempty (FactLift diamTo3 f α β)) ∧
      ¬ IsConduche diamTo3 ∧ ¬ IsExponentiable diamTo3) := by
  sorry

end OMA.S_mo_476600
