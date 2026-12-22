import Mathlib.Init

/-!
# MathOverflow 295318: Double-categorical refinement of the twisted arrow category

Given a category `C`, the twisted arrow category `Tw(C)` refines to a strict
double category `TTw(C)` whose objects are morphisms of `C`, vertical morphisms
act contravariantly on the domain (left), horizontal morphisms act covariantly
on the codomain (right), and 2-cells (squares) are commuting rectangles uniquely
determined by associativity in `C`. More generally, for functors `F : D -> C`
and `G : E -> C`, the relative twisted comma category `Tw(F, G)` refines to a
strict double category `TTw(F, G)`.

The relative construction is the double Grothendieck construction for the
profunctor (d,e) ↦ Hom(Fd,Ge), with the contravariant variable vertical.
We make this identification precise by characterizing the lifts of every
base rectangle from a given initial element. The opposite element is forced
by the action of the profunctor, and the lifted square is unique.
The absolute double nerve is total décalage of the nerve with the first
simplicial direction reversed, as encoded by FinMono.join.
These descriptions follow the comments of M. Shulman and T. Poguntke at
https://mathoverflow.net/questions/295318 .

We formalize from first principles (pure `Mathlib.Init`, constructive):
1. Small categories, functors, opposite categories, and strict double categories
   with full vertical/horizontal composition laws and the strict interchange law.
2. The relative twisted comma category `Tw(F, G)` and its strict double-category
   refinement `TTw(F, G)`, specializing at `F = G = Id_C` to `Tw(C)` and `TTw(C)`.
3. The simplex category `Delta`, simplicial sets, bisimplicial sets, the nerve
   functor `N`, the double nerve functor `NN`, the join bisimplicial nerve
   `N_join(C)([m], [n]) = N(C)([m]^op * [n]) = N(C)([m + n + 1])`, the relative
   bisimplicial nerve `N_rel(F, G)`, and the diagonal functor `d`.
4. The four structural isomorphisms:
   - `NN(TTw(C)) ~= N_join(C)` as bisimplicial sets,
   - `NN(TTw(F, G)) ~= N_rel(F, G)` as bisimplicial sets,
   - `d(NN(TTw(F, G))) ~= N(Tw(F, G))` as simplicial sets,
   - `d(N_join(C)) ~= N(Tw(C))` as simplicial sets (edgewise subdivision).
5. Non-vacuity and exact combinatorial witness on the walking arrow category `2`:
   `|NN(TTw(2))([m], [n])| = m + n + 3` and `|N(Tw(2))_k| = 2k + 3`.
-/

namespace OMA.S_mo_295318

/-- Constructive equivalence (bijection) between two types. -/
structure TypeEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- A small category with explicit identity, composition, and laws. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- The opposite category `C^op`. -/
def SmallCat.op (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom x y := C.Hom y x
  id := C.id
  comp g f := C.comp f g
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc h g f := (C.assoc f g h).symm

/-- A functor between small categories. -/
structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor on a small category. -/
def SmallFunctor.id (C : SmallCat) : SmallFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Transport a morphism along an equality of codomains. -/
def castCod {C : SmallCat} {a b₁ b₂ : C.Obj} (h : b₁ = b₂) (f : C.Hom a b₁) :
    C.Hom a b₂ :=
  h ▸ f

/-- Transport a morphism along an equality of domains. -/
def castDom {C : SmallCat} {a₁ a₂ b : C.Obj} (h : a₁ = a₂) (f : C.Hom a₁ b) :
    C.Hom a₂ b :=
  h ▸ f

/-- A strict double category with objects, vertical/horizontal morphisms,
2-cells (squares), and strict unit, associativity, and interchange laws. -/
structure StrictDoubleCat where
  Obj : Type
  VHom : Obj → Obj → Type
  vId : ∀ x : Obj, VHom x x
  vComp : ∀ {x y z : Obj}, VHom y z → VHom x y → VHom x z
  vId_comp : ∀ {x y : Obj} (u : VHom x y), vComp (vId y) u = u
  vComp_id : ∀ {x y : Obj} (u : VHom x y), vComp u (vId x) = u
  vAssoc : ∀ {w x y z : Obj} (u₃ : VHom y z) (u₂ : VHom x y) (u₁ : VHom w x),
    vComp (vComp u₃ u₂) u₁ = vComp u₃ (vComp u₂ u₁)
  HHom : Obj → Obj → Type
  hId : ∀ x : Obj, HHom x x
  hComp : ∀ {x y z : Obj}, HHom y z → HHom x y → HHom x z
  hId_comp : ∀ {x y : Obj} (v : HHom x y), hComp (hId y) v = v
  hComp_id : ∀ {x y : Obj} (v : HHom x y), hComp v (hId x) = v
  hAssoc : ∀ {w x y z : Obj} (v₃ : HHom y z) (v₂ : HHom x y) (v₁ : HHom w x),
    hComp (hComp v₃ v₂) v₁ = hComp v₃ (hComp v₂ v₁)
  Square : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ : Obj},
    HHom x₀₀ x₀₁ → HHom x₁₀ x₁₁ → VHom x₀₀ x₁₀ → VHom x₀₁ x₁₁ → Type
  sqVId : ∀ {x y : Obj} (h : HHom x y), Square h h (vId x) (vId y)
  sqHId : ∀ {x y : Obj} (v : VHom x y), Square (hId x) (hId y) v v
  sqVComp : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ : Obj}
    {h₀ : HHom x₀₀ x₀₁} {h₁ : HHom x₁₀ x₁₁} {h₂ : HHom x₂₀ x₂₁}
    {v₁ : VHom x₀₀ x₁₀} {v₂ : VHom x₀₁ x₁₁}
    {v₁' : VHom x₁₀ x₂₀} {v₂' : VHom x₁₁ x₂₁},
    Square h₀ h₁ v₁ v₂ → Square h₁ h₂ v₁' v₂' →
    Square h₀ h₂ (vComp v₁' v₁) (vComp v₂' v₂)
  sqHComp : ∀ {x₀₀ x₀₁ x₀₂ x₁₀ x₁₁ x₁₂ : Obj}
    {h₁ : HHom x₀₀ x₀₁} {h₂ : HHom x₀₁ x₀₂}
    {h₁' : HHom x₁₀ x₁₁} {h₂' : HHom x₁₁ x₁₂}
    {v₀ : VHom x₀₀ x₁₀} {v₁ : VHom x₀₁ x₁₁} {v₂ : VHom x₀₂ x₁₂},
    Square h₁ h₁' v₀ v₁ → Square h₂ h₂' v₁ v₂ →
    Square (hComp h₂ h₁) (hComp h₂' h₁') v₀ v₂
  sqVId_comp : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ : Obj}
    {h₀ : HHom x₀₀ x₀₁} {h₁ : HHom x₁₀ x₁₁}
    {v₁ : VHom x₀₀ x₁₀} {v₂ : VHom x₀₁ x₁₁}
    (s : Square h₀ h₁ v₁ v₂),
    sqVComp s (sqVId h₁) ≍ s
  sqVComp_id : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ : Obj}
    {h₀ : HHom x₀₀ x₀₁} {h₁ : HHom x₁₀ x₁₁}
    {v₁ : VHom x₀₀ x₁₀} {v₂ : VHom x₀₁ x₁₁}
    (s : Square h₀ h₁ v₁ v₂),
    sqVComp (sqVId h₀) s ≍ s
  sqVAssoc : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ x₃₀ x₃₁ : Obj}
    {h₀ : HHom x₀₀ x₀₁} {h₁ : HHom x₁₀ x₁₁}
    {h₂ : HHom x₂₀ x₂₁} {h₃ : HHom x₃₀ x₃₁}
    {v₁ : VHom x₀₀ x₁₀} {w₁ : VHom x₀₁ x₁₁}
    {v₂ : VHom x₁₀ x₂₀} {w₂ : VHom x₁₁ x₂₁}
    {v₃ : VHom x₂₀ x₃₀} {w₃ : VHom x₂₁ x₃₁}
    (s₁ : Square h₀ h₁ v₁ w₁) (s₂ : Square h₁ h₂ v₂ w₂)
    (s₃ : Square h₂ h₃ v₃ w₃),
    sqVComp (sqVComp s₁ s₂) s₃ ≍ sqVComp s₁ (sqVComp s₂ s₃)
  sqHId_comp : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ : Obj}
    {h₀ : HHom x₀₀ x₀₁} {h₁ : HHom x₁₀ x₁₁}
    {v₁ : VHom x₀₀ x₁₀} {v₂ : VHom x₀₁ x₁₁}
    (s : Square h₀ h₁ v₁ v₂),
    sqHComp s (sqHId v₂) ≍ s
  sqHComp_id : ∀ {x₀₀ x₀₁ x₁₀ x₁₁ : Obj}
    {h₀ : HHom x₀₀ x₀₁} {h₁ : HHom x₁₀ x₁₁}
    {v₁ : VHom x₀₀ x₁₀} {v₂ : VHom x₀₁ x₁₁}
    (s : Square h₀ h₁ v₁ v₂),
    sqHComp (sqHId v₁) s ≍ s
  sqHAssoc : ∀ {x₀₀ x₀₁ x₀₂ x₀₃ x₁₀ x₁₁ x₁₂ x₁₃ : Obj}
    {h₁ : HHom x₀₀ x₀₁} {h₂ : HHom x₀₁ x₀₂} {h₃ : HHom x₀₂ x₀₃}
    {k₁ : HHom x₁₀ x₁₁} {k₂ : HHom x₁₁ x₁₂} {k₃ : HHom x₁₂ x₁₃}
    {v₀ : VHom x₀₀ x₁₀} {v₁ : VHom x₀₁ x₁₁}
    {v₂ : VHom x₀₂ x₁₂} {v₃ : VHom x₀₃ x₁₃}
    (s₁ : Square h₁ k₁ v₀ v₁) (s₂ : Square h₂ k₂ v₁ v₂)
    (s₃ : Square h₃ k₃ v₂ v₃),
    sqHComp (sqHComp s₁ s₂) s₃ ≍ sqHComp s₁ (sqHComp s₂ s₃)
  interchange : ∀ {x₀₀ x₀₁ x₀₂ x₁₀ x₁₁ x₁₂ x₂₀ x₂₁ x₂₂ : Obj}
    {h₀₁ : HHom x₀₀ x₀₁} {h₀₂ : HHom x₀₁ x₀₂}
    {h₁₁ : HHom x₁₀ x₁₁} {h₁₂ : HHom x₁₁ x₁₂}
    {h₂₁ : HHom x₂₀ x₂₁} {h₂₂ : HHom x₂₁ x₂₂}
    {v₁₀ : VHom x₀₀ x₁₀} {v₁₁ : VHom x₀₁ x₁₁} {v₁₂ : VHom x₀₂ x₁₂}
    {v₂₀ : VHom x₁₀ x₂₀} {v₂₁ : VHom x₁₁ x₂₁} {v₂₂ : VHom x₁₂ x₂₂}
    (s₀₀ : Square h₀₁ h₁₁ v₁₀ v₁₁) (s₀₁ : Square h₀₂ h₁₂ v₁₁ v₁₂)
    (s₁₀ : Square h₁₁ h₂₁ v₂₀ v₂₁) (s₁₁ : Square h₁₂ h₂₂ v₂₁ v₂₂),
    sqVComp (sqHComp s₀₀ s₀₁) (sqHComp s₁₀ s₁₁) ≍
    sqHComp (sqVComp s₀₀ s₁₀) (sqVComp s₀₁ s₁₁)

/-- Objects of the relative twisted comma category `Tw(F, G)` and its double
refinement `TTw(F, G)`: triples `(d, e, f : F(d) -> G(e))`. -/
structure TwObj {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C) where
  d : D.Obj
  e : E.Obj
  hom : C.Hom (F.obj d) (G.obj e)

/-- Morphisms in `Tw(F, G)` from `(d, e, f)` to `(d', e', f')`: pairs
`(u : d' -> d, v : e -> e')` with `G(v) ∘ f ∘ F(u) = f'`. -/
structure TwHom {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C)
    (x y : TwObj F G) where
  u : D.Hom y.d x.d
  v : E.Hom x.e y.e
  comm : C.comp (G.map v) (C.comp x.hom (F.map u)) = y.hom

/-- The relative twisted comma category `Tw(F, G)`. -/
def TwCat {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C) : SmallCat where
  Obj := TwObj F G
  Hom := TwHom F G
  id x :=
    { u := D.id x.d
      v := E.id x.e
      comm := by
        rw [F.map_id, G.map_id, C.comp_id, C.id_comp] }
  comp g f :=
    { u := D.comp f.u g.u
      v := E.comp g.v f.v
      comm := by
        rw [F.map_comp, G.map_comp, ← C.assoc _ (F.map f.u), C.assoc (G.map g.v), ← C.assoc (G.map f.v), f.comm, g.comm] }
  id_comp f := by
    cases f with
    | mk u v comm =>
      simp only [TwHom.mk.injEq]
      exact ⟨D.comp_id u, E.id_comp v⟩
  comp_id f := by
    cases f with
    | mk u v comm =>
      simp only [TwHom.mk.injEq]
      exact ⟨D.id_comp u, E.comp_id v⟩
  assoc h g f := by
    simp only [TwHom.mk.injEq]
    exact ⟨(D.assoc f.u g.u h.u).symm, E.assoc h.v g.v f.v⟩

/-- The classical twisted arrow category `Tw(C) = Tw(Id_C, Id_C)`. -/
def TwCatId (C : SmallCat) : SmallCat :=
  TwCat (SmallFunctor.id C) (SmallFunctor.id C)

/-- Vertical morphisms in `TTw(F, G)`: contravariant arrows on the left (`D`)
keeping the right object (`E`) fixed. -/
structure TTwVHom {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C)
    (x y : TwObj F G) where
  u : D.Hom y.d x.d
  he : y.e = x.e
  comm : C.comp x.hom (F.map u) = castCod (congrArg G.obj he) y.hom

/-- Horizontal morphisms in `TTw(F, G)`: covariant arrows on the right (`E`)
keeping the left object (`D`) fixed. -/
structure TTwHHom {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C)
    (x y : TwObj F G) where
  v : E.Hom x.e y.e
  hd : y.d = x.d
  comm : C.comp (G.map v) x.hom = castDom (congrArg F.obj hd) y.hom

/-- 2-cells (squares) in `TTw(F, G)`: compatibility of opposite left/right
morphisms around a rectangle. -/
structure TTwSquare {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
    (top : TTwHHom F G x₀₀ x₀₁) (bot : TTwHHom F G x₁₀ x₁₁)
    (left : TTwVHom F G x₀₀ x₁₀) (right : TTwVHom F G x₀₁ x₁₁) : Type where
  hu : castDom bot.hd (castCod top.hd right.u) = left.u
  hv : castDom left.he (castCod right.he bot.v) = top.v

/-- The strict double category `TTw(F, G)` refining `Tw(F, G)`. -/
def TTwDoubleCat {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C) :
    StrictDoubleCat :=
  let ttwSquare_heq :
    ∀ {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
      {t₁ t₂ : TTwHHom F G x₀₀ x₀₁} {b₁ b₂ : TTwHHom F G x₁₀ x₁₁}
      {l₁ l₂ : TTwVHom F G x₀₀ x₁₀} {r₁ r₂ : TTwVHom F G x₀₁ x₁₁}
      (_ht : t₁ = t₂) (_hb : b₁ = b₂) (_hl : l₁ = l₂) (_hr : r₁ = r₂)
      (s₁ : TTwSquare t₁ b₁ l₁ r₁) (s₂ : TTwSquare t₂ b₂ l₂ r₂),
      s₁ ≍ s₂ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ ht hb hl hr s₁ s₂
    cases ht; cases hb; cases hl; cases hr; cases s₁; cases s₂; exact HEq.rfl
  {
  Obj := TwObj F G
  VHom := TTwVHom F G
  vId x :=
    { u := D.id x.d
      he := rfl
      comm := by rw [F.map_id, C.comp_id]; rfl }
  vComp := by
    intro x y z u₂ u₁
    exact
      { u := D.comp u₁.u u₂.u
        he := u₂.he.trans u₁.he
        comm := by
          cases x; cases y; cases z
          cases u₁ with | mk u₁ he₁ c₁ =>
          cases u₂ with | mk u₂ he₂ c₂ =>
          dsimp only at he₁ he₂ c₁ c₂ ⊢
          cases he₁; cases he₂
          change C.comp _ (F.map (D.comp u₁ u₂)) = _
          rw [F.map_comp, ← C.assoc]
          exact (congrArg (fun f => C.comp f (F.map u₂)) c₁).trans c₂ }
  vId_comp := by
    intro x y u
    cases x; cases y; cases u with | mk u he comm =>
    dsimp only at he
    cases he
    simp only [TTwVHom.mk.injEq]
    exact D.comp_id u
  vComp_id := by
    intro x y u
    cases x; cases y; cases u with | mk u he comm =>
    dsimp only at he
    cases he
    simp only [TTwVHom.mk.injEq]
    exact D.id_comp u
  vAssoc := by
    intro w x y z u₃ u₂ u₁
    cases w; cases x; cases y; cases z
    cases u₁ with | mk u₁ he₁ c₁ =>
    cases u₂ with | mk u₂ he₂ c₂ =>
    cases u₃ with | mk u₃ he₃ c₃ =>
    dsimp only at he₁ he₂ he₃
    cases he₁; cases he₂; cases he₃
    simp only [TTwVHom.mk.injEq]
    exact (D.assoc u₁ u₂ u₃).symm
  HHom := TTwHHom F G
  hId x :=
    { v := E.id x.e
      hd := rfl
      comm := by rw [G.map_id, C.id_comp]; rfl }
  hComp := by
    intro x y z v₂ v₁
    exact
      { v := E.comp v₂.v v₁.v
        hd := v₂.hd.trans v₁.hd
        comm := by
          cases x; cases y; cases z
          cases v₁ with | mk v₁ hd₁ c₁ =>
          cases v₂ with | mk v₂ hd₂ c₂ =>
          dsimp only at hd₁ hd₂ c₁ c₂ ⊢
          cases hd₁; cases hd₂
          change C.comp (G.map (E.comp v₂ v₁)) _ = _
          rw [G.map_comp, C.assoc]
          exact (congrArg (fun f => C.comp (G.map v₂) f) c₁).trans c₂ }
  hId_comp := by
    intro x y v
    cases x; cases y; cases v with | mk v hd comm =>
    dsimp only at hd
    cases hd
    simp only [TTwHHom.mk.injEq]
    exact E.id_comp v
  hComp_id := by
    intro x y v
    cases x; cases y; cases v with | mk v hd comm =>
    dsimp only at hd
    cases hd
    simp only [TTwHHom.mk.injEq]
    exact E.comp_id v
  hAssoc := by
    intro w x y z v₃ v₂ v₁
    cases w; cases x; cases y; cases z
    cases v₁ with | mk v₁ hd₁ c₁ =>
    cases v₂ with | mk v₂ hd₂ c₂ =>
    cases v₃ with | mk v₃ hd₃ c₃ =>
    dsimp only at hd₁ hd₂ hd₃
    cases hd₁; cases hd₂; cases hd₃
    simp only [TTwHHom.mk.injEq]
    exact E.assoc v₃ v₂ v₁
  Square := TTwSquare
  sqVId := by
    intro x y h
    exact
      { hu := by cases x; cases y; cases h with | mk v hd c => dsimp only at hd; cases hd; rfl
        hv := rfl }
  sqHId := by
    intro x y v
    exact
      { hu := rfl
        hv := by cases x; cases y; cases v with | mk u he c => dsimp only at he; cases he; rfl }
  sqVComp := by
    intro x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ h₀ h₁ h₂ v₁ v₂ v₁' v₂' s₁ s₂
    exact
      { hu := by
          cases x₀₀; cases x₀₁; cases x₁₀; cases x₁₁; cases x₂₀; cases x₂₁
          cases h₀ with | mk _ hd₀ _ =>
          cases h₁ with | mk _ hd₁ _ =>
          cases h₂ with | mk _ hd₂ _ =>
          cases s₁ with | mk hu₁ _ =>
          cases s₂ with | mk hu₂ _ =>
          dsimp only at hd₀ hd₁ hd₂ hu₁ hu₂ ⊢
          cases hd₀; cases hd₁; cases hd₂
          change v₂.u = v₁.u at hu₁
          change v₂'.u = v₁'.u at hu₂
          change D.comp v₂.u v₂'.u = D.comp v₁.u v₁'.u
          rw [hu₁, hu₂]
        hv := by
          cases x₀₀; cases x₀₁; cases x₁₀; cases x₁₁; cases x₂₀; cases x₂₁
          cases v₁ with | mk _ he₁ _ =>
          cases v₂ with | mk _ he₂ _ =>
          cases v₁' with | mk _ he₁' _ =>
          cases v₂' with | mk _ he₂' _ =>
          cases s₁ with | mk _ hv₁ =>
          cases s₂ with | mk _ hv₂ =>
          dsimp only at he₁ he₂ he₁' he₂' hv₁ hv₂ ⊢
          cases he₁; cases he₂; cases he₁'; cases he₂'
          exact hv₂.trans hv₁ }
  sqHComp := by
    intro x₀₀ x₀₁ x₀₂ x₁₀ x₁₁ x₁₂ h₁ h₂ h₁' h₂' v₀ v₁ v₂ s₁ s₂
    exact
      { hu := by
          cases x₀₀; cases x₀₁; cases x₀₂; cases x₁₀; cases x₁₁; cases x₁₂
          cases h₁ with | mk _ hd₁ _ =>
          cases h₂ with | mk _ hd₂ _ =>
          cases h₁' with | mk _ hd₁' _ =>
          cases h₂' with | mk _ hd₂' _ =>
          cases s₁ with | mk hu₁ _ =>
          cases s₂ with | mk hu₂ _ =>
          dsimp only at hd₁ hd₂ hd₁' hd₂' hu₁ hu₂ ⊢
          cases hd₁; cases hd₂; cases hd₁'; cases hd₂'
          exact hu₂.trans hu₁
        hv := by
          cases x₀₀; cases x₀₁; cases x₀₂; cases x₁₀; cases x₁₁; cases x₁₂
          cases v₀ with | mk _ he₀ _ =>
          cases v₁ with | mk _ he₁ _ =>
          cases v₂ with | mk _ he₂ _ =>
          cases s₁ with | mk _ hv₁ =>
          cases s₂ with | mk _ hv₂ =>
          dsimp only at he₀ he₁ he₂ hv₁ hv₂ ⊢
          cases he₀; cases he₁; cases he₂
          change h₁'.v = h₁.v at hv₁
          change h₂'.v = h₂.v at hv₂
          change E.comp h₂'.v h₁'.v = E.comp h₂.v h₁.v
          rw [hv₁, hv₂] }
  sqVId_comp := by
    intro x₀₀ x₀₁ x₁₀ x₁₁ h₀ h₁ v₁ v₂ s
    apply ttwSquare_heq rfl rfl
    · cases x₀₀; cases x₁₀; cases v₁ with | mk u he c =>
      dsimp only at he; cases he; simp only [TTwVHom.mk.injEq]; exact D.comp_id u
    · cases x₀₁; cases x₁₁; cases v₂ with | mk u he c =>
      dsimp only at he; cases he; simp only [TTwVHom.mk.injEq]; exact D.comp_id u
  sqVComp_id := by
    intro x₀₀ x₀₁ x₁₀ x₁₁ h₀ h₁ v₁ v₂ s
    apply ttwSquare_heq rfl rfl
    · cases x₀₀; cases x₁₀; cases v₁ with | mk u he c =>
      dsimp only at he; cases he; simp only [TTwVHom.mk.injEq]; exact D.id_comp u
    · cases x₀₁; cases x₁₁; cases v₂ with | mk u he c =>
      dsimp only at he; cases he; simp only [TTwVHom.mk.injEq]; exact D.id_comp u
  sqVAssoc := by
    intro x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ x₃₀ x₃₁ h₀ h₁ h₂ h₃ v₁ w₁ v₂ w₂ v₃ w₃ s₁ s₂ s₃
    apply ttwSquare_heq rfl rfl
    · cases x₀₀; cases x₁₀; cases x₂₀; cases x₃₀
      cases v₁ with | mk u₁ he₁ _ => cases v₂ with | mk u₂ he₂ _ => cases v₃ with | mk u₃ he₃ _ =>
      dsimp only at he₁ he₂ he₃; cases he₁; cases he₂; cases he₃
      simp only [TTwVHom.mk.injEq]; exact D.assoc u₁ u₂ u₃
    · cases x₀₁; cases x₁₁; cases x₂₁; cases x₃₁
      cases w₁ with | mk r₁ hf₁ _ => cases w₂ with | mk r₂ hf₂ _ => cases w₃ with | mk r₃ hf₃ _ =>
      dsimp only at hf₁ hf₂ hf₃; cases hf₁; cases hf₂; cases hf₃
      simp only [TTwVHom.mk.injEq]; exact D.assoc r₁ r₂ r₃
  sqHId_comp := by
    intro x₀₀ x₀₁ x₁₀ x₁₁ h₀ h₁ v₁ v₂ s
    apply ttwSquare_heq
    · cases x₀₀; cases x₀₁; cases h₀ with | mk v hd c =>
      dsimp only at hd; cases hd; simp only [TTwHHom.mk.injEq]; exact E.id_comp v
    · cases x₁₀; cases x₁₁; cases h₁ with | mk v hd c =>
      dsimp only at hd; cases hd; simp only [TTwHHom.mk.injEq]; exact E.id_comp v
    · rfl
    · rfl
  sqHComp_id := by
    intro x₀₀ x₀₁ x₁₀ x₁₁ h₀ h₁ v₁ v₂ s
    apply ttwSquare_heq
    · cases x₀₀; cases x₀₁; cases h₀ with | mk v hd c =>
      dsimp only at hd; cases hd; simp only [TTwHHom.mk.injEq]; exact E.comp_id v
    · cases x₁₀; cases x₁₁; cases h₁ with | mk v hd c =>
      dsimp only at hd; cases hd; simp only [TTwHHom.mk.injEq]; exact E.comp_id v
    · rfl
    · rfl
  sqHAssoc := by
    intro x₀₀ x₀₁ x₀₂ x₀₃ x₁₀ x₁₁ x₁₂ x₁₃ h₁ h₂ h₃ k₁ k₂ k₃ v₀ v₁ v₂ v₃ s₁ s₂ s₃
    apply ttwSquare_heq
    · cases x₀₀; cases x₀₁; cases x₀₂; cases x₀₃
      cases h₁ with | mk a₁ ha₁ _ => cases h₂ with | mk a₂ ha₂ _ => cases h₃ with | mk a₃ ha₃ _ =>
      dsimp only at ha₁ ha₂ ha₃; cases ha₁; cases ha₂; cases ha₃
      simp only [TTwHHom.mk.injEq]; exact (E.assoc a₃ a₂ a₁).symm
    · cases x₁₀; cases x₁₁; cases x₁₂; cases x₁₃
      cases k₁ with | mk b₁ hb₁ _ => cases k₂ with | mk b₂ hb₂ _ => cases k₃ with | mk b₃ hb₃ _ =>
      dsimp only at hb₁ hb₂ hb₃; cases hb₁; cases hb₂; cases hb₃
      simp only [TTwHHom.mk.injEq]; exact (E.assoc b₃ b₂ b₁).symm
    · rfl
    · rfl
  interchange := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s₀₀ s₀₁ s₁₀ s₁₁
    exact ttwSquare_heq rfl rfl rfl rfl _ _ }

/-- The strict double category `TTw(C) = TTw(Id_C, Id_C)`. -/
def TTwDoubleCatId (C : SmallCat) : StrictDoubleCat :=
  TTwDoubleCat (SmallFunctor.id C) (SmallFunctor.id C)

/-- Order-preserving maps `[m] -> [n]` in the simplex category `Delta`. -/
structure FinMono (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Delta`. -/
def FinMono.id (n : Nat) : FinMono n n where
  fn i := i
  mono h := h

/-- Composition in `Delta`. -/
def FinMono.comp {k m n : Nat} (β : FinMono m n) (α : FinMono k m) : FinMono k n where
  fn i := β.fn (α.fn i)
  mono h := β.mono (α.mono h)

/-- Reversal conjugation `α^op : [m] -> [n]` sending `i` to `n - α(m - i)`. -/
def FinMono.op {m n : Nat} (α : FinMono m n) : FinMono m n where
  fn i := ⟨n - (α.fn ⟨m - i.val, Nat.lt_succ_of_le (Nat.sub_le m i.val)⟩).val,
    Nat.lt_succ_of_le (Nat.sub_le n _)⟩
  mono {i j} hij := by
    have h1 : m - j.val ≤ m - i.val := Nat.sub_le_sub_left hij m
    have h2 :
        (α.fn ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).val ≤
        (α.fn ⟨m - i.val, Nat.lt_succ_of_le (Nat.sub_le m i.val)⟩).val :=
      α.mono h1
    exact Nat.sub_le_sub_left h2 n

/-- Join of simplicial operators `α^op * β : [m' + n' + 1] -> [m + n + 1]`. -/
def FinMono.join {m' m n' n : Nat} (α : FinMono m' m) (β : FinMono n' n) :
    FinMono (m' + n' + 1) (m + n + 1) where
  fn k :=
    if hk : k.val ≤ m' then
      ⟨(α.op.fn ⟨k.val, Nat.lt_succ_of_le hk⟩).val, by
        have hlt := (α.op.fn ⟨k.val, Nat.lt_succ_of_le hk⟩).isLt
        omega⟩
    else
      ⟨m + 1 + (β.fn ⟨k.val - (m' + 1), by omega⟩).val, by
        have hlt := (β.fn ⟨k.val - (m' + 1), by omega⟩).isLt
        omega⟩
  mono {i j} hij := by
    by_cases hi : i.val ≤ m'
    · by_cases hj : j.val ≤ m'
      · simp only [dif_pos hi, dif_pos hj]
        exact α.op.mono hij
      · simp only [dif_pos hi, dif_neg hj]
        have hlt := (α.op.fn ⟨i.val, Nat.lt_succ_of_le hi⟩).isLt
        omega
    · have hj : ¬ j.val ≤ m' := by omega
      simp only [dif_neg hi, dif_neg hj]
      have hsub : i.val - (m' + 1) ≤ j.val - (m' + 1) := by omega
      have hβ := β.mono (i := ⟨i.val - (m' + 1), by omega⟩) (j := ⟨j.val - (m' + 1), by omega⟩) hsub
      omega

/-- A simplicial set (presheaf `Delta^op -> Type`). -/
structure SimplicialSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, FinMono m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (FinMono.id n) x = x
  map_comp : ∀ {k m n : Nat} (β : FinMono m n) (α : FinMono k m) (x : obj n),
    map (FinMono.comp β α) x = map α (map β x)

/-- An isomorphism of simplicial sets. -/
structure SimplicialIso (X Y : SimplicialSet) where
  level : ∀ n : Nat, TypeEquiv (X.obj n) (Y.obj n)
  natural : ∀ {m n : Nat} (α : FinMono m n) (x : X.obj n),
    (level m).toFun (X.map α x) = Y.map α ((level n).toFun x)

/-- A bisimplicial set (presheaf `Delta^op x Delta^op -> Type`). -/
structure BisimplicialSet where
  obj : Nat → Nat → Type
  map : ∀ {m' m n' n : Nat}, FinMono m' m → FinMono n' n → obj m n → obj m' n'
  map_id : ∀ (m n : Nat) (x : obj m n), map (FinMono.id m) (FinMono.id n) x = x
  map_comp : ∀ {m'' m' m n'' n' n : Nat}
    (α₂ : FinMono m' m) (α₁ : FinMono m'' m')
    (β₂ : FinMono n' n) (β₁ : FinMono n'' n') (x : obj m n),
    map (FinMono.comp α₂ α₁) (FinMono.comp β₂ β₁) x = map α₁ β₁ (map α₂ β₂ x)

/-- An isomorphism of bisimplicial sets. -/
structure BisimplicialIso (X Y : BisimplicialSet) where
  level : ∀ m n : Nat, TypeEquiv (X.obj m n) (Y.obj m n)
  natural : ∀ {m' m n' n : Nat} (α : FinMono m' m) (β : FinMono n' n) (x : X.obj m n),
    (level m' n').toFun (X.map α β x) = Y.map α β ((level m n).toFun x)

/-- The diagonal simplicial set `d(X)_k = X_{k, k}`. -/
def diagBisimp (X : BisimplicialSet) : SimplicialSet where
  obj k := X.obj k k
  map α x := X.map α α x
  map_id k x := X.map_id k k x
  map_comp β α x := X.map_comp β α β α x

/-- An `n`-simplex of the nerve `N(C)` (a functor `[n] -> C`). -/
structure Simplex (C : SmallCat) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  hom : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → C.Hom (obj i) (obj j)
  hom_id : ∀ i : Fin (n + 1), hom i i (Nat.le_refl _) = C.id (obj i)
  hom_comp : ∀ (i j k : Fin (n + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    hom i k (Nat.le_trans hij hjk) = C.comp (hom j k hjk) (hom i j hij)

/-- The nerve `N(C)` of a small category `C`. -/
def nerve (C : SmallCat) : SimplicialSet where
  obj n := Simplex C n
  map α s :=
    { obj i := s.obj (α.fn i)
      hom i j hij := s.hom (α.fn i) (α.fn j) (α.mono hij)
      hom_id i := s.hom_id (α.fn i)
      hom_comp i j k hij hjk := s.hom_comp (α.fn i) (α.fn j) (α.fn k) (α.mono hij) (α.mono hjk) }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- An `([m], [n])`-cell of the double nerve `NN(D)` (a double functor `[m] x [n] -> D`). -/
structure DoubleGrid (D : StrictDoubleCat) (m n : Nat) where
  obj : Fin (m + 1) → Fin (n + 1) → D.Obj
  vHom : ∀ (i₁ i₂ : Fin (m + 1)) (j : Fin (n + 1)),
    i₁.val ≤ i₂.val → D.VHom (obj i₁ j) (obj i₂ j)
  vHom_id : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
    vHom i i j (Nat.le_refl _) = D.vId (obj i j)
  vHom_comp : ∀ (i₁ i₂ i₃ : Fin (m + 1)) (j : Fin (n + 1))
    (h₁₂ : i₁.val ≤ i₂.val) (h₂₃ : i₂.val ≤ i₃.val),
    vHom i₁ i₃ j (Nat.le_trans h₁₂ h₂₃) = D.vComp (vHom i₂ i₃ j h₂₃) (vHom i₁ i₂ j h₁₂)
  hHom : ∀ (i : Fin (m + 1)) (j₁ j₂ : Fin (n + 1)),
    j₁.val ≤ j₂.val → D.HHom (obj i j₁) (obj i j₂)
  hHom_id : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
    hHom i j j (Nat.le_refl _) = D.hId (obj i j)
  hHom_comp : ∀ (i : Fin (m + 1)) (j₁ j₂ j₃ : Fin (n + 1))
    (h₁₂ : j₁.val ≤ j₂.val) (h₂₃ : j₂.val ≤ j₃.val),
    hHom i j₁ j₃ (Nat.le_trans h₁₂ h₂₃) = D.hComp (hHom i j₂ j₃ h₂₃) (hHom i j₁ j₂ h₁₂)
  sq : ∀ (i₁ i₂ : Fin (m + 1)) (j₁ j₂ : Fin (n + 1))
    (hi : i₁.val ≤ i₂.val) (hj : j₁.val ≤ j₂.val),
    D.Square (hHom i₁ j₁ j₂ hj) (hHom i₂ j₁ j₂ hj) (vHom i₁ i₂ j₁ hi) (vHom i₁ i₂ j₂ hi)
  sq_vId : ∀ (i : Fin (m + 1)) (j₁ j₂ : Fin (n + 1)) (hj : j₁.val ≤ j₂.val),
    sq i i j₁ j₂ (Nat.le_refl _) hj ≍ D.sqVId (hHom i j₁ j₂ hj)
  sq_hId : ∀ (i₁ i₂ : Fin (m + 1)) (j : Fin (n + 1)) (hi : i₁.val ≤ i₂.val),
    sq i₁ i₂ j j hi (Nat.le_refl _) ≍ D.sqHId (vHom i₁ i₂ j hi)
  sq_vComp : ∀ (i₁ i₂ i₃ : Fin (m + 1)) (j₁ j₂ : Fin (n + 1))
    (h₁₂ : i₁.val ≤ i₂.val) (h₂₃ : i₂.val ≤ i₃.val) (hj : j₁.val ≤ j₂.val),
    sq i₁ i₃ j₁ j₂ (Nat.le_trans h₁₂ h₂₃) hj ≍
    D.sqVComp (sq i₁ i₂ j₁ j₂ h₁₂ hj) (sq i₂ i₃ j₁ j₂ h₂₃ hj)
  sq_hComp : ∀ (i₁ i₂ : Fin (m + 1)) (j₁ j₂ j₃ : Fin (n + 1))
    (hi : i₁.val ≤ i₂.val) (h₁₂ : j₁.val ≤ j₂.val) (h₂₃ : j₂.val ≤ j₃.val),
    sq i₁ i₂ j₁ j₃ hi (Nat.le_trans h₁₂ h₂₃) ≍
    D.sqHComp (sq i₁ i₂ j₁ j₂ hi h₁₂) (sq i₁ i₂ j₂ j₃ hi h₂₃)

/-- The double nerve `NN(D)` of a strict double category `D`. -/
def doubleNerve (D : StrictDoubleCat) : BisimplicialSet where
  obj m n := DoubleGrid D m n
  map α β g :=
    { obj i j := g.obj (α.fn i) (β.fn j)
      vHom i₁ i₂ j hi := g.vHom (α.fn i₁) (α.fn i₂) (β.fn j) (α.mono hi)
      vHom_id i j := g.vHom_id (α.fn i) (β.fn j)
      vHom_comp i₁ i₂ i₃ j h₁₂ h₂₃ :=
        g.vHom_comp (α.fn i₁) (α.fn i₂) (α.fn i₃) (β.fn j) (α.mono h₁₂) (α.mono h₂₃)
      hHom i j₁ j₂ hj := g.hHom (α.fn i) (β.fn j₁) (β.fn j₂) (β.mono hj)
      hHom_id i j := g.hHom_id (α.fn i) (β.fn j)
      hHom_comp i j₁ j₂ j₃ h₁₂ h₂₃ :=
        g.hHom_comp (α.fn i) (β.fn j₁) (β.fn j₂) (β.fn j₃) (β.mono h₁₂) (β.mono h₂₃)
      sq i₁ i₂ j₁ j₂ hi hj :=
        g.sq (α.fn i₁) (α.fn i₂) (β.fn j₁) (β.fn j₂) (α.mono hi) (β.mono hj)
      sq_vId i j₁ j₂ hj := g.sq_vId (α.fn i) (β.fn j₁) (β.fn j₂) (β.mono hj)
      sq_hId i₁ i₂ j hi := g.sq_hId (α.fn i₁) (α.fn i₂) (β.fn j) (α.mono hi)
      sq_vComp i₁ i₂ i₃ j₁ j₂ h₁₂ h₂₃ hj :=
        g.sq_vComp (α.fn i₁) (α.fn i₂) (α.fn i₃) (β.fn j₁) (β.fn j₂)
          (α.mono h₁₂) (α.mono h₂₃) (β.mono hj)
      sq_hComp i₁ i₂ j₁ j₂ j₃ hi h₁₂ h₂₃ :=
        g.sq_hComp (α.fn i₁) (α.fn i₂) (β.fn j₁) (β.fn j₂) (β.fn j₃)
          (α.mono hi) (β.mono h₁₂) (β.mono h₂₃) }
  map_id _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- The join bisimplicial nerve `N_join(C)([m], [n]) = N(C)([m]^op * [n]) = N(C)([m + n + 1])`. -/
def joinNerve (C : SmallCat) : BisimplicialSet where
  obj m n := Simplex C (m + n + 1)
  map α β s := (nerve C).map (FinMono.join α β) s
  map_id m n s := by
    have hjoin : FinMono.join (FinMono.id m) (FinMono.id n) = FinMono.id (m + n + 1) := by
      have hfn : (FinMono.join (FinMono.id m) (FinMono.id n)).fn = (FinMono.id (m + n + 1)).fn := by
        funext k
        simp only [FinMono.join, FinMono.id, FinMono.op]
        by_cases hk : k.val ≤ m
        · simp only [dif_pos hk]
          apply Fin.ext; dsimp only; omega
        · simp only [dif_neg hk]
          apply Fin.ext; dsimp only; omega
      cases h : FinMono.join (FinMono.id m) (FinMono.id n) with
      | mk fn mono =>
        cases hfn' : FinMono.id (m + n + 1) with
        | mk fn' mono' =>
          simp only [h, hfn'] at hfn
          subst hfn; rfl
    rw [hjoin]
    exact (nerve C).map_id (m + n + 1) s
  map_comp := by
    intro m'' m' m n'' n' n α₂ α₁ β₂ β₁ s
    have hjoin : FinMono.join (FinMono.comp α₂ α₁) (FinMono.comp β₂ β₁) =
        FinMono.comp (FinMono.join α₂ β₂) (FinMono.join α₁ β₁) := by
      have hfn : (FinMono.join (FinMono.comp α₂ α₁) (FinMono.comp β₂ β₁)).fn =
          (FinMono.comp (FinMono.join α₂ β₂) (FinMono.join α₁ β₁)).fn := by
        funext k
        simp only [FinMono.join, FinMono.comp, FinMono.op]
        by_cases hk : k.val ≤ m''
        · simp only [dif_pos hk]
          have hlt := (α₁.fn ⟨m'' - k.val, Nat.lt_succ_of_le (Nat.sub_le m'' k.val)⟩).isLt
          have hle : m' - (α₁.fn ⟨m'' - k.val, Nat.lt_succ_of_le (Nat.sub_le m'' k.val)⟩).val ≤ m' :=
            Nat.sub_le m' _
          simp only [dif_pos hle]
          have harg : (⟨m' - (m' - (α₁.fn ⟨m'' - k.val, Nat.lt_succ_of_le (Nat.sub_le m'' k.val)⟩).val),
              Nat.lt_succ_of_le (Nat.sub_le m' _)⟩ : Fin (m' + 1)) =
              α₁.fn ⟨m'' - k.val, Nat.lt_succ_of_le (Nat.sub_le m'' k.val)⟩ := by
            apply Fin.ext; dsimp only; omega
          apply Fin.ext; dsimp only; rw [harg]
        · simp only [dif_neg hk]
          have hneg : ¬ (m' + 1 + (β₁.fn ⟨k.val - (m'' + 1), by omega⟩).val ≤ m') := by omega
          simp only [dif_neg hneg]
          have harg : (⟨m' + 1 + (β₁.fn ⟨k.val - (m'' + 1), by omega⟩).val - (m' + 1), by
              have hlt := (β₁.fn ⟨k.val - (m'' + 1), by omega⟩).isLt; omega⟩ : Fin (n' + 1)) =
              β₁.fn ⟨k.val - (m'' + 1), by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          apply Fin.ext; dsimp only; rw [harg]
      cases h1 : FinMono.join (FinMono.comp α₂ α₁) (FinMono.comp β₂ β₁) with
      | mk fn1 mono1 =>
        cases h2 : FinMono.comp (FinMono.join α₂ β₂) (FinMono.join α₁ β₁) with
        | mk fn2 mono2 =>
          simp only [h1, h2] at hfn
          subst hfn; rfl
    rw [hjoin]
    exact (nerve C).map_comp (FinMono.join α₂ β₂) (FinMono.join α₁ β₁) s

/-- An `([m], [n])`-cell of the relative bisimplicial nerve `N_rel(F, G)`:
an `m`-simplex in `D^op`, an `n`-simplex in `E`, and a bridging morphism
`F(d_0) -> G(e_0)` in `C`. -/
structure RelCell {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C)
    (m n : Nat) where
  left : Simplex D.op m
  right : Simplex E n
  bridge : C.Hom (F.obj (left.obj ⟨0, Nat.zero_lt_succ m⟩))
    (G.obj (right.obj ⟨0, Nat.zero_lt_succ n⟩))

/-- The relative bisimplicial nerve `N_rel(F, G)` associated to `F : D -> C` and `G : E -> C`. -/
def relNerve {C D E : SmallCat} (F : SmallFunctor D C) (G : SmallFunctor E C) :
    BisimplicialSet where
  obj m n := RelCell F G m n
  map α β c :=
    { left := (nerve D.op).map α c.left
      right := (nerve E).map β c.right
      bridge := C.comp
        (G.map (c.right.hom ⟨0, Nat.zero_lt_succ _⟩ (β.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _)))
        (C.comp c.bridge
          (F.map (c.left.hom ⟨0, Nat.zero_lt_succ _⟩ (α.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _)))) }
  map_id m n c := by
    cases c with
    | mk left right bridge =>
      dsimp only
      congr 1
      change C.comp (G.map (right.hom _ _ _)) (C.comp bridge (F.map (left.hom _ _ _))) = bridge
      rw [left.hom_id, right.hom_id]
      have hFid : F.map (D.id (left.obj ⟨0, Nat.zero_lt_succ m⟩)) = C.id (F.obj (left.obj ⟨0, Nat.zero_lt_succ m⟩)) :=
        F.map_id (left.obj ⟨0, Nat.zero_lt_succ m⟩)
      have hGid : G.map (E.id (right.obj ⟨0, Nat.zero_lt_succ n⟩)) = C.id (G.obj (right.obj ⟨0, Nat.zero_lt_succ n⟩)) :=
        G.map_id (right.obj ⟨0, Nat.zero_lt_succ n⟩)
      change C.comp (G.map (E.id (right.obj ⟨0, Nat.zero_lt_succ n⟩)))
        (C.comp bridge (F.map (D.id (left.obj ⟨0, Nat.zero_lt_succ m⟩)))) = bridge
      rw [hFid, hGid, C.comp_id, C.id_comp]
  map_comp α₂ α₁ β₂ β₁ c := by
    cases c with
    | mk left right bridge =>
      dsimp only
      congr 1
      change C.comp (G.map (right.hom ⟨0, _⟩ (β₂.fn (β₁.fn ⟨0, _⟩)) _))
        (C.comp bridge (F.map (left.hom ⟨0, _⟩ (α₂.fn (α₁.fn ⟨0, _⟩)) _))) =
        C.comp (G.map (right.hom (β₂.fn ⟨0, _⟩) (β₂.fn (β₁.fn ⟨0, _⟩)) _))
        (C.comp
          (C.comp (G.map (right.hom ⟨0, _⟩ (β₂.fn ⟨0, _⟩) _))
            (C.comp bridge (F.map (left.hom ⟨0, _⟩ (α₂.fn ⟨0, _⟩) _))))
          (F.map (left.hom (α₂.fn ⟨0, _⟩) (α₂.fn (α₁.fn ⟨0, _⟩)) _)))
      have hR := right.hom_comp ⟨0, Nat.zero_lt_succ _⟩ (β₂.fn ⟨0, Nat.zero_lt_succ _⟩)
        (β₂.fn (β₁.fn ⟨0, Nat.zero_lt_succ _⟩)) (Nat.zero_le _) (β₂.mono (Nat.zero_le _))
      have hL := left.hom_comp ⟨0, Nat.zero_lt_succ _⟩ (α₂.fn ⟨0, Nat.zero_lt_succ _⟩)
        (α₂.fn (α₁.fn ⟨0, Nat.zero_lt_succ _⟩)) (Nat.zero_le _) (α₂.mono (Nat.zero_le _))
      rw [hR, hL]
      have hFcomp := F.map_comp
        (left.hom ⟨0, Nat.zero_lt_succ _⟩ (α₂.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _))
        (left.hom (α₂.fn ⟨0, Nat.zero_lt_succ _⟩) (α₂.fn (α₁.fn ⟨0, Nat.zero_lt_succ _⟩)) (α₂.mono (Nat.zero_le _)))
      have hGcomp := G.map_comp
        (right.hom (β₂.fn ⟨0, Nat.zero_lt_succ _⟩) (β₂.fn (β₁.fn ⟨0, Nat.zero_lt_succ _⟩)) (β₂.mono (Nat.zero_le _)))
        (right.hom ⟨0, Nat.zero_lt_succ _⟩ (β₂.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _))
      change C.comp (G.map (E.comp _ _)) (C.comp bridge (F.map (D.comp _ _))) = _
      rw [hGcomp, hFcomp]
      rw [← C.assoc bridge, C.assoc (G.map _), ← C.assoc (G.map (right.hom ⟨0, Nat.zero_lt_succ _⟩ (β₂.fn ⟨0, Nat.zero_lt_succ _⟩) _))]

/-- The walking arrow category `2 = {0 -> 1}` (objects `Fin 2`, unique morphism
`i -> j` whenever `i <= j`). -/
def WalkingArrowCat : SmallCat where
  Obj := Fin 2
  Hom i j := PLift (i.val ≤ j.val)
  id i := ⟨Nat.le_refl i.val⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The double category of elements of Hom(F-, G-). For an element x and
base arrows u and v, prescribe the final element k. The adjacent elements
are given by the separate left and right actions. -/
structure ElementLift {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    (x : TwObj F G) (d : D.Obj) (e : E.Obj) (u : D.Hom d x.d) (v : E.Hom x.e e)
    (k : C.Hom (F.obj d) (G.obj e)) where
  onLeft : C.comp (C.comp (G.map v) x.hom) (F.map u) = k
  onRight : C.comp (G.map v) (C.comp x.hom (F.map u)) = k
  cell : TTwSquare
    (⟨v, rfl, rfl⟩ : TTwHHom F G x ⟨x.d, e, C.comp (G.map v) x.hom⟩)
    (⟨v, rfl, onRight⟩ : TTwHHom F G ⟨d, x.e, C.comp x.hom (F.map u)⟩ ⟨d,e,k⟩)
    (⟨u, rfl, rfl⟩ : TTwVHom F G x ⟨d, x.e, C.comp x.hom (F.map u)⟩)
    (⟨u, rfl, onLeft⟩ : TTwVHom F G ⟨x.d, e, C.comp (G.map v) x.hom⟩ ⟨d,e,k⟩)

/-- The action of the profunctor determines the unique lift. The nerve
identifications describe the construction also in bisimplicial terms. -/
theorem main :
    (∀ (C D E : SmallCat) (F : SmallFunctor D C) (G : SmallFunctor E C)
      (x : TwObj F G) (d : D.Obj) (e : E.Obj) (u : D.Hom d x.d) (v : E.Hom x.e e),
      ∃ (k : C.Hom (F.obj d) (G.obj e)) (s : ElementLift x d e u v k),
        k = C.comp (G.map v) (C.comp x.hom (F.map u)) ∧
        (∀ k', ElementLift x d e u v k' → k' = k) ∧
        ∀ s' : ElementLift x d e u v k, s' = s) ∧
    (∀ C : SmallCat,
      Nonempty (BisimplicialIso (doubleNerve (TTwDoubleCatId C)) (joinNerve C))) ∧
    (∀ (C D E : SmallCat) (F : SmallFunctor D C) (G : SmallFunctor E C),
      Nonempty (BisimplicialIso (doubleNerve (TTwDoubleCat F G)) (relNerve F G))) ∧
    (∀ (C D E : SmallCat) (F : SmallFunctor D C) (G : SmallFunctor E C),
      Nonempty (SimplicialIso (diagBisimp (doubleNerve (TTwDoubleCat F G)))
        (nerve (TwCat F G)))) ∧
    (∀ C : SmallCat,
      Nonempty (SimplicialIso (diagBisimp (joinNerve C)) (nerve (TwCatId C)))) ∧
    (∀ m n : Nat,
      Nonempty (TypeEquiv ((doubleNerve (TTwDoubleCatId WalkingArrowCat)).obj m n)
        (Fin (m + n + 3)))) ∧
    (∀ k : Nat,
      Nonempty (TypeEquiv ((nerve (TwCatId WalkingArrowCat)).obj k)
        (Fin (2 * k + 3)))) := by
  sorry

end OMA.S_mo_295318
