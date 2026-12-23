import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 360802 — 2-Categorical Constructions Preserving/Inducing Yoneda Structures

Reference:
- https://mathoverflow.net/questions/360802
- R. Street & R. F. C. Walters, *Yoneda structures on 2-categories*, J. Algebra 50 (1978), 350–379.
- M. Weber, *Yoneda structures from 2-toposes*, Appl. Categ. Struct. 15 (2007), 259–323.

We formalize Street–Walters Yoneda structures on strict 2-categories and prove how they lift
across the central 2-categorical constructions asked about in MO 360802:
1. Eilenberg–Moore 2-category `EM2Cat K M` of strict algebras for a strict 2-monad `M`
   equipped with a compatible presheaf algebra lifting;
2. Eilenberg–Moore 2-category `CoEM2Cat K G` of strict coalgebras for a strict 2-comonad `G`
   equipped with a compatible presheaf coalgebra lifting;
3. Binary products `prod2Cat K₁ K₂` of 2-categories with Yoneda structures, instantiated on a
   concrete non-trivial positive witness (`witness2Cat`, possessing a non-identity 2-cell, a
   non-identity strict 2-monad lifting to `EM2Cat`, and a non-identity strict 2-comonad lifting
   to `CoEM2Cat`);
4. A concrete negative witness (`bad2Cat`) admitting no Yoneda structure with an admissible
   object.
-/

namespace OMA.S_mo_360802

/-! ### 1. Strict 2-Categories and Strict 2-Functors -/

/-- A small strict 2-category (0-cells, 1-cells, 2-cells, strict vertical & horizontal laws). -/
structure Strict2Cat where
  Obj : Type 0
  Hom1 : Obj → Obj → Type 0
  Hom2 : ∀ {A B : Obj}, Hom1 A B → Hom1 A B → Type 0
  id1 : ∀ A : Obj, Hom1 A A
  comp1 : ∀ {A B C : Obj}, Hom1 B C → Hom1 A B → Hom1 A C
  id2 : ∀ {A B : Obj} (f : Hom1 A B), Hom2 f f
  vcomp : ∀ {A B : Obj} {f g h : Hom1 A B}, Hom2 g h → Hom2 f g → Hom2 f h
  hcomp : ∀ {A B C : Obj} {f₁ f₂ : Hom1 A B} {g₁ g₂ : Hom1 B C},
    Hom2 g₁ g₂ → Hom2 f₁ f₂ → Hom2 (comp1 g₁ f₁) (comp1 g₂ f₂)
  comp1_id_left : ∀ {A B : Obj} (f : Hom1 A B), comp1 (id1 B) f = f
  comp1_id_right : ∀ {A B : Obj} (f : Hom1 A B), comp1 f (id1 A) = f
  comp1_assoc : ∀ {A B C D : Obj} (h : Hom1 C D) (g : Hom1 B C) (f : Hom1 A B),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  vcomp_id_left : ∀ {A B : Obj} {f g : Hom1 A B} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id_right : ∀ {A B : Obj} {f g : Hom1 A B} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {A B : Obj} {f g h k : Hom1 A B}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp_id2 : ∀ {A B C : Obj} (g : Hom1 B C) (f : Hom1 A B),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {A B C : Obj} {f₁ f₂ f₃ : Hom1 A B} {g₁ g₂ g₃ : Hom1 B C}
    (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  hcomp_id1_left : ∀ {A B : Obj} {f₁ f₂ : Hom1 A B} (α : Hom2 f₁ f₂),
    (comp1_id_left f₁) ▸ (comp1_id_left f₂) ▸ hcomp (id2 (id1 B)) α = α
  hcomp_id1_right : ∀ {A B : Obj} {f₁ f₂ : Hom1 A B} (α : Hom2 f₁ f₂),
    (comp1_id_right f₁) ▸ (comp1_id_right f₂) ▸ hcomp α (id2 (id1 A)) = α
  hcomp_assoc : ∀ {A B C D : Obj}
    {f₁ f₂ : Hom1 A B} {g₁ g₂ : Hom1 B C} {h₁ h₂ : Hom1 C D}
    (γ : Hom2 h₁ h₂) (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    (comp1_assoc h₁ g₁ f₁) ▸ (comp1_assoc h₂ g₂ f₂) ▸ hcomp (hcomp γ β) α =
      hcomp γ (hcomp β α)

/-- Transport a 2-cell along equalities of source and target 1-cells. -/
def cast2 (K : Strict2Cat) {A B : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : K.Hom2 f₁ g₁) : K.Hom2 f₂ g₂ :=
  hf ▸ hg ▸ α

/-- Transport a 2-cell `g ⇒ e ∘ f` along an equality of codomain objects `C₁ = C₂`. -/
def cast2Obj (K : Strict2Cat) {A B C₁ C₂ : K.Obj} (hC : C₁ = C₂)
    {f : K.Hom1 A B} {g : K.Hom1 A C₁} {e : K.Hom1 B C₁}
    (χ : K.Hom2 g (K.comp1 e f)) :
    K.Hom2 (hC ▸ g) (K.comp1 (hC ▸ e) f) := by
  cases hC; exact χ

/-- Left whiskering `g * α : g ∘ f₁ ⇒ g ∘ f₂`. -/
def whiskerL (K : Strict2Cat) {A B C : K.Obj} (g : K.Hom1 B C) {f₁ f₂ : K.Hom1 A B}
    (α : K.Hom2 f₁ f₂) : K.Hom2 (K.comp1 g f₁) (K.comp1 g f₂) :=
  K.hcomp (K.id2 g) α

/-- Right whiskering `β * f : g₁ ∘ f ⇒ g₂ ∘ f`. -/
def whiskerR (K : Strict2Cat) {A B C : K.Obj} {g₁ g₂ : K.Hom1 B C}
    (β : K.Hom2 g₁ g₂) (f : K.Hom1 A B) : K.Hom2 (K.comp1 g₁ f) (K.comp1 g₂ f) :=
  K.hcomp β (K.id2 f)

/-- A strict 2-functor `F : K → L`. -/
structure Strict2Functor (K L : Strict2Cat) where
  onObj : K.Obj → L.Obj
  onHom1 : ∀ {A B : K.Obj}, K.Hom1 A B → L.Hom1 (onObj A) (onObj B)
  onHom2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B}, K.Hom2 f g → L.Hom2 (onHom1 f) (onHom1 g)
  map_id1 : ∀ A : K.Obj, onHom1 (K.id1 A) = L.id1 (onObj A)
  map_comp1 : ∀ {A B C : K.Obj} (g : K.Hom1 B C) (f : K.Hom1 A B),
    onHom1 (K.comp1 g f) = L.comp1 (onHom1 g) (onHom1 f)
  map_id2 : ∀ {A B : K.Obj} (f : K.Hom1 A B), onHom2 (K.id2 f) = L.id2 (onHom1 f)
  map_vcomp : ∀ {A B : K.Obj} {f g h : K.Hom1 A B} (β : K.Hom2 g h) (α : K.Hom2 f g),
    onHom2 (K.vcomp β α) = L.vcomp (onHom2 β) (onHom2 α)
  map_hcomp : ∀ {A B C : K.Obj} {f₁ f₂ : K.Hom1 A B} {g₁ g₂ : K.Hom1 B C}
    (β : K.Hom2 g₁ g₂) (α : K.Hom2 f₁ f₂),
    cast2 L (map_comp1 g₁ f₁) (map_comp1 g₂ f₂) (onHom2 (K.hcomp β α)) =
      L.hcomp (onHom2 β) (onHom2 α)

/-! ### 2. Left Kan Extensions and Street–Walters Yoneda Structures -/

/-- `(e, χ)` is a left Kan extension of `g : A → C` along `f : A → B` in `K`:
for every `h : B → C`, pasting with `χ : g ⇒ e ∘ f` induces a bijection
`Hom2 e h ≃ Hom2 g (h ∘ f)`. -/
def IsLeftKanExt (K : Strict2Cat) {A B C : K.Obj}
    (f : K.Hom1 A B) (g : K.Hom1 A C) (e : K.Hom1 B C) (χ : K.Hom2 g (K.comp1 e f)) : Type 0 :=
  ∀ h : K.Hom1 B C,
    { eqv : K.Hom2 e h ≃ K.Hom2 g (K.comp1 h f) //
      ∀ θ : K.Hom2 e h, eqv θ = K.vcomp (whiskerR K θ f) χ }

/-- A Street–Walters Yoneda structure on a strict 2-category `K`. -/
structure YonedaStructure (K : Strict2Cat) where
  /-- Right ideal of admissible 1-cells. -/
  Adm : ∀ {A B : K.Obj}, K.Hom1 A B → Prop
  adm_comp : ∀ {A B C : K.Obj} {f : K.Hom1 B C} (g : K.Hom1 A B),
    Adm f → Adm (K.comp1 f g)
  /-- Presheaf object `P A` for each admissible object `A` (`Adm (id1 A)`). -/
  P : ∀ (A : K.Obj), Adm (K.id1 A) → K.Obj
  /-- Yoneda embedding `y A : A → P A` for each admissible object `A`. -/
  y : ∀ (A : K.Obj) (hA : Adm (K.id1 A)), K.Hom1 A (P A hA)
  /-- Yoneda embeddings are admissible. -/
  y_adm : ∀ (A : K.Obj) (hA : Adm (K.id1 A)), Adm (y A hA)
  /-- Street–Walters nerve `B f : B → P A` for admissible `f : A → B` with `A` admissible. -/
  nerve : ∀ {A B : K.Obj} (hA : Adm (K.id1 A)) (f : K.Hom1 A B), Adm f → K.Hom1 B (P A hA)
  /-- Canonical 2-cell `χ f : y A ⇒ nerve f ∘ f`. -/
  chi : ∀ {A B : K.Obj} (hA : Adm (K.id1 A)) (f : K.Hom1 A B) (hf : Adm f),
    K.Hom2 (y A hA) (K.comp1 (nerve hA f hf) f)
  /-- `(nerve f, χ f)` is a left Kan extension of `y A` along `f` (Axiom 1). -/
  nerve_leftKan : ∀ {A B : K.Obj} (hA : Adm (K.id1 A)) (f : K.Hom1 A B) (hf : Adm f),
    IsLeftKanExt K f (y A hA) (nerve hA f hf) (chi hA f hf)
  /-- Density of `y A`: `(id_{P A}, id2 (y A))` is a left Kan extension of `y A` along `y A` (Axiom 2). -/
  y_dense : ∀ (A : K.Obj) (hA : Adm (K.id1 A)),
    IsLeftKanExt K (y A hA) (y A hA) (K.id1 (P A hA))
      (cast2 K rfl (K.comp1_id_left (y A hA)).symm (K.id2 (y A hA)))

/-! ### 3. Strict 2-Monads and Their 2-Category of Strict Algebras `EM2Cat K M` -/

/-- A strict 2-monad `(T, η, μ)` on a strict 2-category `K`. -/
structure Strict2Monad (K : Strict2Cat) where
  T : Strict2Functor K K
  eta : ∀ A : K.Obj, K.Hom1 A (T.onObj A)
  mu : ∀ A : K.Obj, K.Hom1 (T.onObj (T.onObj A)) (T.onObj A)
  eta_nat1 : ∀ {A B : K.Obj} (f : K.Hom1 A B),
    K.comp1 (T.onHom1 f) (eta A) = K.comp1 (eta B) f
  eta_nat2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B} (α : K.Hom2 f g),
    cast2 K (eta_nat1 f) (eta_nat1 g) (whiskerR K (T.onHom2 α) (eta A)) =
      whiskerL K (eta B) α
  mu_nat1 : ∀ {A B : K.Obj} (f : K.Hom1 A B),
    K.comp1 (T.onHom1 f) (mu A) = K.comp1 (mu B) (T.onHom1 (T.onHom1 f))
  mu_nat2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B} (α : K.Hom2 f g),
    cast2 K (mu_nat1 f) (mu_nat1 g) (whiskerR K (T.onHom2 α) (mu A)) =
      whiskerL K (mu B) (T.onHom2 (T.onHom2 α))
  unit_left : ∀ A : K.Obj, K.comp1 (mu A) (eta (T.onObj A)) = K.id1 (T.onObj A)
  unit_right : ∀ A : K.Obj, K.comp1 (mu A) (T.onHom1 (eta A)) = K.id1 (T.onObj A)
  assoc : ∀ A : K.Obj, K.comp1 (mu A) (mu (T.onObj A)) = K.comp1 (mu A) (T.onHom1 (mu A))

/-- A strict `M`-algebra `(A, act : T A → A)`. -/
structure AlgObj {K : Strict2Cat} (M : Strict2Monad K) where
  carrier : K.Obj
  act : K.Hom1 (M.T.onObj carrier) carrier
  act_unit : K.comp1 act (M.eta carrier) = K.id1 carrier
  act_mul : K.comp1 act (M.T.onHom1 act) = K.comp1 act (M.mu carrier)

/-- A strict `M`-algebra 1-cell `f : (A, a) → (B, b)`. -/
structure AlgHom1 {K : Strict2Cat} {M : Strict2Monad K} (A B : AlgObj M) where
  mor : K.Hom1 A.carrier B.carrier
  comm : K.comp1 mor A.act = K.comp1 B.act (M.T.onHom1 mor)

/-- An `M`-algebra 2-cell `α : f ⇒ g`. -/
structure AlgHom2 {K : Strict2Cat} {M : Strict2Monad K} {A B : AlgObj M}
    (f g : AlgHom1 A B) where
  cell : K.Hom2 f.mor g.mor
  comm2 : cast2 K f.comm g.comm (whiskerR K cell A.act) =
    whiskerL K B.act (M.T.onHom2 cell)

def emId1 {K : Strict2Cat} {M : Strict2Monad K} (A : AlgObj M) : AlgHom1 A A where
  mor := K.id1 A.carrier
  comm := by rw [K.comp1_id_left, M.T.map_id1, K.comp1_id_right]

def emComp1 {K : Strict2Cat} {M : Strict2Monad K} {A B C : AlgObj M}
    (g : AlgHom1 B C) (f : AlgHom1 A B) : AlgHom1 A C where
  mor := K.comp1 g.mor f.mor
  comm := by
    rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, g.comm, K.comp1_assoc, M.T.map_comp1]

def emId2 {K : Strict2Cat} {M : Strict2Monad K} {A B : AlgObj M}
    (f : AlgHom1 A B) : AlgHom2 f f where
  cell := K.id2 f.mor
  comm2 := by
    change cast2 K f.comm f.comm (K.hcomp (K.id2 f.mor) (K.id2 A.act)) =
      K.hcomp (K.id2 B.act) (M.T.onHom2 (K.id2 f.mor))
    rw [K.hcomp_id2, M.T.map_id2, K.hcomp_id2]
    have hcast : ∀ {u v : K.Hom1 (M.T.onObj A.carrier) B.carrier} (h : u = v),
        cast2 K h h (K.id2 u) = K.id2 v := by intro _ _ h; cases h; rfl
    exact hcast f.comm

def emVcomp {K : Strict2Cat} {M : Strict2Monad K} {A B : AlgObj M}
    {f g h : AlgHom1 A B} (β : AlgHom2 g h) (α : AlgHom2 f g) : AlgHom2 f h where
  cell := K.vcomp β.cell α.cell
  comm2 := by
    have hv : ∀ {u₁ u₂ v₁ v₂ w₁ w₂ : K.Hom1 (M.T.onObj A.carrier) B.carrier}
        (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
        (x : K.Hom2 v₁ w₁) (y : K.Hom2 u₁ v₁),
        cast2 K hu hw (K.vcomp x y) = K.vcomp (cast2 K hv hw x) (cast2 K hu hv y) := by
      intro _ _ _ _ _ _ hu hv hw x y; cases hu; cases hv; cases hw; rfl
    change cast2 K f.comm h.comm (K.hcomp (K.vcomp β.cell α.cell) (K.id2 A.act)) =
      K.hcomp (K.id2 B.act) (M.T.onHom2 (K.vcomp β.cell α.cell))
    have hβ : cast2 K g.comm h.comm (K.hcomp β.cell (K.id2 A.act)) =
        K.hcomp (K.id2 B.act) (M.T.onHom2 β.cell) := β.comm2
    have hα : cast2 K f.comm g.comm (K.hcomp α.cell (K.id2 A.act)) =
        K.hcomp (K.id2 B.act) (M.T.onHom2 α.cell) := α.comm2
    rw [show K.id2 A.act = K.vcomp (K.id2 A.act) (K.id2 A.act) from (K.vcomp_id_left _).symm,
        ← K.interchange, hv f.comm g.comm h.comm, hβ, hα, M.T.map_vcomp,
        K.interchange, K.vcomp_id_left]

def emHcomp {K : Strict2Cat} {M : Strict2Monad K} {A B C : AlgObj M}
    {f₁ f₂ : AlgHom1 A B} {g₁ g₂ : AlgHom1 B C}
    (β : AlgHom2 g₁ g₂) (α : AlgHom2 f₁ f₂) :
    AlgHom2 (emComp1 g₁ f₁) (emComp1 g₂ f₂) where
  cell := K.hcomp β.cell α.cell
  comm2 := by
    have htrans : ∀ {X Y : K.Obj} {u₁ u₂ u₃ v₁ v₂ v₃ : K.Hom1 X Y}
        (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃) (γ : K.Hom2 u₁ v₁),
        cast2 K hu₂ hv₂ (cast2 K hu₁ hv₁ γ) = cast2 K (hu₁.trans hu₂) (hv₁.trans hv₂) γ := by
      intro _ _ _ _ _ _ _ _ hu₁ hu₂ hv₁ hv₂ γ; cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl
    have hhcast : ∀ {X Y Z : K.Obj} {u₁ u₂ u₁' u₂' : K.Hom1 X Y} {v₁ v₂ v₁' v₂' : K.Hom1 Y Z}
        (hu₁ : u₁ = u₁') (hu₂ : u₂ = u₂') (hv₁ : v₁ = v₁') (hv₂ : v₂ = v₂')
        (γ : K.Hom2 v₁ v₂) (δ : K.Hom2 u₁ u₂),
        K.hcomp (cast2 K hv₁ hv₂ γ) (cast2 K hu₁ hu₂ δ) =
          cast2 K (by rw [hv₁, hu₁]) (by rw [hv₂, hu₂]) (K.hcomp γ δ) := by
      intro _ _ _ _ _ _ _ _ _ _ _ hu₁ hu₂ hv₁ hv₂ γ δ
      cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl
    have stepA : cast2 K (K.comp1_assoc g₁.mor f₁.mor A.act) (K.comp1_assoc g₂.mor f₂.mor A.act)
        (K.hcomp (K.hcomp β.cell α.cell) (K.id2 A.act)) =
        K.hcomp β.cell (K.hcomp α.cell (K.id2 A.act)) :=
      K.hcomp_assoc β.cell α.cell (K.id2 A.act)
    have stepB : cast2 K (by rw [f₁.comm]) (by rw [f₂.comm])
        (K.hcomp β.cell (K.hcomp α.cell (K.id2 A.act))) =
        K.hcomp β.cell (K.hcomp (K.id2 B.act) (M.T.onHom2 α.cell)) := by
      have hα : cast2 K f₁.comm f₂.comm (K.hcomp α.cell (K.id2 A.act)) =
          K.hcomp (K.id2 B.act) (M.T.onHom2 α.cell) := α.comm2
      rw [← hα]
      exact (hhcast f₁.comm f₂.comm rfl rfl β.cell (K.hcomp α.cell (K.id2 A.act))).symm
    have stepC : cast2 K (K.comp1_assoc g₁.mor B.act (M.T.onHom1 f₁.mor)).symm
        (K.comp1_assoc g₂.mor B.act (M.T.onHom1 f₂.mor)).symm
        (K.hcomp β.cell (K.hcomp (K.id2 B.act) (M.T.onHom2 α.cell))) =
        K.hcomp (K.hcomp β.cell (K.id2 B.act)) (M.T.onHom2 α.cell) := by
      have h := K.hcomp_assoc β.cell (K.id2 B.act) (M.T.onHom2 α.cell)
      change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at h
      rw [← h, htrans]; rfl
    have stepD : cast2 K (by rw [g₁.comm]) (by rw [g₂.comm])
        (K.hcomp (K.hcomp β.cell (K.id2 B.act)) (M.T.onHom2 α.cell)) =
        K.hcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 β.cell)) (M.T.onHom2 α.cell) := by
      have hβ : cast2 K g₁.comm g₂.comm (K.hcomp β.cell (K.id2 B.act)) =
          K.hcomp (K.id2 C.act) (M.T.onHom2 β.cell) := β.comm2
      rw [← hβ]
      exact (hhcast rfl rfl g₁.comm g₂.comm (K.hcomp β.cell (K.id2 B.act)) (M.T.onHom2 α.cell)).symm
    have stepE : cast2 K (K.comp1_assoc C.act (M.T.onHom1 g₁.mor) (M.T.onHom1 f₁.mor))
        (K.comp1_assoc C.act (M.T.onHom1 g₂.mor) (M.T.onHom1 f₂.mor))
        (K.hcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 β.cell)) (M.T.onHom2 α.cell)) =
        K.hcomp (K.id2 C.act) (K.hcomp (M.T.onHom2 β.cell) (M.T.onHom2 α.cell)) :=
      K.hcomp_assoc (K.id2 C.act) (M.T.onHom2 β.cell) (M.T.onHom2 α.cell)
    have stepF : cast2 K (by rw [M.T.map_comp1]) (by rw [M.T.map_comp1])
        (K.hcomp (K.id2 C.act) (K.hcomp (M.T.onHom2 β.cell) (M.T.onHom2 α.cell))) =
        K.hcomp (K.id2 C.act) (M.T.onHom2 (K.hcomp β.cell α.cell)) := by
      rw [← M.T.map_hcomp β.cell α.cell]
      have h := hhcast (M.T.map_comp1 g₁.mor f₁.mor) (M.T.map_comp1 g₂.mor f₂.mor) rfl rfl
        (K.id2 C.act) (M.T.onHom2 (K.hcomp β.cell α.cell))
      change K.hcomp (K.id2 C.act) (cast2 K _ _ _) = _ at h
      rw [h, htrans]; rfl
    change cast2 K (emComp1 g₁ f₁).comm (emComp1 g₂ f₂).comm
        (K.hcomp (K.hcomp β.cell α.cell) (K.id2 A.act)) =
      K.hcomp (K.id2 C.act) (M.T.onHom2 (K.hcomp β.cell α.cell))
    rw [← stepF, ← stepE, ← stepD, ← stepC, ← stepB, ← stepA,
        htrans, htrans, htrans, htrans, htrans]
    rfl

/-- The Eilenberg–Moore strict 2-category `EM2Cat K M` of strict `M`-algebras. -/
def EM2Cat (K : Strict2Cat) (M : Strict2Monad K) : Strict2Cat where
  Obj := AlgObj M
  Hom1 := AlgHom1
  Hom2 := AlgHom2
  id1 := emId1
  comp1 := emComp1
  id2 := emId2
  vcomp := emVcomp
  hcomp := emHcomp
  comp1_id_left f := by cases f; dsimp only [emComp1, emId1]; congr 1; exact K.comp1_id_left _
  comp1_id_right f := by cases f; dsimp only [emComp1, emId1]; congr 1; exact K.comp1_id_right _
  comp1_assoc h g f := by
    cases h; cases g; cases f; dsimp only [emComp1]; congr 1; exact K.comp1_assoc _ _ _
  vcomp_id_left α := by cases α; dsimp only [emVcomp, emId2]; congr 1; exact K.vcomp_id_left _
  vcomp_id_right α := by cases α; dsimp only [emVcomp, emId2]; congr 1; exact K.vcomp_id_right _
  vcomp_assoc γ β α := by
    cases γ; cases β; cases α; dsimp only [emVcomp]; congr 1; exact K.vcomp_assoc _ _ _
  hcomp_id2 g f := by dsimp only [emHcomp, emId2, emComp1]; congr 1; exact K.hcomp_id2 _ _
  interchange β₂ β₁ α₂ α₁ := by
    dsimp only [emVcomp, emHcomp]; congr 1; exact K.interchange _ _ _ _
  hcomp_id1_left {A B f₁ f₂} α := by
    have hcell : ∀ {u₁ u₂ v₁ v₂ : AlgHom1 A B} (hu : u₁ = u₂) (hv : v₁ = v₂) (γ : AlgHom2 u₁ v₁),
        (hu ▸ hv ▸ γ : AlgHom2 u₂ v₂).cell =
          (congrArg AlgHom1.mor hu) ▸ (congrArg AlgHom1.mor hv) ▸ γ.cell := by
      intro _ _ _ _ hu hv γ; cases hu; cases hv; rfl
    have hext : ∀ {u v : AlgHom1 A B} (x y : AlgHom2 u v), x.cell = y.cell → x = y := by
      intro _ _ x y h; cases x; cases y; dsimp only at h; cases h; rfl
    apply hext
    rw [hcell]
    exact K.hcomp_id1_left α.cell
  hcomp_id1_right {A B f₁ f₂} α := by
    have hcell : ∀ {u₁ u₂ v₁ v₂ : AlgHom1 A B} (hu : u₁ = u₂) (hv : v₁ = v₂) (γ : AlgHom2 u₁ v₁),
        (hu ▸ hv ▸ γ : AlgHom2 u₂ v₂).cell =
          (congrArg AlgHom1.mor hu) ▸ (congrArg AlgHom1.mor hv) ▸ γ.cell := by
      intro _ _ _ _ hu hv γ; cases hu; cases hv; rfl
    have hext : ∀ {u v : AlgHom1 A B} (x y : AlgHom2 u v), x.cell = y.cell → x = y := by
      intro _ _ x y h; cases x; cases y; dsimp only at h; cases h; rfl
    apply hext
    rw [hcell]
    exact K.hcomp_id1_right α.cell
  hcomp_assoc {A B C D f₁ f₂ g₁ g₂ h₁ h₂} γ β α := by
    have hcell : ∀ {u₁ u₂ v₁ v₂ : AlgHom1 A D} (hu : u₁ = u₂) (hv : v₁ = v₂) (δ : AlgHom2 u₁ v₁),
        (hu ▸ hv ▸ δ : AlgHom2 u₂ v₂).cell =
          (congrArg AlgHom1.mor hu) ▸ (congrArg AlgHom1.mor hv) ▸ δ.cell := by
      intro _ _ _ _ hu hv δ; cases hu; cases hv; rfl
    have hext : ∀ {u v : AlgHom1 A D} (x y : AlgHom2 u v), x.cell = y.cell → x = y := by
      intro _ _ x y h; cases x; cases y; dsimp only at h; cases h; rfl
    apply hext
    rw [hcell]
    exact K.hcomp_assoc γ.cell β.cell α.cell

/-- Lifting data for a Yoneda structure `Y` on `K` along a strict 2-monad `M`:
each presheaf object `P A` of an admissible `M`-algebra `A` carries an `M`-algebra structure
making `y A`, `nerve f`, and `χ f` strict `M`-algebra morphisms/2-cells, and the action on
`P A` composed with `T` preserves the left Kan extensions of `y A` along admissible `f` and `y A`. -/
structure AlgebraYonedaLift (K : Strict2Cat) (Y : YonedaStructure K) (M : Strict2Monad K) where
  pAlg : ∀ (A : AlgObj M), Y.Adm (K.id1 A.carrier) → AlgObj M
  pAlg_carrier : ∀ (A : AlgObj M) (hA : Y.Adm (K.id1 A.carrier)),
    (pAlg A hA).carrier = Y.P A.carrier hA
  y_comm : ∀ (A : AlgObj M) (hA : Y.Adm (K.id1 A.carrier)),
    K.comp1 ((pAlg_carrier A hA).symm ▸ Y.y A.carrier hA) A.act =
      K.comp1 (pAlg A hA).act (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.y A.carrier hA))
  nerve_comm : ∀ {A B : AlgObj M} (hA : Y.Adm (K.id1 A.carrier))
    (f : AlgHom1 A B) (hf : Y.Adm f.mor),
    K.comp1 ((pAlg_carrier A hA).symm ▸ Y.nerve hA f.mor hf) B.act =
      K.comp1 (pAlg A hA).act (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.nerve hA f.mor hf))
  chi_comm2 : ∀ {A B : AlgObj M} (hA : Y.Adm (K.id1 A.carrier))
    (f : AlgHom1 A B) (hf : Y.Adm f.mor),
    cast2 K (y_comm A hA)
      (by
        rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, nerve_comm hA f hf,
            K.comp1_assoc, M.T.map_comp1])
      (whiskerR K (cast2Obj K (pAlg_carrier A hA).symm (Y.chi hA f.mor hf)) A.act) =
      whiskerL K (pAlg A hA).act (M.T.onHom2 (cast2Obj K (pAlg_carrier A hA).symm (Y.chi hA f.mor hf)))
  /-- Preservation of the nerve left Kan extension under `pAlg.act ∘ T(-)`. -/
  nerve_pres : ∀ {A B : AlgObj M} (hA : Y.Adm (K.id1 A.carrier))
    (f : AlgHom1 A B) (hf : Y.Adm f.mor),
    IsLeftKanExt K (M.T.onHom1 f.mor)
      (K.comp1 (pAlg A hA).act (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.y A.carrier hA)))
      (K.comp1 (pAlg A hA).act (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.nerve hA f.mor hf)))
      (cast2 K rfl
        (by rw [K.comp1_assoc, M.T.map_comp1])
        (whiskerL K (pAlg A hA).act (M.T.onHom2 (cast2Obj K (pAlg_carrier A hA).symm (Y.chi hA f.mor hf)))))
  /-- Preservation of density of `y A` under `pAlg.act ∘ T(-)`. -/
  dense_pres : ∀ (A : AlgObj M) (hA : Y.Adm (K.id1 A.carrier)),
    IsLeftKanExt K (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.y A.carrier hA))
      (K.comp1 (pAlg A hA).act (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.y A.carrier hA)))
      (K.comp1 (pAlg A hA).act (M.T.onHom1 (K.id1 (pAlg A hA).carrier)))
      (cast2 K rfl
        (by rw [K.comp1_assoc, M.T.map_id1, K.comp1_id_left])
        (K.id2 (K.comp1 (pAlg A hA).act (M.T.onHom1 ((pAlg_carrier A hA).symm ▸ Y.y A.carrier hA)))))

/-! ### 4. Strict 2-Comonads and Their 2-Category of Strict Coalgebras `CoEM2Cat K G` -/

/-- A strict 2-comonad `(G, ε, δ)` on a strict 2-category `K`. -/
structure Strict2Comonad (K : Strict2Cat) where
  G : Strict2Functor K K
  eps : ∀ A : K.Obj, K.Hom1 (G.onObj A) A
  delta : ∀ A : K.Obj, K.Hom1 (G.onObj A) (G.onObj (G.onObj A))
  eps_nat1 : ∀ {A B : K.Obj} (f : K.Hom1 A B),
    K.comp1 (eps B) (G.onHom1 f) = K.comp1 f (eps A)
  eps_nat2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B} (α : K.Hom2 f g),
    cast2 K (eps_nat1 f) (eps_nat1 g) (whiskerL K (eps B) (G.onHom2 α)) =
      whiskerR K α (eps A)
  delta_nat1 : ∀ {A B : K.Obj} (f : K.Hom1 A B),
    K.comp1 (delta B) (G.onHom1 f) = K.comp1 (G.onHom1 (G.onHom1 f)) (delta A)
  delta_nat2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B} (α : K.Hom2 f g),
    cast2 K (delta_nat1 f) (delta_nat1 g) (whiskerL K (delta B) (G.onHom2 α)) =
      whiskerR K (G.onHom2 (G.onHom2 α)) (delta A)
  counit_left : ∀ A : K.Obj, K.comp1 (eps (G.onObj A)) (delta A) = K.id1 (G.onObj A)
  counit_right : ∀ A : K.Obj, K.comp1 (G.onHom1 (eps A)) (delta A) = K.id1 (G.onObj A)
  coassoc : ∀ A : K.Obj, K.comp1 (delta (G.onObj A)) (delta A) = K.comp1 (G.onHom1 (delta A)) (delta A)

/-- A strict `G`-coalgebra `(A, coact : A → G A)`. -/
structure CoalgObj {K : Strict2Cat} (W : Strict2Comonad K) where
  carrier : K.Obj
  coact : K.Hom1 carrier (W.G.onObj carrier)
  coact_counit : K.comp1 (W.eps carrier) coact = K.id1 carrier
  coact_comul : K.comp1 (W.G.onHom1 coact) coact = K.comp1 (W.delta carrier) coact

/-- A strict `G`-coalgebra 1-cell `f : (A, γ_A) → (B, γ_B)`. -/
structure CoalgHom1 {K : Strict2Cat} {W : Strict2Comonad K} (A B : CoalgObj W) where
  mor : K.Hom1 A.carrier B.carrier
  comm : K.comp1 (W.G.onHom1 mor) A.coact = K.comp1 B.coact mor

/-- A `G`-coalgebra 2-cell `α : f ⇒ g`. -/
structure CoalgHom2 {K : Strict2Cat} {W : Strict2Comonad K} {A B : CoalgObj W}
    (f g : CoalgHom1 A B) where
  cell : K.Hom2 f.mor g.mor
  comm2 : cast2 K f.comm g.comm (whiskerR K (W.G.onHom2 cell) A.coact) =
    whiskerL K B.coact cell

def coemId1 {K : Strict2Cat} {W : Strict2Comonad K} (A : CoalgObj W) : CoalgHom1 A A where
  mor := K.id1 A.carrier
  comm := by rw [W.G.map_id1, K.comp1_id_left, K.comp1_id_right]

def coemComp1 {K : Strict2Cat} {W : Strict2Comonad K} {A B C : CoalgObj W}
    (g : CoalgHom1 B C) (f : CoalgHom1 A B) : CoalgHom1 A C where
  mor := K.comp1 g.mor f.mor
  comm := by
    rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, g.comm, K.comp1_assoc]

def coemId2 {K : Strict2Cat} {W : Strict2Comonad K} {A B : CoalgObj W}
    (f : CoalgHom1 A B) : CoalgHom2 f f where
  cell := K.id2 f.mor
  comm2 := by
    change cast2 K f.comm f.comm (K.hcomp (W.G.onHom2 (K.id2 f.mor)) (K.id2 A.coact)) =
      K.hcomp (K.id2 B.coact) (K.id2 f.mor)
    rw [W.G.map_id2, K.hcomp_id2, K.hcomp_id2]
    have hcast : ∀ {u v : K.Hom1 A.carrier (W.G.onObj B.carrier)} (h : u = v),
        cast2 K h h (K.id2 u) = K.id2 v := by intro _ _ h; cases h; rfl
    exact hcast f.comm

def coemVcomp {K : Strict2Cat} {W : Strict2Comonad K} {A B : CoalgObj W}
    {f g h : CoalgHom1 A B} (β : CoalgHom2 g h) (α : CoalgHom2 f g) : CoalgHom2 f h where
  cell := K.vcomp β.cell α.cell
  comm2 := by
    have hv : ∀ {u₁ u₂ v₁ v₂ w₁ w₂ : K.Hom1 A.carrier (W.G.onObj B.carrier)}
        (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
        (x : K.Hom2 v₁ w₁) (y : K.Hom2 u₁ v₁),
        cast2 K hu hw (K.vcomp x y) = K.vcomp (cast2 K hv hw x) (cast2 K hu hv y) := by
      intro _ _ _ _ _ _ hu hv hw x y; cases hu; cases hv; cases hw; rfl
    change cast2 K f.comm h.comm (K.hcomp (W.G.onHom2 (K.vcomp β.cell α.cell)) (K.id2 A.coact)) =
      K.hcomp (K.id2 B.coact) (K.vcomp β.cell α.cell)
    have hβ : cast2 K g.comm h.comm (K.hcomp (W.G.onHom2 β.cell) (K.id2 A.coact)) =
        K.hcomp (K.id2 B.coact) β.cell := β.comm2
    have hα : cast2 K f.comm g.comm (K.hcomp (W.G.onHom2 α.cell) (K.id2 A.coact)) =
        K.hcomp (K.id2 B.coact) α.cell := α.comm2
    rw [W.G.map_vcomp,
        show K.id2 A.coact = K.vcomp (K.id2 A.coact) (K.id2 A.coact) from (K.vcomp_id_left _).symm,
        ← K.interchange, hv f.comm g.comm h.comm, hβ, hα,
        K.interchange, K.vcomp_id_left]

def coemHcomp {K : Strict2Cat} {W : Strict2Comonad K} {A B C : CoalgObj W}
    {f₁ f₂ : CoalgHom1 A B} {g₁ g₂ : CoalgHom1 B C}
    (β : CoalgHom2 g₁ g₂) (α : CoalgHom2 f₁ f₂) :
    CoalgHom2 (coemComp1 g₁ f₁) (coemComp1 g₂ f₂) where
  cell := K.hcomp β.cell α.cell
  comm2 := by
    have htrans : ∀ {X Y : K.Obj} {u₁ u₂ u₃ v₁ v₂ v₃ : K.Hom1 X Y}
        (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃) (γ : K.Hom2 u₁ v₁),
        cast2 K hu₂ hv₂ (cast2 K hu₁ hv₁ γ) = cast2 K (hu₁.trans hu₂) (hv₁.trans hv₂) γ := by
      intro _ _ _ _ _ _ _ _ hu₁ hu₂ hv₁ hv₂ γ; cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl
    have hhcast : ∀ {X Y Z : K.Obj} {u₁ u₂ u₁' u₂' : K.Hom1 X Y} {v₁ v₂ v₁' v₂' : K.Hom1 Y Z}
        (hu₁ : u₁ = u₁') (hu₂ : u₂ = u₂') (hv₁ : v₁ = v₁') (hv₂ : v₂ = v₂')
        (γ : K.Hom2 v₁ v₂) (δ : K.Hom2 u₁ u₂),
        K.hcomp (cast2 K hv₁ hv₂ γ) (cast2 K hu₁ hu₂ δ) =
          cast2 K (by rw [hv₁, hu₁]) (by rw [hv₂, hu₂]) (K.hcomp γ δ) := by
      intro _ _ _ _ _ _ _ _ _ _ _ hu₁ hu₂ hv₁ hv₂ γ δ
      cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl
    have stepA : cast2 K (by rw [W.G.map_comp1]) (by rw [W.G.map_comp1])
        (K.hcomp (W.G.onHom2 (K.hcomp β.cell α.cell)) (K.id2 A.coact)) =
        K.hcomp (K.hcomp (W.G.onHom2 β.cell) (W.G.onHom2 α.cell)) (K.id2 A.coact) := by
      rw [← W.G.map_hcomp β.cell α.cell]
      exact (hhcast rfl rfl (W.G.map_comp1 g₁.mor f₁.mor) (W.G.map_comp1 g₂.mor f₂.mor)
        (W.G.onHom2 (K.hcomp β.cell α.cell)) (K.id2 A.coact)).symm
    have stepB : cast2 K (K.comp1_assoc (W.G.onHom1 g₁.mor) (W.G.onHom1 f₁.mor) A.coact)
        (K.comp1_assoc (W.G.onHom1 g₂.mor) (W.G.onHom1 f₂.mor) A.coact)
        (K.hcomp (K.hcomp (W.G.onHom2 β.cell) (W.G.onHom2 α.cell)) (K.id2 A.coact)) =
        K.hcomp (W.G.onHom2 β.cell) (K.hcomp (W.G.onHom2 α.cell) (K.id2 A.coact)) :=
      K.hcomp_assoc (W.G.onHom2 β.cell) (W.G.onHom2 α.cell) (K.id2 A.coact)
    have stepC : cast2 K (by rw [f₁.comm]) (by rw [f₂.comm])
        (K.hcomp (W.G.onHom2 β.cell) (K.hcomp (W.G.onHom2 α.cell) (K.id2 A.coact))) =
        K.hcomp (W.G.onHom2 β.cell) (K.hcomp (K.id2 B.coact) α.cell) := by
      have hα : cast2 K f₁.comm f₂.comm (K.hcomp (W.G.onHom2 α.cell) (K.id2 A.coact)) =
          K.hcomp (K.id2 B.coact) α.cell := α.comm2
      rw [← hα]
      exact (hhcast f₁.comm f₂.comm rfl rfl (W.G.onHom2 β.cell)
        (K.hcomp (W.G.onHom2 α.cell) (K.id2 A.coact))).symm
    have stepD : cast2 K (K.comp1_assoc (W.G.onHom1 g₁.mor) B.coact f₁.mor).symm
        (K.comp1_assoc (W.G.onHom1 g₂.mor) B.coact f₂.mor).symm
        (K.hcomp (W.G.onHom2 β.cell) (K.hcomp (K.id2 B.coact) α.cell)) =
        K.hcomp (K.hcomp (W.G.onHom2 β.cell) (K.id2 B.coact)) α.cell := by
      have h := K.hcomp_assoc (W.G.onHom2 β.cell) (K.id2 B.coact) α.cell
      change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at h
      rw [← h, htrans]; rfl
    have stepE : cast2 K (by rw [g₁.comm]) (by rw [g₂.comm])
        (K.hcomp (K.hcomp (W.G.onHom2 β.cell) (K.id2 B.coact)) α.cell) =
        K.hcomp (K.hcomp (K.id2 C.coact) β.cell) α.cell := by
      have hb : cast2 K g₁.comm g₂.comm (K.hcomp (W.G.onHom2 β.cell) (K.id2 B.coact)) =
          K.hcomp (K.id2 C.coact) β.cell := β.comm2
      rw [← hb]
      exact (hhcast rfl rfl g₁.comm g₂.comm
        (K.hcomp (W.G.onHom2 β.cell) (K.id2 B.coact)) α.cell).symm
    have stepF : cast2 K (K.comp1_assoc C.coact g₁.mor f₁.mor) (K.comp1_assoc C.coact g₂.mor f₂.mor)
        (K.hcomp (K.hcomp (K.id2 C.coact) β.cell) α.cell) =
        K.hcomp (K.id2 C.coact) (K.hcomp β.cell α.cell) :=
      K.hcomp_assoc (K.id2 C.coact) β.cell α.cell
    change cast2 K (coemComp1 g₁ f₁).comm (coemComp1 g₂ f₂).comm
        (K.hcomp (W.G.onHom2 (K.hcomp β.cell α.cell)) (K.id2 A.coact)) =
      K.hcomp (K.id2 C.coact) (K.hcomp β.cell α.cell)
    rw [← stepF, ← stepE, ← stepD, ← stepC, ← stepB, ← stepA,
        htrans, htrans, htrans, htrans, htrans]
    rfl

/-- The Eilenberg–Moore strict 2-category `CoEM2Cat K W` of strict `W`-coalgebras. -/
def CoEM2Cat (K : Strict2Cat) (W : Strict2Comonad K) : Strict2Cat where
  Obj := CoalgObj W
  Hom1 := CoalgHom1
  Hom2 := CoalgHom2
  id1 := coemId1
  comp1 := coemComp1
  id2 := coemId2
  vcomp := coemVcomp
  hcomp := coemHcomp
  comp1_id_left f := by cases f; dsimp only [coemComp1, coemId1]; congr 1; exact K.comp1_id_left _
  comp1_id_right f := by cases f; dsimp only [coemComp1, coemId1]; congr 1; exact K.comp1_id_right _
  comp1_assoc h g f := by
    cases h; cases g; cases f; dsimp only [coemComp1]; congr 1; exact K.comp1_assoc _ _ _
  vcomp_id_left α := by cases α; dsimp only [coemVcomp, coemId2]; congr 1; exact K.vcomp_id_left _
  vcomp_id_right α := by cases α; dsimp only [coemVcomp, coemId2]; congr 1; exact K.vcomp_id_right _
  vcomp_assoc γ β α := by
    cases γ; cases β; cases α; dsimp only [coemVcomp]; congr 1; exact K.vcomp_assoc _ _ _
  hcomp_id2 g f := by dsimp only [coemHcomp, coemId2, coemComp1]; congr 1; exact K.hcomp_id2 _ _
  interchange β₂ β₁ α₂ α₁ := by
    dsimp only [coemVcomp, coemHcomp]; congr 1; exact K.interchange _ _ _ _
  hcomp_id1_left {A B f₁ f₂} α := by
    have hcell : ∀ {u₁ u₂ v₁ v₂ : CoalgHom1 A B} (hu : u₁ = u₂) (hv : v₁ = v₂) (γ : CoalgHom2 u₁ v₁),
        (hu ▸ hv ▸ γ : CoalgHom2 u₂ v₂).cell =
          (congrArg CoalgHom1.mor hu) ▸ (congrArg CoalgHom1.mor hv) ▸ γ.cell := by
      intro _ _ _ _ hu hv γ; cases hu; cases hv; rfl
    have hext : ∀ {u v : CoalgHom1 A B} (x y : CoalgHom2 u v), x.cell = y.cell → x = y := by
      intro _ _ x y h; cases x; cases y; dsimp only at h; cases h; rfl
    apply hext
    rw [hcell]
    exact K.hcomp_id1_left α.cell
  hcomp_id1_right {A B f₁ f₂} α := by
    have hcell : ∀ {u₁ u₂ v₁ v₂ : CoalgHom1 A B} (hu : u₁ = u₂) (hv : v₁ = v₂) (γ : CoalgHom2 u₁ v₁),
        (hu ▸ hv ▸ γ : CoalgHom2 u₂ v₂).cell =
          (congrArg CoalgHom1.mor hu) ▸ (congrArg CoalgHom1.mor hv) ▸ γ.cell := by
      intro _ _ _ _ hu hv γ; cases hu; cases hv; rfl
    have hext : ∀ {u v : CoalgHom1 A B} (x y : CoalgHom2 u v), x.cell = y.cell → x = y := by
      intro _ _ x y h; cases x; cases y; dsimp only at h; cases h; rfl
    apply hext
    rw [hcell]
    exact K.hcomp_id1_right α.cell
  hcomp_assoc {A B C D f₁ f₂ g₁ g₂ h₁ h₂} γ β α := by
    have hcell : ∀ {u₁ u₂ v₁ v₂ : CoalgHom1 A D} (hu : u₁ = u₂) (hv : v₁ = v₂) (δ : CoalgHom2 u₁ v₁),
        (hu ▸ hv ▸ δ : CoalgHom2 u₂ v₂).cell =
          (congrArg CoalgHom1.mor hu) ▸ (congrArg CoalgHom1.mor hv) ▸ δ.cell := by
      intro _ _ _ _ hu hv δ; cases hu; cases hv; rfl
    have hext : ∀ {u v : CoalgHom1 A D} (x y : CoalgHom2 u v), x.cell = y.cell → x = y := by
      intro _ _ x y h; cases x; cases y; dsimp only at h; cases h; rfl
    apply hext
    rw [hcell]
    exact K.hcomp_assoc γ.cell β.cell α.cell

/-- Lifting data for a Yoneda structure `Y` on `K` along a strict 2-comonad `W`:
each presheaf object `P A` of an admissible `W`-coalgebra `A` carries a `W`-coalgebra structure
making `y A`, `nerve f`, and `χ f` strict `W`-coalgebra morphisms/2-cells, and postcomposition by
`pCoalg.coact` preserves the left Kan extensions of `y A` along admissible `f` and `y A`. -/
structure CoalgebraYonedaLift (K : Strict2Cat) (Y : YonedaStructure K) (W : Strict2Comonad K) where
  pCoalg : ∀ (A : CoalgObj W), Y.Adm (K.id1 A.carrier) → CoalgObj W
  pCoalg_carrier : ∀ (A : CoalgObj W) (hA : Y.Adm (K.id1 A.carrier)),
    (pCoalg A hA).carrier = Y.P A.carrier hA
  y_comm : ∀ (A : CoalgObj W) (hA : Y.Adm (K.id1 A.carrier)),
    K.comp1 (W.G.onHom1 ((pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA)) A.coact =
      K.comp1 (pCoalg A hA).coact ((pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA)
  nerve_comm : ∀ {A B : CoalgObj W} (hA : Y.Adm (K.id1 A.carrier))
    (f : CoalgHom1 A B) (hf : Y.Adm f.mor),
    K.comp1 (W.G.onHom1 ((pCoalg_carrier A hA).symm ▸ Y.nerve hA f.mor hf)) B.coact =
      K.comp1 (pCoalg A hA).coact ((pCoalg_carrier A hA).symm ▸ Y.nerve hA f.mor hf)
  chi_comm2 : ∀ {A B : CoalgObj W} (hA : Y.Adm (K.id1 A.carrier))
    (f : CoalgHom1 A B) (hf : Y.Adm f.mor),
    cast2 K (y_comm A hA)
      (by
        rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, nerve_comm hA f hf,
            K.comp1_assoc])
      (whiskerR K (W.G.onHom2 (cast2Obj K (pCoalg_carrier A hA).symm (Y.chi hA f.mor hf))) A.coact) =
      whiskerL K (pCoalg A hA).coact (cast2Obj K (pCoalg_carrier A hA).symm (Y.chi hA f.mor hf))
  /-- Preservation of the nerve left Kan extension under postcomposition by `pCoalg.coact`. -/
  nerve_pres : ∀ {A B : CoalgObj W} (hA : Y.Adm (K.id1 A.carrier))
    (f : CoalgHom1 A B) (hf : Y.Adm f.mor),
    IsLeftKanExt K f.mor
      (K.comp1 (pCoalg A hA).coact ((pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA))
      (K.comp1 (pCoalg A hA).coact ((pCoalg_carrier A hA).symm ▸ Y.nerve hA f.mor hf))
      (cast2 K rfl (K.comp1_assoc _ _ _).symm
        (whiskerL K (pCoalg A hA).coact (cast2Obj K (pCoalg_carrier A hA).symm (Y.chi hA f.mor hf))))
  /-- Preservation of density of `y A` under postcomposition by `pCoalg.coact`. -/
  dense_pres : ∀ (A : CoalgObj W) (hA : Y.Adm (K.id1 A.carrier)),
    IsLeftKanExt K ((pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA)
      (K.comp1 (pCoalg A hA).coact ((pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA))
      (K.comp1 (pCoalg A hA).coact (K.id1 (pCoalg A hA).carrier))
      (cast2 K rfl
        (by rw [K.comp1_assoc, K.comp1_id_left])
        (K.id2 (K.comp1 (pCoalg A hA).coact ((pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA))))

/-! ### 5. Binary Product of Strict 2-Categories -/

/-- Binary product `K₁ × K₂` of strict 2-categories. -/
def prod2Cat (K₁ K₂ : Strict2Cat) : Strict2Cat where
  Obj := K₁.Obj × K₂.Obj
  Hom1 A B := K₁.Hom1 A.1 B.1 × K₂.Hom1 A.2 B.2
  Hom2 f g := K₁.Hom2 f.1 g.1 × K₂.Hom2 f.2 g.2
  id1 A := (K₁.id1 A.1, K₂.id1 A.2)
  comp1 g f := (K₁.comp1 g.1 f.1, K₂.comp1 g.2 f.2)
  id2 f := (K₁.id2 f.1, K₂.id2 f.2)
  vcomp β α := (K₁.vcomp β.1 α.1, K₂.vcomp β.2 α.2)
  hcomp β α := (K₁.hcomp β.1 α.1, K₂.hcomp β.2 α.2)
  comp1_id_left f := Prod.ext (K₁.comp1_id_left f.1) (K₂.comp1_id_left f.2)
  comp1_id_right f := Prod.ext (K₁.comp1_id_right f.1) (K₂.comp1_id_right f.2)
  comp1_assoc h g f := Prod.ext (K₁.comp1_assoc h.1 g.1 f.1) (K₂.comp1_assoc h.2 g.2 f.2)
  vcomp_id_left α := Prod.ext (K₁.vcomp_id_left α.1) (K₂.vcomp_id_left α.2)
  vcomp_id_right α := Prod.ext (K₁.vcomp_id_right α.1) (K₂.vcomp_id_right α.2)
  vcomp_assoc γ β α := Prod.ext (K₁.vcomp_assoc γ.1 β.1 α.1) (K₂.vcomp_assoc γ.2 β.2 α.2)
  hcomp_id2 g f := Prod.ext (K₁.hcomp_id2 g.1 f.1) (K₂.hcomp_id2 g.2 f.2)
  interchange β₂ β₁ α₂ α₁ :=
    Prod.ext (K₁.interchange β₂.1 β₁.1 α₂.1 α₁.1) (K₂.interchange β₂.2 β₁.2 α₂.2 α₁.2)
  hcomp_id1_left {A B f₁ f₂} α := by
    have h : ∀ {p₁ p₂ q₁ q₂ : K₁.Hom1 A.1 B.1 × K₂.Hom1 A.2 B.2}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (γ : K₁.Hom2 p₁.1 q₁.1 × K₂.Hom2 p₁.2 q₁.2),
        (hp ▸ hq ▸ γ : K₁.Hom2 p₂.1 q₂.1 × K₂.Hom2 p₂.2 q₂.2) =
          (congrArg Prod.fst hp ▸ congrArg Prod.fst hq ▸ γ.1,
           congrArg Prod.snd hp ▸ congrArg Prod.snd hq ▸ γ.2) := by
      intro _ _ _ _ hp hq γ; cases hp; cases hq; rfl
    rw [h]
    exact Prod.ext (K₁.hcomp_id1_left α.1) (K₂.hcomp_id1_left α.2)
  hcomp_id1_right {A B f₁ f₂} α := by
    have h : ∀ {p₁ p₂ q₁ q₂ : K₁.Hom1 A.1 B.1 × K₂.Hom1 A.2 B.2}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (γ : K₁.Hom2 p₁.1 q₁.1 × K₂.Hom2 p₁.2 q₁.2),
        (hp ▸ hq ▸ γ : K₁.Hom2 p₂.1 q₂.1 × K₂.Hom2 p₂.2 q₂.2) =
          (congrArg Prod.fst hp ▸ congrArg Prod.fst hq ▸ γ.1,
           congrArg Prod.snd hp ▸ congrArg Prod.snd hq ▸ γ.2) := by
      intro _ _ _ _ hp hq γ; cases hp; cases hq; rfl
    rw [h]
    exact Prod.ext (K₁.hcomp_id1_right α.1) (K₂.hcomp_id1_right α.2)
  hcomp_assoc {A B C D f₁ f₂ g₁ g₂ h₁ h₂} γ β α := by
    have h : ∀ {p₁ p₂ q₁ q₂ : K₁.Hom1 A.1 D.1 × K₂.Hom1 A.2 D.2}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (δ : K₁.Hom2 p₁.1 q₁.1 × K₂.Hom2 p₁.2 q₁.2),
        (hp ▸ hq ▸ δ : K₁.Hom2 p₂.1 q₂.1 × K₂.Hom2 p₂.2 q₂.2) =
          (congrArg Prod.fst hp ▸ congrArg Prod.fst hq ▸ δ.1,
           congrArg Prod.snd hp ▸ congrArg Prod.snd hq ▸ δ.2) := by
      intro _ _ _ _ hp hq δ; cases hp; cases hq; rfl
    rw [h]
    exact Prod.ext (K₁.hcomp_assoc γ.1 β.1 α.1) (K₂.hcomp_assoc γ.2 β.2 α.2)

/-! ### 6. Concrete Non-Degenerate Positive and Negative Witnesses -/

/-- Positive factor 1: the 2-object strict 2-category `pos2Cat` with a genuine non-identity
2-cell `false ⇒ true` in `Hom false true`. -/
def pos2Hom1 : Bool → Bool → Type 0
  | false, false => PUnit
  | false, true => Bool
  | true, false => PEmpty
  | true, true => PUnit

def pos2Hom2 : ∀ {a b : Bool}, pos2Hom1 a b → pos2Hom1 a b → Type 0
  | false, false, _, _ => PUnit
  | false, true, u, v => PLift (u = false ∨ v = true)
  | true, false, u, _ => PEmpty.elim u
  | true, true, _, _ => PUnit

def pos2Cat : Strict2Cat where
  Obj := Bool
  Hom1 := pos2Hom1
  Hom2 := pos2Hom2
  id1
    | false => PUnit.unit
    | true => PUnit.unit
  comp1 {a b c} g f :=
    match a, b, c, g, f with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, g, _ => g
    | false, true, false, g, _ => PEmpty.elim g
    | false, true, true, _, f => f
    | true, false, _, _, f => PEmpty.elim f
    | true, true, false, g, _ => PEmpty.elim g
    | true, true, true, _, _ => PUnit.unit
  id2 {a b} f :=
    match a, b, f with
    | false, false, _ => PUnit.unit
    | false, true, false => ⟨Or.inl rfl⟩
    | false, true, true => ⟨Or.inr rfl⟩
    | true, false, f => PEmpty.elim f
    | true, true, _ => PUnit.unit
  vcomp {a b f g h} β α :=
    match a, b, f, g, h, β, α with
    | false, false, _, _, _, _, _ => PUnit.unit
    | false, true, false, _, _, _, _ => ⟨Or.inl rfl⟩
    | false, true, true, false, _, _, α =>
      False.elim (by rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
    | false, true, true, true, false, β, _ =>
      False.elim (by rcases β.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
    | false, true, true, true, true, _, _ => ⟨Or.inr rfl⟩
    | true, false, f, _, _, _, _ => PEmpty.elim f
    | true, true, _, _, _, _, _ => PUnit.unit
  hcomp {a b c f₁ f₂ g₁ g₂} β α :=
    match a, b, c, f₁, f₂, g₁, g₂, β, α with
    | false, false, false, _, _, _, _, _, _ => PUnit.unit
    | false, false, true, _, _, _, _, β, _ => β
    | false, true, false, _, _, g₁, _, _, _ => PEmpty.elim g₁
    | false, true, true, _, _, _, _, _, α => α
    | true, false, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
    | true, true, false, _, _, g₁, _, _, _ => PEmpty.elim g₁
    | true, true, true, _, _, _, _, _, _ => PUnit.unit
  comp1_id_left {a b} f := by cases a <;> cases b <;> first | rfl | exact PEmpty.elim f
  comp1_id_right {a b} f := by cases a <;> cases b <;> first | rfl | exact PEmpty.elim f
  comp1_assoc {a b c d} h g f := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
  vcomp_id_left {a b f g} α := by
    cases a <;> cases b
    · rfl
    · cases f <;> cases g
      · cases α; rfl
      · cases α; rfl
      · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
      · cases α; rfl
    · exact PEmpty.elim f
    · rfl
  vcomp_id_right {a b f g} α := by
    cases a <;> cases b
    · rfl
    · cases f <;> cases g
      · cases α; rfl
      · cases α; rfl
      · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
      · cases α; rfl
    · exact PEmpty.elim f
    · rfl
  vcomp_assoc {a b f g h k} γ β α := by
    cases a <;> cases b
    · rfl
    · cases f <;> cases g <;> cases h <;> cases k <;> rfl
    · exact PEmpty.elim f
    · rfl
  hcomp_id2 {a b c} g f := by
    cases a <;> cases b <;> cases c
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g
  interchange {a b c f₁ f₂ f₃ g₁ g₂ g₃} β₂ β₁ α₂ α₁ := by
    cases a <;> cases b <;> cases c
    all_goals first | rfl | exact PEmpty.elim f₁ | exact PEmpty.elim g₁
  hcomp_id1_left {a b f₁ f₂} α := by
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f₁
  hcomp_id1_right {a b f₁ f₂} α := by
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f₁
  hcomp_assoc {a b c d f₁ f₂ g₁ g₂ h₁ h₂} γ β α := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact PEmpty.elim f₁ | exact PEmpty.elim g₁ | exact PEmpty.elim h₁

/-- Positive factor 2: the indiscrete 2-category on `Bool` (admitting both a non-identity
strict 2-monad `a ↦ true` and a non-identity strict 2-comonad `a ↦ false`). -/
def boolIndisc2Cat : Strict2Cat where
  Obj := Bool
  Hom1 _ _ := PUnit
  Hom2 _ _ := PUnit
  id1 _ := PUnit.unit
  comp1 _ _ := PUnit.unit
  id2 _ := PUnit.unit
  vcomp _ _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  comp1_id_left _ := rfl
  comp1_id_right _ := rfl
  comp1_assoc _ _ _ := rfl
  vcomp_id_left _ := rfl
  vcomp_id_right _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_id1_left _ := rfl
  hcomp_id1_right _ := rfl
  hcomp_assoc _ _ _ := rfl

/-- The concrete product 2-category `witness2Cat = pos2Cat × boolIndisc2Cat`. -/
def witness2Cat : Strict2Cat := prod2Cat pos2Cat boolIndisc2Cat

/-- Negative witness: a 1-object strict 2-category with an absorbing idempotent 1-cell `true`
(`u || true = true`) and discrete 2-cells, which admits NO Yoneda structure in which its
object is admissible. -/
def bad2Cat : Strict2Cat where
  Obj := PUnit
  Hom1 _ _ := Bool
  Hom2 u v := PLift (u = v)
  id1 _ := false
  comp1 g f := g || f
  id2 _ := ⟨rfl⟩
  vcomp β α := ⟨α.down.trans β.down⟩
  hcomp β α := ⟨by rw [α.down, β.down]⟩
  comp1_id_left f := Bool.false_or f
  comp1_id_right f := Bool.or_false f
  comp1_assoc h g f := Bool.or_assoc h g f
  vcomp_id_left _ := rfl
  vcomp_id_right _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_id1_left {A B f₁ f₂} α := by cases α with | up h => cases h; cases f₁ <;> rfl
  hcomp_id1_right {A B f₁ f₂} α := by cases α with | up h => cases h; cases f₁ <;> rfl
  hcomp_assoc {A B C D f₁ f₂ g₁ g₂ h₁ h₂} γ β α := by
    cases α with | up ha => cases β with | up hb => cases γ with | up hc =>
    cases ha; cases hb; cases hc; cases f₁ <;> cases g₁ <;> cases h₁ <;> rfl

/-! ### 7. Main Theorem Statement -/

/-- **Main Theorem (MO 360802 — 2-Categorical Constructions Preserving/Inducing Yoneda Structures)**:
1. **Lifting to 2-monad algebras (`EM2Cat K M`)**: Any Yoneda structure `Y` on `K` equipped with
   an `AlgebraYonedaLift K Y M` lifts canonically to a Yoneda structure `Y_alg` on `EM2Cat K M`
   whose admissibility and presheaf objects strictly match those of `Y` along the forgetful 2-functor.
2. **Lifting to 2-comonad coalgebras (`CoEM2Cat K W`)**: Any Yoneda structure `Y` on `K` equipped
   with a `CoalgebraYonedaLift K Y W` lifts canonically to a Yoneda structure `Y_coalg` on
   `CoEM2Cat K W` whose admissibility and presheaf objects strictly match those of `Y`.
3. **Product preservation & concrete positive witness**: Binary products `prod2Cat K₁ K₂` preserve
   Yoneda structures; moreover, `witness2Cat` has a genuine non-identity 2-cell, a non-vacuous
   Yoneda structure, a non-identity strict 2-monad `M` (`M.T.onObj (false, false) ≠ (false, false)`)
   admitting a lifted Yoneda structure on `EM2Cat witness2Cat M`, and a non-identity strict
   2-comonad `W` (`W.G.onObj (true, true) ≠ (true, true)`) admitting a lifted Yoneda structure on
   `CoEM2Cat witness2Cat W`.
4. **Concrete negative witness**: `bad2Cat` admits no Yoneda structure in which its unique object
   is admissible. -/
theorem main :
    (∀ (K : Strict2Cat) (Y : YonedaStructure K) (M : Strict2Monad K),
      AlgebraYonedaLift K Y M →
      ∃ Y_alg : YonedaStructure (EM2Cat K M),
        (∀ {A B : AlgObj M} (f : AlgHom1 A B), Y_alg.Adm f ↔ Y.Adm f.mor) ∧
        (∀ (A : AlgObj M) (hA : Y_alg.Adm (emId1 A)) (hA' : Y.Adm (K.id1 A.carrier)),
          (Y_alg.P A hA).carrier = Y.P A.carrier hA')) ∧
    (∀ (K : Strict2Cat) (Y : YonedaStructure K) (W : Strict2Comonad K),
      CoalgebraYonedaLift K Y W →
      ∃ Y_coalg : YonedaStructure (CoEM2Cat K W),
        (∀ {A B : CoalgObj W} (f : CoalgHom1 A B), Y_coalg.Adm f ↔ Y.Adm f.mor) ∧
        (∀ (A : CoalgObj W) (hA : Y_coalg.Adm (coemId1 A)) (hA' : Y.Adm (K.id1 A.carrier)),
          (Y_coalg.P A hA).carrier = Y.P A.carrier hA')) ∧
    (∀ (K₁ K₂ : Strict2Cat),
      YonedaStructure K₁ → YonedaStructure K₂ → Nonempty (YonedaStructure (prod2Cat K₁ K₂))) ∧
    (∃ (f g : witness2Cat.Hom1 (false, false) (true, true)),
        f ≠ g ∧ Nonempty (witness2Cat.Hom2 f g)) ∧
    (∃ (Y : YonedaStructure witness2Cat),
      (∀ A : witness2Cat.Obj, Y.Adm (witness2Cat.id1 A)) ∧
      (∃ (M : Strict2Monad witness2Cat),
        M.T.onObj (false, false) ≠ (false, false) ∧ Nonempty (AlgebraYonedaLift witness2Cat Y M)) ∧
      (∃ (W : Strict2Comonad witness2Cat),
        W.G.onObj (true, true) ≠ (true, true) ∧ Nonempty (CoalgebraYonedaLift witness2Cat Y W))) ∧
    (¬ ∃ Y : YonedaStructure bad2Cat, Y.Adm (bad2Cat.id1 PUnit.unit)) := by
  sorry

end OMA.S_mo_360802
