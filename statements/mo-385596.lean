import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 385596: Monads and modules, and the bicompletion under Kleisli and Eilenberg-Moore objects

Formalization of the canonical structural relationships between Street's 2-category of monads
`Mnd(C)`, its dual `MndOp(C)`, Lack-Street's completions `EM(C)` and `KL(C)` under Eilenberg-Moore
and Kleisli objects, and Wood's 2-category `Mod(C)` of monads and bimodules in a strict 2-category `C`:

1. **Mnd -> EM canonical 2-functor (`MndToEMTheorem`)**:
   For every strict 2-category `C`, `Mnd(C)` and `EM(C)` have the same objects (monads) and 1-cells
   (monad morphisms), connected by a canonical identity-on-objects-and-1-cells 2-functor
   `J_EM : Mnd(C) -> EM(C)` mapping a monad 2-cell `sigma : f => g` to `(g . eta_s) o sigma : f => g s`,
   preserving vertical identities and vertical composition.
2. **MndOp -> KL dual canonical 2-functor (`MndOpToKLTheorem`)**:
   Dually, `MndOp(C)` and `KL(C)` share objects (monads) and 1-cells (monad opmorphisms), connected
   by `J_KL : MndOp(C) -> KL(C)` mapping `sigma : f => g` to `(eta_t . g) o sigma : f => t g`,
   preserving vertical identities and vertical composition.
3. **Free-module embeddings into Mod(C) (`EMKLIntoModTheorem`)**:
   Both `EM(C)` and `KL(C)` embed into the 2-category `Mod(C)` of monads and bimodules via free
   right-module (`(f, phi) |-> f s`) and free left-module (`(f, phi) |-> t f`) assignments, and
   both embeddings are bijective (full and faithful) on 2-cells.
4. **Why right/left adjoints to C -> Mnd, C -> EM, C -> KL, and C -> Mod coincide (`AdjointEquivalenceTheorem`)**:
   - Out of any identity monad `iota(X) = (X, 1_X)` into any monad `T`, the canonical maps
     `Mnd(C)(iota(X), T) -> EM(C)(iota(X), T) -> Mod(C)(iota(X), T)` are isomorphisms on 2-cells
     and (for `Mnd -> Mod`) on 1-cells as well, so right 2-adjoints to `iota_Mnd`, `iota_EM`, and
     `iota_Mod` (i.e. Eilenberg-Moore objects in `C`) are canonically equivalent.
   - Dually, from any monad `S` into any identity monad `iota(X)`, the canonical maps
     `MndOp(C)(S, iota(X)) -> KL(C)(S, iota(X)) -> Mod(C)(S, iota(X))` are isomorphisms on 2-cells
     and (for `MndOp -> Mod`) on 1-cells as well, so left 2-adjoints to `iota_MndOp`, `iota_KL`, and
     `iota_Mod` (i.e. Kleisli objects in `C`) are canonically equivalent.
5. **Non-degenerate concrete separation witness (`ConcreteSeparationWitness`)**:
   There exists a concrete strict 2-category `C` with non-identity monads witnessing that:
   - `J_EM : Mnd(C) -> EM(C)` is strictly not full on 2-cells (there is an EM 2-cell with no Mnd 2-cell);
   - `J_KL : MndOp(C) -> KL(C)` is strictly not full on 2-cells (there is a KL 2-cell with no MndOp 2-cell);
   - `EM(C)` and `KL(C)` have genuinely distinct 1-cells between the same pair of monads, unified inside `Mod(C)`.
-/

namespace OMA.S_mo_385596

/-- A strict 2-category presented via vertical composition and left/right whiskering. -/
structure TwoCat where
  Obj : Type
  Hom₁ : Obj → Obj → Type
  id₁ : ∀ A : Obj, Hom₁ A A
  comp₁ : ∀ {A B C : Obj}, Hom₁ B C → Hom₁ A B → Hom₁ A C
  id₁_comp₁ : ∀ {A B : Obj} (f : Hom₁ A B), comp₁ (id₁ B) f = f
  comp₁_id₁ : ∀ {A B : Obj} (f : Hom₁ A B), comp₁ f (id₁ A) = f
  comp₁_assoc : ∀ {A B C D : Obj} (h : Hom₁ C D) (g : Hom₁ B C) (f : Hom₁ A B),
    comp₁ (comp₁ h g) f = comp₁ h (comp₁ g f)
  Hom₂ : ∀ {A B : Obj}, Hom₁ A B → Hom₁ A B → Type
  id₂ : ∀ {A B : Obj} (f : Hom₁ A B), Hom₂ f f
  vcomp : ∀ {A B : Obj} {f g h : Hom₁ A B}, Hom₂ g h → Hom₂ f g → Hom₂ f h
  id₂_vcomp : ∀ {A B : Obj} {f g : Hom₁ A B} (α : Hom₂ f g), vcomp (id₂ g) α = α
  vcomp_id₂ : ∀ {A B : Obj} {f g : Hom₁ A B} (α : Hom₂ f g), vcomp α (id₂ f) = α
  vcomp_assoc : ∀ {A B : Obj} {f g h k : Hom₁ A B}
    (γ : Hom₂ h k) (β : Hom₂ g h) (α : Hom₂ f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  whiskL : ∀ {A B C : Obj} (g : Hom₁ B C) {f₁ f₂ : Hom₁ A B},
    Hom₂ f₁ f₂ → Hom₂ (comp₁ g f₁) (comp₁ g f₂)
  whiskR : ∀ {A B C : Obj} {g₁ g₂ : Hom₁ B C},
    Hom₂ g₁ g₂ → (f : Hom₁ A B) → Hom₂ (comp₁ g₁ f) (comp₁ g₂ f)
  whiskL_id₂ : ∀ {A B C : Obj} (g : Hom₁ B C) (f : Hom₁ A B),
    whiskL g (id₂ f) = id₂ (comp₁ g f)
  whiskL_vcomp : ∀ {A B C : Obj} (g : Hom₁ B C) {f₁ f₂ f₃ : Hom₁ A B}
    (β : Hom₂ f₂ f₃) (α : Hom₂ f₁ f₂),
    whiskL g (vcomp β α) = vcomp (whiskL g β) (whiskL g α)
  whiskR_id₂ : ∀ {A B C : Obj} (g : Hom₁ B C) (f : Hom₁ A B),
    whiskR (id₂ g) f = id₂ (comp₁ g f)
  whiskR_vcomp : ∀ {A B C : Obj} {g₁ g₂ g₃ : Hom₁ B C}
    (β : Hom₂ g₂ g₃) (α : Hom₂ g₁ g₂) (f : Hom₁ A B),
    whiskR (vcomp β α) f = vcomp (whiskR β f) (whiskR α f)
  whiskL_id₁ : ∀ {A B : Obj} {f₁ f₂ : Hom₁ A B} (α : Hom₂ f₁ f₂),
    HEq (whiskL (id₁ B) α) α
  whiskR_id₁ : ∀ {A B : Obj} {g₁ g₂ : Hom₁ A B} (α : Hom₂ g₁ g₂),
    HEq (whiskR α (id₁ A)) α
  whiskL_comp₁ : ∀ {A B C D : Obj} (h : Hom₁ C D) (g : Hom₁ B C) {f₁ f₂ : Hom₁ A B}
    (α : Hom₂ f₁ f₂),
    HEq (whiskL (comp₁ h g) α) (whiskL h (whiskL g α))
  whiskR_comp₁ : ∀ {A B C D : Obj} {h₁ h₂ : Hom₁ C D} (α : Hom₂ h₁ h₂)
    (g : Hom₁ B C) (f : Hom₁ A B),
    HEq (whiskR α (comp₁ g f)) (whiskR (whiskR α g) f)
  whiskL_whiskR : ∀ {A B C D : Obj} (h : Hom₁ C D) {g₁ g₂ : Hom₁ B C}
    (α : Hom₂ g₁ g₂) (f : Hom₁ A B),
    HEq (whiskL h (whiskR α f)) (whiskR (whiskL h α) f)
  interchange : ∀ {A B C : Obj} {g₁ g₂ : Hom₁ B C} {f₁ f₂ : Hom₁ A B}
    (β : Hom₂ g₁ g₂) (α : Hom₂ f₁ f₂),
    vcomp (whiskR β f₂) (whiskL g₁ α) = vcomp (whiskL g₂ α) (whiskR β f₁)

namespace TwoCat

/-- Transport a 2-cell along equalities of its domain and codomain 1-cells. -/
def cast₂ (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom₂ f₁ g₁) : C.Hom₂ f₂ g₂ :=
  hf ▸ hg ▸ α

/-- A monad `(obj, endo, unit, mult)` in a strict 2-category `C`. -/
structure Monad (C : TwoCat) where
  obj : C.Obj
  endo : C.Hom₁ obj obj
  unit : C.Hom₂ (C.id₁ obj) endo
  mult : C.Hom₂ (C.comp₁ endo endo) endo
  left_unit :
    C.vcomp mult (C.cast₂ (C.comp₁_id₁ endo) rfl (C.whiskL endo unit)) = C.id₂ endo
  right_unit :
    C.vcomp mult (C.cast₂ (C.id₁_comp₁ endo) rfl (C.whiskR unit endo)) = C.id₂ endo
  assoc :
    C.vcomp mult (C.whiskL endo mult) =
    C.vcomp mult (C.cast₂ (C.comp₁_assoc endo endo endo) rfl (C.whiskR mult endo))

/-- The identity monad `iota(A) = (A, 1_A)` on an object `A` of `C`. -/
def idMonad (C : TwoCat) (A : C.Obj) : Monad C where
  obj := A
  endo := C.id₁ A
  unit := C.id₂ (C.id₁ A)
  mult := C.cast₂ (C.id₁_comp₁ (C.id₁ A)).symm rfl (C.id₂ (C.id₁ A))
  left_unit := by
    have hid : ∀ {f g : C.Hom₁ A A} (h : f = g),
        C.vcomp (C.cast₂ h.symm rfl (C.id₂ g)) (C.cast₂ h rfl (C.id₂ f)) = C.id₂ g := by
      intro f g h; cases h; exact C.id₂_vcomp (C.id₂ f)
    rw [C.whiskL_id₂]
    exact hid (C.id₁_comp₁ (C.id₁ A))
  right_unit := by
    have hid : ∀ {f g : C.Hom₁ A A} (h : f = g),
        C.vcomp (C.cast₂ h.symm rfl (C.id₂ g)) (C.cast₂ h rfl (C.id₂ f)) = C.id₂ g := by
      intro f g h; cases h; exact C.id₂_vcomp (C.id₂ f)
    rw [C.whiskR_id₂]
    exact hid (C.id₁_comp₁ (C.id₁ A))
  assoc := by
    have hL : ∀ (k : C.Hom₁ A A) {f g : C.Hom₁ A A} (h : f = g),
        C.whiskL k (C.cast₂ h.symm rfl (C.id₂ g)) =
        C.cast₂ (congrArg (C.comp₁ k) h.symm) rfl (C.id₂ (C.comp₁ k g)) := by
      intro k f g h; cases h; exact C.whiskL_id₂ k f
    have hR : ∀ {f g : C.Hom₁ A A} (h : f = g) (k : C.Hom₁ A A),
        C.whiskR (C.cast₂ h.symm rfl (C.id₂ g)) k =
        C.cast₂ (congrArg (fun x => C.comp₁ x k) h.symm) rfl (C.id₂ (C.comp₁ g k)) := by
      intro f g h k; cases h; exact C.whiskR_id₂ f k
    have hcast : ∀ {f g h : C.Hom₁ A A} (hf : f = g) (hg : g = h) (α : C.Hom₂ f (C.comp₁ (C.id₁ A) (C.id₁ A))),
        C.cast₂ hg rfl (C.cast₂ hf rfl α) = C.cast₂ (hf.trans hg) rfl α := by
      intro f g h hf hg α; cases hf; cases hg; rfl
    rw [hL (C.id₁ A) (C.id₁_comp₁ (C.id₁ A)), hR (C.id₁_comp₁ (C.id₁ A)) (C.id₁ A), hcast]

/-! ### 1-cells and 2-cells in `Mnd(C)` and `EM(C)` -/

/-- A monad morphism `(f, phi) : S -> T`, i.e. a 1-cell in both `Mnd(C)` and `EM(C)`. -/
structure MndHom {C : TwoCat} (S T : Monad C) where
  map : C.Hom₁ S.obj T.obj
  law : C.Hom₂ (C.comp₁ T.endo map) (C.comp₁ map S.endo)
  law_unit :
    C.vcomp law (C.cast₂ (C.id₁_comp₁ map) rfl (C.whiskR T.unit map)) =
    C.cast₂ (C.comp₁_id₁ map) rfl (C.whiskL map S.unit)
  law_mult :
    C.vcomp law (C.cast₂ (C.comp₁_assoc T.endo T.endo map) rfl (C.whiskR T.mult map)) =
    C.vcomp (C.cast₂ (C.comp₁_assoc map S.endo S.endo).symm rfl (C.whiskL map S.mult))
      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo map S.endo) rfl (C.whiskR law S.endo))
               (C.whiskL T.endo law))

/-- A 2-cell in Street's `Mnd(C)` between parallel monad morphisms. -/
structure MndCell {C : TwoCat} {S T : Monad C} (F G : MndHom S T) where
  cell : C.Hom₂ F.map G.map
  compat :
    C.vcomp (C.whiskR cell S.endo) F.law = C.vcomp G.law (C.whiskL T.endo cell)

/-- A 2-cell in Lack-Street's `EM(C)` between parallel monad morphisms (reduced form):
    a 2-cell `rho : F.map => G.map o S.endo` satisfying the Lack-Street axiom. -/
structure EMCell {C : TwoCat} {S T : Monad C} (F G : MndHom S T) where
  cell : C.Hom₂ F.map (C.comp₁ G.map S.endo)
  compat :
    C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
      (C.vcomp (C.whiskR cell S.endo) F.law) =
    C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo G.map S.endo) rfl (C.whiskR G.law S.endo))
               (C.whiskL T.endo cell))

/-- Vertical identity in `Mnd(C)`. -/
def MndCell.id {C : TwoCat} {S T : Monad C} (F : MndHom S T) : MndCell F F where
  cell := C.id₂ F.map
  compat := by rw [C.whiskR_id₂, C.whiskL_id₂, C.id₂_vcomp, C.vcomp_id₂]

/-- Vertical composition in `Mnd(C)`. -/
def MndCell.vcomp {C : TwoCat} {S T : Monad C} {F G H : MndHom S T}
    (β : MndCell G H) (α : MndCell F G) : MndCell F H where
  cell := C.vcomp β.cell α.cell
  compat := by
    rw [C.whiskR_vcomp, C.vcomp_assoc, α.compat, ← C.vcomp_assoc, β.compat,
        C.vcomp_assoc, C.whiskL_vcomp]

/-! ### 1-cells and 2-cells in `MndOp(C)` and `KL(C)` -/

/-- A monad opmorphism `(f, phi) : S -> T`, i.e. a 1-cell in both `MndOp(C)` and `KL(C)`. -/
structure MndOpHom {C : TwoCat} (S T : Monad C) where
  map : C.Hom₁ S.obj T.obj
  law : C.Hom₂ (C.comp₁ map S.endo) (C.comp₁ T.endo map)
  law_unit :
    C.vcomp law (C.cast₂ (C.comp₁_id₁ map) rfl (C.whiskL map S.unit)) =
    C.cast₂ (C.id₁_comp₁ map) rfl (C.whiskR T.unit map)
  law_mult :
    C.vcomp law (C.cast₂ (C.comp₁_assoc map S.endo S.endo).symm rfl (C.whiskL map S.mult)) =
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo map) rfl (C.whiskR T.mult map))
      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo map S.endo).symm rfl (C.whiskL T.endo law))
               (C.whiskR law S.endo))

/-- A 2-cell in `MndOp(C)` between parallel monad opmorphisms. -/
structure MndOpCell {C : TwoCat} {S T : Monad C} (F G : MndOpHom S T) where
  cell : C.Hom₂ F.map G.map
  compat :
    C.vcomp (C.whiskL T.endo cell) F.law = C.vcomp G.law (C.whiskR cell S.endo)

/-- A 2-cell in Lack-Street's `KL(C)` between parallel monad opmorphisms (reduced form):
    a 2-cell `rho : F.map => T.endo o G.map` satisfying the Kleisli axiom. -/
structure KLCell {C : TwoCat} {S T : Monad C} (F G : MndOpHom S T) where
  cell : C.Hom₂ F.map (C.comp₁ T.endo G.map)
  compat :
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
      (C.vcomp (C.whiskL T.endo cell) F.law) =
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo G.map S.endo).symm rfl (C.whiskL T.endo G.law))
               (C.whiskR cell S.endo))

/-- Vertical identity in `MndOp(C)`. -/
def MndOpCell.id {C : TwoCat} {S T : Monad C} (F : MndOpHom S T) : MndOpCell F F where
  cell := C.id₂ F.map
  compat := by rw [C.whiskL_id₂, C.whiskR_id₂, C.id₂_vcomp, C.vcomp_id₂]

/-- Vertical composition in `MndOp(C)`. -/
def MndOpCell.vcomp {C : TwoCat} {S T : Monad C} {F G H : MndOpHom S T}
    (β : MndOpCell G H) (α : MndOpCell F G) : MndOpCell F H where
  cell := C.vcomp β.cell α.cell
  compat := by
    rw [C.whiskL_vcomp, C.vcomp_assoc, α.compat, ← C.vcomp_assoc, β.compat,
        C.vcomp_assoc, C.whiskR_vcomp]

/-! ### 1-cells and 2-cells in `Mod(C)` (monads and bimodules) -/

/-- A `(S, T)`-bimodule `(m, lact, ract) : S -> T`, i.e. a 1-cell in `Mod(C)`:
    left `T`-action `T.endo o m => m` and right `S`-action `m o S.endo => m` commuting. -/
structure Bimod {C : TwoCat} (S T : Monad C) where
  map : C.Hom₁ S.obj T.obj
  lact : C.Hom₂ (C.comp₁ T.endo map) map
  ract : C.Hom₂ (C.comp₁ map S.endo) map
  lact_unit :
    C.vcomp lact (C.cast₂ (C.id₁_comp₁ map) rfl (C.whiskR T.unit map)) = C.id₂ map
  lact_mult :
    C.vcomp lact (C.whiskL T.endo lact) =
    C.vcomp lact (C.cast₂ (C.comp₁_assoc T.endo T.endo map) rfl (C.whiskR T.mult map))
  ract_unit :
    C.vcomp ract (C.cast₂ (C.comp₁_id₁ map) rfl (C.whiskL map S.unit)) = C.id₂ map
  ract_mult :
    C.vcomp ract (C.whiskR ract S.endo) =
    C.vcomp ract (C.cast₂ (C.comp₁_assoc map S.endo S.endo).symm rfl (C.whiskL map S.mult))
  bimod_assoc :
    C.vcomp lact (C.whiskL T.endo ract) =
    C.vcomp ract (C.cast₂ (C.comp₁_assoc T.endo map S.endo) rfl (C.whiskR lact S.endo))

/-- A 2-cell in `Mod(C)` between parallel `(S, T)`-bimodules. -/
structure BimodCell {C : TwoCat} {S T : Monad C} (M N : Bimod S T) where
  cell : C.Hom₂ M.map N.map
  compatL : C.vcomp cell M.lact = C.vcomp N.lact (C.whiskL T.endo cell)
  compatR : C.vcomp cell M.ract = C.vcomp N.ract (C.whiskR cell S.endo)

/-- Vertical identity in `Mod(C)`. -/
def BimodCell.id {C : TwoCat} {S T : Monad C} (M : Bimod S T) : BimodCell M M where
  cell := C.id₂ M.map
  compatL := by rw [C.whiskL_id₂, C.id₂_vcomp, C.vcomp_id₂]
  compatR := by rw [C.whiskR_id₂, C.id₂_vcomp, C.vcomp_id₂]

/-- Vertical composition in `Mod(C)`. -/
def BimodCell.vcomp {C : TwoCat} {S T : Monad C} {M N P : Bimod S T}
    (β : BimodCell N P) (α : BimodCell M N) : BimodCell M P where
  cell := C.vcomp β.cell α.cell
  compatL := by
    rw [C.vcomp_assoc, α.compatL, ← C.vcomp_assoc, β.compatL, C.vcomp_assoc, C.whiskL_vcomp]
  compatR := by
    rw [C.vcomp_assoc, α.compatR, ← C.vcomp_assoc, β.compatR, C.vcomp_assoc, C.whiskR_vcomp]

end TwoCat

open TwoCat

/-! ### Part 1: Canonical 2-functor `J_EM : Mnd(C) -> EM(C)` -/

/-- `EM(C)` carries canonical vertical identity and composition on reduced 2-cells, and the
    canonical identity-on-objects-and-1-cells map `J_EM : MndCell F G -> EMCell F G` given by
    `sigma |-> (G.map . S.unit) o sigma` is a functor on every hom-category. -/
def MndToEMTheorem : Prop :=
  ∀ (C : TwoCat) (S T : Monad C),
    ∃ (emId : ∀ (F : MndHom S T), EMCell F F)
      (emComp : ∀ {F G H : MndHom S T}, EMCell G H → EMCell F G → EMCell F H)
      (jEM : ∀ {F G : MndHom S T}, MndCell F G → EMCell F G),
      -- Canonical formulas
      (∀ (F : MndHom S T),
        (emId F).cell = C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) ∧
      (∀ {F G H : MndHom S T} (β : EMCell G H) (α : EMCell F G),
        (emComp β α).cell =
          C.vcomp (C.cast₂ (C.comp₁_assoc H.map S.endo S.endo).symm rfl (C.whiskL H.map S.mult))
            (C.vcomp (C.whiskR β.cell S.endo) α.cell)) ∧
      (∀ {F G : MndHom S T} (σ : MndCell F G),
        (jEM σ).cell =
          C.vcomp (C.cast₂ (C.comp₁_id₁ G.map) rfl (C.whiskL G.map S.unit)) σ.cell) ∧
      -- Vertical category laws in EM(C)
      (∀ {F G : MndHom S T} (α : EMCell F G), emComp (emId G) α = α) ∧
      (∀ {F G : MndHom S T} (α : EMCell F G), emComp α (emId F) = α) ∧
      (∀ {F G H K : MndHom S T} (γ : EMCell H K) (β : EMCell G H) (α : EMCell F G),
        emComp (emComp γ β) α = emComp γ (emComp β α)) ∧
      -- Functoriality of J_EM
      (∀ (F : MndHom S T), jEM (MndCell.id F) = emId F) ∧
      (∀ {F G H : MndHom S T} (β : MndCell G H) (α : MndCell F G),
        jEM (MndCell.vcomp β α) = emComp (jEM β) (jEM α))

/-! ### Part 2: Dual canonical 2-functor `J_KL : MndOp(C) -> KL(C)` -/

/-- Dually, `KL(C)` carries canonical vertical identity and composition on reduced 2-cells, and
    `J_KL : MndOpCell F G -> KLCell F G` given by `sigma |-> (T.unit . G.map) o sigma` is a
    functor on every hom-category. -/
def MndOpToKLTheorem : Prop :=
  ∀ (C : TwoCat) (S T : Monad C),
    ∃ (klId : ∀ (F : MndOpHom S T), KLCell F F)
      (klComp : ∀ {F G H : MndOpHom S T}, KLCell G H → KLCell F G → KLCell F H)
      (jKL : ∀ {F G : MndOpHom S T}, MndOpCell F G → KLCell F G),
      -- Canonical formulas
      (∀ (F : MndOpHom S T),
        (klId F).cell = C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) ∧
      (∀ {F G H : MndOpHom S T} (β : KLCell G H) (α : KLCell F G),
        (klComp β α).cell =
          C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo H.map) rfl (C.whiskR T.mult H.map))
            (C.vcomp (C.whiskL T.endo β.cell) α.cell)) ∧
      (∀ {F G : MndOpHom S T} (σ : MndOpCell F G),
        (jKL σ).cell =
          C.vcomp (C.cast₂ (C.id₁_comp₁ G.map) rfl (C.whiskR T.unit G.map)) σ.cell) ∧
      -- Vertical category laws in KL(C)
      (∀ {F G : MndOpHom S T} (α : KLCell F G), klComp (klId G) α = α) ∧
      (∀ {F G : MndOpHom S T} (α : KLCell F G), klComp α (klId F) = α) ∧
      (∀ {F G H K : MndOpHom S T} (γ : KLCell H K) (β : KLCell G H) (α : KLCell F G),
        klComp (klComp γ β) α = klComp γ (klComp β α)) ∧
      -- Functoriality of J_KL
      (∀ (F : MndOpHom S T), jKL (MndOpCell.id F) = klId F) ∧
      (∀ {F G H : MndOpHom S T} (β : MndOpCell G H) (α : MndOpCell F G),
        jKL (MndOpCell.vcomp β α) = klComp (jKL β) (jKL α))

/-! ### Part 3: Full-and-faithful-on-2-cells embeddings of `EM(C)` and `KL(C)` into `Mod(C)` -/

/-- Both `EM(C)` and `KL(C)` embed into `Mod(C)` on every hom-category via free right-module
    `(f, phi) |-> f o s` and free left-module `(f, phi) |-> t o f` constructions, and both
    embeddings induce canonical bijections on 2-cells. -/
def EMKLIntoModTheorem : Prop :=
  ∀ (C : TwoCat) (S T : Monad C),
    -- Free right-module embedding EM(C)(S, T) -> Mod(C)(S, T)
    (∃ (embEM : MndHom S T → Bimod S T)
       (embEM₂ : ∀ {F G : MndHom S T}, EMCell F G ≃ BimodCell (embEM F) (embEM G)),
      (∀ F, (embEM F).map = C.comp₁ F.map S.endo) ∧
      (∀ {F G : MndHom S T} (ρ : EMCell F G),
        HEq (embEM₂ ρ).cell
          (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
            (C.whiskR ρ.cell S.endo))) ∧
      (∀ {F G : MndHom S T} (α : BimodCell (embEM F) (embEM G))
         (hF : (embEM F).map = C.comp₁ F.map S.endo)
         (hG : (embEM G).map = C.comp₁ G.map S.endo),
        (embEM₂.symm α).cell =
          C.vcomp (C.cast₂ hF hG α.cell)
            (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)))) ∧
    -- Free left-module embedding KL(C)(S, T) -> Mod(C)(S, T)
    (∃ (embKL : MndOpHom S T → Bimod S T)
       (embKL₂ : ∀ {F G : MndOpHom S T}, KLCell F G ≃ BimodCell (embKL F) (embKL G)),
      (∀ F, (embKL F).map = C.comp₁ T.endo F.map) ∧
      (∀ {F G : MndOpHom S T} (ρ : KLCell F G),
        HEq (embKL₂ ρ).cell
          (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
            (C.whiskL T.endo ρ.cell))) ∧
      (∀ {F G : MndOpHom S T} (α : BimodCell (embKL F) (embKL G))
         (hF : (embKL F).map = C.comp₁ T.endo F.map)
         (hG : (embKL G).map = C.comp₁ T.endo G.map),
        (embKL₂.symm α).cell =
          C.vcomp (C.cast₂ hF hG α.cell)
            (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))))

/-! ### Part 4: Exact Hom-Category Isomorphisms Explaining Adjoint Equivalence -/

/-- Out of any identity monad `iota(X)`, `Mnd(C)(iota(X), T) ~= EM(C)(iota(X), T) ~= Mod(C)(iota(X), T)`;
    dually, into any identity monad `iota(X)`, `MndOp(C)(S, iota(X)) ~= KL(C)(S, iota(X)) ~= Mod(C)(S, iota(X))`.
    This explains why right adjoints to `C -> Mnd(C)`, `C -> EM(C)`, `C -> Mod(C)` (EM objects)
    and left adjoints to `C -> MndOp(C)`, `C -> KL(C)`, `C -> Mod(C)` (Kleisli objects) coincide. -/
def AdjointEquivalenceTheorem : Prop :=
  (∀ (C : TwoCat) (X : C.Obj) (T : Monad C),
    -- (a) Mnd(iota(X), T) -> EM(iota(X), T) is a bijection on 2-cells via J_EM
    (∀ (F G : MndHom (idMonad C X) T),
      ∃ e : MndCell F G ≃ EMCell F G,
        ∀ σ, (e σ).cell = C.cast₂ rfl (C.comp₁_id₁ G.map).symm σ.cell) ∧
    -- (b) MndHom(iota(X), T) ~= Bimod(iota(X), T) on 1-cells and 2-cells
    (∃ (e₁ : MndHom (idMonad C X) T ≃ Bimod (idMonad C X) T)
       (e₂ : ∀ (F G : MndHom (idMonad C X) T), MndCell F G ≃ BimodCell (e₁ F) (e₁ G)),
      (∀ F, (e₁ F).map = F.map) ∧
      (∀ F G σ, HEq (e₂ F G σ).cell σ.cell))) ∧
  (∀ (C : TwoCat) (S : Monad C) (X : C.Obj),
    -- (c) MndOp(S, iota(X)) -> KL(S, iota(X)) is a bijection on 2-cells via J_KL
    (∀ (F G : MndOpHom S (idMonad C X)),
      ∃ e : MndOpCell F G ≃ KLCell F G,
        ∀ σ, (e σ).cell = C.cast₂ rfl (C.id₁_comp₁ G.map).symm σ.cell) ∧
    -- (d) MndOpHom(S, iota(X)) ~= Bimod(S, iota(X)) on 1-cells and 2-cells
    (∃ (e₁ : MndOpHom S (idMonad C X) ≃ Bimod S (idMonad C X))
       (e₂ : ∀ (F G : MndOpHom S (idMonad C X)), MndOpCell F G ≃ BimodCell (e₁ F) (e₁ G)),
      (∀ F, (e₁ F).map = F.map) ∧
      (∀ F G σ, HEq (e₂ F G σ).cell σ.cell)))

/-! ### Part 5: Concrete Non-Degenerate Separation Witness -/

/-- A concrete strict 2-category `C` with non-identity monads witnessing:
    (1) `J_EM : Mnd(C) -> EM(C)` is strictly not full on 2-cells;
    (2) `J_KL : MndOp(C) -> KL(C)` is strictly not full on 2-cells;
    (3) `MndHom` (EM 1-cells) and `MndOpHom` (KL 1-cells) are genuinely distinct between the same
        pair of monads `U, V`, while both embed into `Bimod U V`. -/
def ConcreteSeparationWitness : Prop :=
  ∃ (C : TwoCat) (S T : Monad C)
    (F₁ G₁ : MndHom S T)
    (F₂ G₂ : MndOpHom T S)
    (U V : Monad C)
    (K : MndOpHom U V),
    -- Non-identity monad
    S.endo ≠ C.id₁ S.obj ∧
    -- Strict non-fullness of J_EM : Mnd(C) -> EM(C)
    Nonempty (EMCell F₁ G₁) ∧
    (MndCell F₁ G₁ → False) ∧
    -- Strict non-fullness of J_KL : MndOp(C) -> KL(C)
    Nonempty (KLCell F₂ G₂) ∧
    (MndOpCell F₂ G₂ → False) ∧
    -- Separation of KL 1-cells from EM 1-cells between the same monads (U, V)
    (∀ M : MndHom U V, M.map ≠ K.map)

theorem main :
    MndToEMTheorem ∧
    MndOpToKLTheorem ∧
    EMKLIntoModTheorem ∧
    AdjointEquivalenceTheorem ∧
    ConcreteSeparationWitness := by
  sorry

end OMA.S_mo_385596
