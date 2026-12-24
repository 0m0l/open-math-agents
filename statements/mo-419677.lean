import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-419677: Homotopy Fixed Points vs Coalgebras

Source: https://mathoverflow.net/questions/419677/homotopy-fixed-points-vs-coalgebras

For a Galois cover `f : X → Y = X / G` with Galois group `G`, descent via comonadicity of the
adjunction `f* ⊣ f_*` identifies `Sh(X / G)` with the category `Coalg(f* f_*)` of coalgebras
for the comonad `f* f_*`, while equivariant descent identifies it with the category `Sh(X)^{hG}`
of homotopy fixed points `(A, {σ_g : A → g* A}_{g ∈ G})`.

This formalization establishes:
1. **Explicit Coalgebra-to-Cocycle Formula & Automatic Invertibility**: Given any adjunction
   `f* ⊣ f_*` equipped with a coherent `G`-action and deck-transformation isomorphisms
   `ι_g : f* ≅ g* f*`, Nikio's explicit composite
   `σ_g := g*(ε_A) ∘ ι_g(f_* A) ∘ a : A → g* A`
   for any `f* f_*`-coalgebra `(A, a)` satisfies the unit and cocycle conditions, and every
   `σ_g` is automatically an isomorphism with explicit two-sided inverse built from `g*(σ_{g⁻¹})`.
2. **Explicit Inverse Construction & Isomorphism of Categories**: Under the Galois base-change
   property (that `(f* f_* A, {g*(ε_A) ∘ ι_g(f_* A)}_{g ∈ G})` is a product cone for `{g* A}`),
   every homotopy fixed point `(A, σ)` uniquely induces an `f* f_*`-coalgebra `a_σ := tuple(σ)`,
   and the two constructions form a strict isomorphism of categories `Coalg(f* f_*) ≅ C^{hG}`
   (explicit bijections on objects and every hom-set preserving underlying morphisms).
3. **Positive Non-Degenerate Witness (2-Sheeted Galois Cover `Bool → Unit`)**: Concrete
   instantiation for `G = ℤ/2ℤ` acting freely on `Bool` over `Unit`, establishing the Galois
   base-change property, the full comonadic descent equivalence `Sh(Unit) ≃ Coalg(f* f_*)`, and
   a non-trivial twisted `ℤ/2ℤ`-equivariant sheaf witness (`σ_true ≠ id`).
4. **Negative Separation Witness (Ramified `ℤ/2ℤ`-Cover `ThreePt → Bool`)**: On the ramified
   `ℤ/2ℤ`-action swapping `p0 ↔ p1` and fixing `p2`, deck-transformation data still exists, yet
   Galois base change fails and the twisted homotopy fixed point on `ThreePt` is not isomorphic to
   any homotopy fixed point induced by an `f* f_*`-coalgebra.
-/

namespace OMA.S_mo_419677

/-- A group structure on a carrier type `Carrier`. -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A locally small category (objects in `Type 1`, hom-sets in `Type`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A covariant functor between locally small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- An adjunction `L ⊣ R` where `L : D → C` (pullback `f*`) and `R : C → D` (pushforward `f_*`). -/
structure Adjunction (C D : Cat) where
  L : Functor D C
  R : Functor C D
  unit : ∀ B, D.Hom B (R.obj (L.obj B))
  counit : ∀ A, C.Hom (L.obj (R.obj A)) A
  unit_nat : ∀ {B₁ B₂} (u : D.Hom B₁ B₂),
    D.comp (R.map (L.map u)) (unit B₁) = D.comp (unit B₂) u
  counit_nat : ∀ {A₁ A₂} (u : C.Hom A₁ A₂),
    C.comp (counit A₂) (L.map (R.map u)) = C.comp u (counit A₁)
  left_triangle : ∀ B,
    C.comp (counit (L.obj B)) (L.map (unit B)) = C.id (L.obj B)
  right_triangle : ∀ A,
    D.comp (R.map (counit A)) (unit (R.obj A)) = D.id (R.obj A)

/-- An Eilenberg-Moore coalgebra for the comonad `L ∘ R` induced by `adj : Adjunction C D`. -/
structure Coalg {C D : Cat} (adj : Adjunction C D) where
  obj : C.Obj
  coact : C.Hom obj (adj.L.obj (adj.R.obj obj))
  counit_law : C.comp (adj.counit obj) coact = C.id obj
  coassoc_law :
    C.comp (adj.L.map (adj.R.map coact)) coact =
    C.comp (adj.L.map (adj.unit (adj.R.obj obj))) coact

/-- A morphism of `L ∘ R`-coalgebras. -/
structure CoalgHom {C D : Cat} {adj : Adjunction C D} (X Y : Coalg adj) where
  hom : C.Hom X.obj Y.obj
  comm : C.comp (adj.L.map (adj.R.map hom)) X.coact = C.comp Y.coact hom

/-- An isomorphism of `L ∘ R`-coalgebras. -/
structure CoalgIso {C D : Cat} {adj : Adjunction C D} (X Y : Coalg adj) where
  hom : CoalgHom X Y
  inv : CoalgHom Y X
  inv_hom : C.comp inv.hom hom.hom = C.id X.obj
  hom_inv : C.comp hom.hom inv.hom = C.id Y.obj

/-- Transport an object equality `h : X = Y` into a morphism `C.Hom X Y`. -/
def eqHom (C : Cat) {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

/-- A coherent contravariant pseudofunctorial `G`-action on `C` (modeling pullback functors
`g* : Sh(X) → Sh(X)` with `(gh)* ≅ h* ∘ g*`, `1* ≅ Id`, and inverse cancellations
`g*(g⁻¹)* ≅ Id` and `(g⁻¹)* g* ≅ Id`). -/
structure GAction (C : Cat) (G : GroupData) where
  act : G.Carrier → Functor C C
  actOne : ∀ A, Iso C ((act G.one).obj A) A
  actOne_nat : ∀ {A B} (u : C.Hom A B),
    C.comp (actOne B).hom ((act G.one).map u) = C.comp u (actOne A).hom
  actMul : ∀ g h A, Iso C ((act (G.mul g h)).obj A) ((act h).obj ((act g).obj A))
  actMul_nat : ∀ g h {A B} (u : C.Hom A B),
    C.comp (actMul g h B).hom ((act (G.mul g h)).map u) =
    C.comp ((act h).map ((act g).map u)) (actMul g h A).hom
  actCancelL : ∀ g A, Iso C ((act g).obj ((act (G.inv g)).obj A)) A
  actCancelL_nat : ∀ g {A B} (u : C.Hom A B),
    C.comp (actCancelL g B).hom ((act g).map ((act (G.inv g)).map u)) =
    C.comp u (actCancelL g A).hom
  actCancelR : ∀ g A, Iso C ((act (G.inv g)).obj ((act g).obj A)) A
  actCancelR_nat : ∀ g {A B} (u : C.Hom A B),
    C.comp (actCancelR g B).hom ((act (G.inv g)).map ((act g).map u)) =
    C.comp u (actCancelR g A).hom
  actCancelL_eq : ∀ g A,
    C.comp (actCancelL g A).hom (actMul (G.inv g) g A).hom =
    C.comp (actOne A).hom (eqHom C (congrArg (fun k => (act k).obj A) (G.inv_mul g)))
  actCancelR_eq : ∀ g A,
    C.comp (actCancelR g A).hom (actMul g (G.inv g) A).hom =
    C.comp (actOne A).hom (eqHom C (congrArg (fun k => (act k).obj A) (G.mul_inv g)))
  actCancel_triangle : ∀ g A,
    C.comp (actCancelL g ((act g).obj A)).hom ((act g).map (actCancelR g A).inv) =
    C.id ((act g).obj A)

/-- A homotopy fixed point `(A, σ)` in `C^{hG}`: an object `A` equipped with a family of
isomorphisms `σ_g : A → g* A` satisfying the unit and cocycle conditions. -/
structure HFP {C : Cat} {G : GroupData} (act : GAction C G) where
  obj : C.Obj
  cocycle : ∀ g : G.Carrier, C.Hom obj ((act.act g).obj obj)
  cocycle_iso : ∀ g : G.Carrier,
    ∃ inv : C.Hom ((act.act g).obj obj) obj,
      C.comp inv (cocycle g) = C.id obj ∧
      C.comp (cocycle g) inv = C.id ((act.act g).obj obj)
  cocycle_one : C.comp (act.actOne obj).hom (cocycle G.one) = C.id obj
  cocycle_mul : ∀ g h : G.Carrier,
    C.comp (act.actMul g h obj).hom (cocycle (G.mul g h)) =
    C.comp ((act.act h).map (cocycle g)) (cocycle h)

/-- A `G`-equivariant morphism between homotopy fixed points in `C^{hG}`. -/
structure HFPHom {C : Cat} {G : GroupData} {act : GAction C G} (X Y : HFP act) where
  hom : C.Hom X.obj Y.obj
  equivar : ∀ g : G.Carrier,
    C.comp ((act.act g).map hom) (X.cocycle g) = C.comp (Y.cocycle g) hom

/-- An isomorphism in `C^{hG}`. -/
structure HFPIso {C : Cat} {G : GroupData} {act : GAction C G} (X Y : HFP act) where
  hom : HFPHom X Y
  inv : HFPHom Y X
  inv_hom : C.comp inv.hom hom.hom = C.id X.obj
  hom_inv : C.comp hom.hom inv.hom = C.id Y.obj

/-- Deck-transformation compatibility `f ∘ g = f` lifted to natural isomorphisms
`ι_g : f* ≅ g* ∘ f*` coherent with the `G`-action. -/
structure GaloisDeckData {C D : Cat} {G : GroupData}
    (adj : Adjunction C D) (act : GAction C G) where
  deckIso : ∀ g B, Iso C (adj.L.obj B) ((act.act g).obj (adj.L.obj B))
  deckIso_nat : ∀ g {B₁ B₂} (u : D.Hom B₁ B₂),
    C.comp ((act.act g).map (adj.L.map u)) (deckIso g B₁).hom =
    C.comp (deckIso g B₂).hom (adj.L.map u)
  deck_one : ∀ B,
    C.comp (act.actOne (adj.L.obj B)).hom (deckIso G.one B).hom = C.id (adj.L.obj B)
  deck_mul : ∀ g h B,
    C.comp (act.actMul g h (adj.L.obj B)).hom (deckIso (G.mul g h) B).hom =
    C.comp ((act.act h).map (deckIso g B).hom) (deckIso h B).hom

/-- Canonical comparison projection `π_g(A) : f* f_* A → g* A` defined as
`g*(ε_A) ∘ ι_g(f_* A)`. -/
def compProj {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (A : C.Obj) (g : G.Carrier) :
    C.Hom (adj.L.obj (adj.R.obj A)) ((act.act g).obj A) :=
  C.comp ((act.act g).map (adj.counit A)) (gd.deckIso g (adj.R.obj A)).hom

/-- Nikio's explicit coalgebra-to-cocycle formula:
`σ_g := g*(ε_A) ∘ ι_g(f_* A) ∘ a : A → g* A`. -/
def coalgToCocycle {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.Hom X.obj ((act.act g).obj X.obj) :=
  C.comp (compProj gd X.obj g) X.coact

/-- Nikio's candidate inverse for `σ_g`, built explicitly from `g*(σ_{g⁻¹})`:
`α_g ∘ g*(σ_{g⁻¹}) : g* A → g*(g⁻¹)* A → A`. -/
def nikioInv {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.Hom ((act.act g).obj X.obj) X.obj :=
  C.comp (act.actCancelL g X.obj).hom ((act.act g).map (coalgToCocycle gd X (G.inv g)))

/-- The Galois base-change property: `(f* f_* A, {compProj gd A g}_{g ∈ G})` is a product cone
for the family `{g* A}_{g ∈ G}` in `C` (i.e. `Φ_A : f* f_* A ≅ ∏_{g ∈ G} g* A`). -/
structure GaloisBaseChangeData {C D : Cat} {G : GroupData}
    (adj : Adjunction C D) (act : GAction C G) where
  deck : GaloisDeckData adj act
  tuple : ∀ {Z A : C.Obj},
    (∀ g : G.Carrier, C.Hom Z ((act.act g).obj A)) → C.Hom Z (adj.L.obj (adj.R.obj A))
  compProj_tuple : ∀ {Z A : C.Obj} (u : ∀ g : G.Carrier, C.Hom Z ((act.act g).obj A))
    (g : G.Carrier), C.comp (compProj deck A g) (tuple u) = u g
  tuple_uniq : ∀ {Z A : C.Obj} (f₁ f₂ : C.Hom Z (adj.L.obj (adj.R.obj A))),
    (∀ g : G.Carrier, C.comp (compProj deck A g) f₁ = C.comp (compProj deck A g) f₂) →
    f₁ = f₂

/-- Standard comparison functor `K : D → Coalg(f* f_*)` sending `B` to `(f* B, f* η_B)`. -/
def comparisonCoalg {C D : Cat} (adj : Adjunction C D) (B : D.Obj) : Coalg adj where
  obj := adj.L.obj B
  coact := adj.L.map (adj.unit B)
  counit_law := adj.left_triangle B
  coassoc_law := by
    rw [← adj.L.map_comp, ← adj.L.map_comp]
    exact congrArg adj.L.map (adj.unit_nat (adj.unit B))

/-- Action of the comparison functor `K` on morphisms. -/
def comparisonCoalgHom {C D : Cat} (adj : Adjunction C D) {B₁ B₂ : D.Obj}
    (u : D.Hom B₁ B₂) : CoalgHom (comparisonCoalg adj B₁) (comparisonCoalg adj B₂) where
  hom := adj.L.map u
  comm := by
    change C.comp (adj.L.map (adj.R.map (adj.L.map u))) (adj.L.map (adj.unit B₁)) =
      C.comp (adj.L.map (adj.unit B₂)) (adj.L.map u)
    rw [← adj.L.map_comp, ← adj.L.map_comp]
    exact congrArg adj.L.map (adj.unit_nat u)

/-! ### Concrete Witnesses: Discrete Sheaves, `ℤ/2ℤ` Galois Cover, and Ramified Cover -/

/-- Multiplication in `ℤ/2ℤ` on `Bool` (`false` is the identity). -/
def z2Mul : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- The group `ℤ/2ℤ` on `Bool` with `z2Mul`. -/
def z2Group : GroupData where
  Carrier := Bool
  one := false
  mul := z2Mul
  inv := fun b => b
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul := by intro a; cases a <;> rfl
  mul_inv := by intro a; cases a <;> rfl

/-- The category `Sh(X)` of sheaves (families of sets) on a discrete space `X`. -/
def discSh (X : Type) : Cat where
  Obj := X → Type
  Hom := fun A B => ∀ x : X, A x → B x
  id := fun _ _ a => a
  comp := fun g f x a => g x (f x a)
  id_comp := by intro _ _ _; rfl
  comp_id := by intro _ _ _; rfl
  comp_assoc := by intro _ _ _ _ _ _ _; rfl

/-- The pullback-pushforward adjunction `f* ⊣ f_*` on discrete sheaves for any map `f : X → Y`. -/
def discAdj {X Y : Type} (f : X → Y) : Adjunction (discSh X) (discSh Y) where
  L := {
    obj := fun B x => B (f x)
    map := fun u x b => u (f x) b
    map_id := by intro _; rfl
    map_comp := by intro _ _ _ _ _; rfl
  }
  R := {
    obj := fun A y => ∀ p : { x : X // f x = y }, A p.1
    map := fun u _ s p => u p.1 (s p)
    map_id := by intro _; rfl
    map_comp := by intro _ _ _ _ _; rfl
  }
  unit := fun _ _ b p => p.2.symm ▸ b
  counit := fun _ x s => s ⟨x, rfl⟩
  unit_nat := by
    intro B₁ B₂ u
    funext y b p
    cases p with
    | mk x hx =>
      subst hx
      rfl
  counit_nat := by intro _ _ _; rfl
  left_triangle := by intro _; rfl
  right_triangle := by
    intro A
    funext y s p
    cases p with
    | mk x hx =>
      subst hx
      rfl

/-- Positive witness: the 2-sheeted `ℤ/2ℤ`-Galois cover `f : Bool → Unit`. -/
def covMap : Bool → Unit := fun _ => ()

/-- Adjunction `f* ⊣ f_*` for the 2-sheeted Galois cover `Bool → Unit`. -/
def covAdj : Adjunction (discSh Bool) (discSh Unit) := discAdj covMap

/-- The `ℤ/2ℤ`-action on `Sh(Bool)` by deck transformations `(g* A)(x) = A(z2Mul g x)`. -/
def covGAction : GAction (discSh Bool) z2Group where
  act := fun g => {
    obj := fun A x => A (z2Mul g x)
    map := fun u x a => u (z2Mul g x) a
    map_id := by intro _; rfl
    map_comp := by intro _ _ _ _ _; rfl
  }
  actOne := fun _ => {
    hom := fun _ a => a
    inv := fun _ a => a
    inv_hom := rfl
    hom_inv := rfl
  }
  actOne_nat := by intro _ _ _; rfl
  actMul := fun g h A => {
    hom := fun x a => cast (congrArg A (by cases g <;> cases h <;> cases x <;> rfl)) a
    inv := fun x a => cast (congrArg A (by cases g <;> cases h <;> cases x <;> rfl)) a
    inv_hom := by
      funext x a
      cases g <;> cases h <;> cases x <;> rfl
    hom_inv := by
      funext x a
      cases g <;> cases h <;> cases x <;> rfl
  }
  actMul_nat := by
    intro g h A B u
    funext x a
    cases g <;> cases h <;> cases x <;> rfl
  actCancelL := fun g A => {
    hom := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv_hom := by
      funext x a
      cases g <;> cases x <;> rfl
    hom_inv := by
      funext x a
      cases g <;> cases x <;> rfl
  }
  actCancelL_nat := by
    intro g A B u
    funext x a
    cases g <;> cases x <;> rfl
  actCancelR := fun g A => {
    hom := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv_hom := by
      funext x a
      cases g <;> cases x <;> rfl
    hom_inv := by
      funext x a
      cases g <;> cases x <;> rfl
  }
  actCancelR_nat := by
    intro g A B u
    funext x a
    cases g <;> cases x <;> rfl
  actCancelL_eq := by
    intro g A
    funext x a
    cases g <;> cases x <;> rfl
  actCancelR_eq := by
    intro g A
    funext x a
    cases g <;> cases x <;> rfl
  actCancel_triangle := by
    intro g A
    funext x a
    cases g <;> cases x <;> rfl

/-- Canonical deck-transformation data for the 2-sheeted cover `Bool → Unit`. -/
def covDeckData : GaloisDeckData covAdj covGAction where
  deckIso := fun _ _ => {
    hom := fun _ b => b
    inv := fun _ b => b
    inv_hom := rfl
    hom_inv := rfl
  }
  deckIso_nat := by intro _ _ _ _; rfl
  deck_one := by intro _; rfl
  deck_mul := by
    intro g h B
    funext x b
    cases g <;> cases h <;> cases x <;> rfl

/-- Non-trivial twisted homotopy fixed point on `Bool`: constant fiber `Bool` with the
non-trivial involution `not` for `g = true`. -/
def covTwistedHFP : HFP covGAction where
  obj := fun _ => Bool
  cocycle := fun g _ b => z2Mul g b
  cocycle_iso := fun g =>
    ⟨fun _ b => z2Mul g b,
      by funext x b; cases g <;> cases b <;> rfl,
      by funext x b; cases g <;> cases b <;> rfl⟩
  cocycle_one := rfl
  cocycle_mul := by
    intro g h
    funext x b
    cases g <;> cases h <;> cases x <;> cases b <;> rfl

/-- Three-point space for the ramified `ℤ/2ℤ`-cover negative witness. -/
inductive ThreePt : Type
  | p0 | p1 | p2
  deriving DecidableEq

/-- Negative witness: the ramified `ℤ/2ℤ`-cover `ThreePt → Bool` (`p0, p1 ↦ false`, `p2 ↦ true`). -/
def ramMap : ThreePt → Bool
  | .p0 => false
  | .p1 => false
  | .p2 => true

/-- The `ℤ/2ℤ`-action on `ThreePt` swapping `p0 ↔ p1` and fixing `p2`. -/
def ramAct : Bool → ThreePt → ThreePt
  | false, x => x
  | true, .p0 => .p1
  | true, .p1 => .p0
  | true, .p2 => .p2

/-- Adjunction `f* ⊣ f_*` for the ramified cover `ThreePt → Bool`. -/
def ramAdj : Adjunction (discSh ThreePt) (discSh Bool) := discAdj ramMap

/-- The `ℤ/2ℤ`-action on `Sh(ThreePt)` induced by `ramAct`. -/
def ramGAction : GAction (discSh ThreePt) z2Group where
  act := fun g => {
    obj := fun A x => A (ramAct g x)
    map := fun u x a => u (ramAct g x) a
    map_id := by intro _; rfl
    map_comp := by intro _ _ _ _ _; rfl
  }
  actOne := fun _ => {
    hom := fun _ a => a
    inv := fun _ a => a
    inv_hom := rfl
    hom_inv := rfl
  }
  actOne_nat := by intro _ _ _; rfl
  actMul := fun g h A => {
    hom := fun x a => cast (congrArg A (by cases g <;> cases h <;> cases x <;> rfl)) a
    inv := fun x a => cast (congrArg A (by cases g <;> cases h <;> cases x <;> rfl)) a
    inv_hom := by
      funext x a
      cases g <;> cases h <;> cases x <;> rfl
    hom_inv := by
      funext x a
      cases g <;> cases h <;> cases x <;> rfl
  }
  actMul_nat := by
    intro g h A B u
    funext x a
    cases g <;> cases h <;> cases x <;> rfl
  actCancelL := fun g A => {
    hom := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv_hom := by
      funext x a
      cases g <;> cases x <;> rfl
    hom_inv := by
      funext x a
      cases g <;> cases x <;> rfl
  }
  actCancelL_nat := by
    intro g A B u
    funext x a
    cases g <;> cases x <;> rfl
  actCancelR := fun g A => {
    hom := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv := fun x a => cast (congrArg A (by cases g <;> cases x <;> rfl)) a
    inv_hom := by
      funext x a
      cases g <;> cases x <;> rfl
    hom_inv := by
      funext x a
      cases g <;> cases x <;> rfl
  }
  actCancelR_nat := by
    intro g A B u
    funext x a
    cases g <;> cases x <;> rfl
  actCancelL_eq := by
    intro g A
    funext x a
    cases g <;> cases x <;> rfl
  actCancelR_eq := by
    intro g A
    funext x a
    cases g <;> cases x <;> rfl
  actCancel_triangle := by
    intro g A
    funext x a
    cases g <;> cases x <;> rfl

/-- Deck-transformation data still holds for the ramified cover `ThreePt → Bool`. -/
def ramDeckData : GaloisDeckData ramAdj ramGAction where
  deckIso := fun g B => {
    hom := fun x b => cast (congrArg B (by cases g <;> cases x <;> rfl)) b
    inv := fun x b => cast (congrArg B (by cases g <;> cases x <;> rfl)) b
    inv_hom := by
      funext x b
      cases g <;> cases x <;> rfl
    hom_inv := by
      funext x b
      cases g <;> cases x <;> rfl
  }
  deckIso_nat := by
    intro g B₁ B₂ u
    funext x b
    cases g <;> cases x <;> rfl
  deck_one := by
    intro B
    funext x b
    cases x <;> rfl
  deck_mul := by
    intro g h B
    funext x b
    cases g <;> cases h <;> cases x <;> rfl

/-- Twisted homotopy fixed point on the ramified cover `ThreePt → Bool` (acting by `not` on
every fiber, including at the ramified fixed point `p2`). -/
def ramTwistedHFP : HFP ramGAction where
  obj := fun _ => Bool
  cocycle := fun g _ b => z2Mul g b
  cocycle_iso := fun g =>
    ⟨fun _ b => z2Mul g b,
      by funext x b; cases g <;> cases b <;> rfl,
      by funext x b; cases g <;> cases b <;> rfl⟩
  cocycle_one := rfl
  cocycle_mul := by
    intro g h
    funext x b
    cases g <;> cases h <;> cases b <;> rfl

/-- Main theorem for mo-419677:
1. **Nikio's Formula & Automatic Invertibility**: For any `GaloisDeckData adj act` and any
   `f* f_*`-coalgebra `X`, `coalgToCocycle gd X` satisfies the unit and cocycle conditions, and
   `nikioInv gd X g` is a two-sided inverse to `coalgToCocycle gd X g`.
2. **Explicit Isomorphism of Categories `Coalg(f* f_*) ≅ C^{hG}`**: Under `GaloisBaseChangeData`,
   there is an explicit `Equiv` on objects `eObj : Coalg adj ≃ HFP act` whose forward map is
   Nikio's `coalgToCocycle` and whose inverse map is `a_σ = bc.tuple σ`, together with hom-set
   bijections `CoalgHom X₁ X₂ ≃ HFPHom (eObj X₁) (eObj X₂)` preserving underlying morphisms.
3. **Positive Non-Degenerate Witness (`Bool → Unit`)**: `covDeckData` extends to a
   `GaloisBaseChangeData`, the comparison functor `K : Sh(Unit) → Coalg(covAdj)` is an
   equivalence of categories, and the non-trivial twisted homotopy fixed point `covTwistedHFP`
   (`σ_true ≠ id`) corresponds to a coalgebra descending along `K`.
4. **Negative Separation Witness (`ThreePt → Bool`)**: `ramDeckData` admits no
   `GaloisBaseChangeData`, and `ramTwistedHFP` is not isomorphic in `Sh(ThreePt)^{h(ℤ/2)}` to any
   homotopy fixed point induced by a `ramAdj`-coalgebra. -/
theorem main :
    (∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
        (gd : GaloisDeckData adj act) (X : Coalg adj),
      C.comp (act.actOne X.obj).hom (coalgToCocycle gd X G.one) = C.id X.obj ∧
      (∀ g h : G.Carrier,
        C.comp (act.actMul g h X.obj).hom (coalgToCocycle gd X (G.mul g h)) =
        C.comp ((act.act h).map (coalgToCocycle gd X g)) (coalgToCocycle gd X h)) ∧
      (∀ g : G.Carrier,
        C.comp (nikioInv gd X g) (coalgToCocycle gd X g) = C.id X.obj ∧
        C.comp (coalgToCocycle gd X g) (nikioInv gd X g) = C.id ((act.act g).obj X.obj))) ∧
    (∀ {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}
        (bc : GaloisBaseChangeData adj act),
      ∃ eObj : Coalg adj ≃ HFP act,
        (∀ X : Coalg adj, (eObj X).obj = X.obj ∧
          ∀ g : G.Carrier, HEq ((eObj X).cocycle g) (coalgToCocycle bc.deck X g)) ∧
        (∀ Y : HFP act, (eObj.symm Y).obj = Y.obj ∧
          HEq (eObj.symm Y).coact (bc.tuple Y.cocycle)) ∧
        (∀ X₁ X₂ : Coalg adj,
          ∃ eHom : CoalgHom X₁ X₂ ≃ HFPHom (eObj X₁) (eObj X₂),
            ∀ f : CoalgHom X₁ X₂, HEq (eHom f).hom f.hom)) ∧
    ((∃ bc : GaloisBaseChangeData covAdj covGAction, bc.deck = covDeckData) ∧
      (∃ D : Coalg covAdj → (Unit → Type),
        (∀ B : Unit → Type, Nonempty (Iso (discSh Unit) (D (comparisonCoalg covAdj B)) B)) ∧
        (∀ X : Coalg covAdj, Nonempty (CoalgIso (comparisonCoalg covAdj (D X)) X))) ∧
      ((¬ HEq (covTwistedHFP.cocycle true) ((discSh Bool).id covTwistedHFP.obj)) ∧
        ∃ X : Coalg covAdj, X.obj = covTwistedHFP.obj ∧
          ∀ g : Bool, HEq (coalgToCocycle covDeckData X g) (covTwistedHFP.cocycle g))) ∧
    ((¬ ∃ bc : GaloisBaseChangeData ramAdj ramGAction, bc.deck = ramDeckData) ∧
      (∀ (X : Coalg ramAdj) (H : HFP ramGAction),
        H.obj = X.obj →
        (∀ g : Bool, HEq (H.cocycle g) (coalgToCocycle ramDeckData X g)) →
        ¬ Nonempty (HFPIso H ramTwistedHFP))) := by
  sorry

end OMA.S_mo_419677
