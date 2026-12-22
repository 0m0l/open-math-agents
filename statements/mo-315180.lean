import Mathlib.Logic.Equiv.Defs

/-!
# Algebras for the Codensity Monad (`mo-315180`)

MathOverflow 315180 asks: given a functor `j : A → B`, when the right Kan extension
`T_j = Ran_j j` (the **codensity monad** of `j`) exists, is there a general rule to
determine the shape of its category of Eilenberg–Moore algebras `Alg(T_j)`?

We formalize the general structural theory characterizing `T_j` and `Alg(T_j)` in pure
constructive Lean 4:
1. **Canonical Codensity Monad**: Any right Kan extension `R = Ran_j j` canonically
   carries a monad structure `(T_j, η, μ)` uniquely determined by
   `ε ∘ (η · j) = id_j` and `ε ∘ (μ · j) = ε ∘ (T_j · ε)`.
2. **Dubuc–Leinster Terminal Monad Characterization**: The counit `ε` induces a
   canonical comparison lift `K_j : A → Alg(T_j)` with `U^{T_j} ∘ K_j = j`, and
   `(T_j, K_j)` is **terminal** among all monads `S` on `B` equipped with a lift
   `L : A → Alg(S)` over `j` (for every such `(S, L)`, there is a unique monad morphism
   `φ : S ⇒ T_j` satisfying `φ^* ∘ K_j = L`).
3. **Adjunction Rule (`F ⊣ j`)**: Whenever `j : A → B` has a left adjoint `F : B → A`,
   `Ran_j j` exists and its codensity monad coincides with the adjunction monad `j ∘ F`,
   so `Alg(T_j) = Alg(j ∘ F)`.
4. **Density Rule (`Ran_j j = Id_B`)**: Whenever `j` is dense (`Id_B` with `id_j` is
   `Ran_j j`), the forgetful functor `U^{T_j} : Alg(T_j) → B` is an isomorphism of
   categories (`Alg(T_j) ≅ B`).
5. **Non-Degenerate Positive and Negative Witnesses**:
   - **Continuation Codensity Monad on `Type`**: For `j : 1 → Type` sending `() ↦ Bool`,
     the continuation functor `Cont Bool X = (X → Bool) → Bool` satisfies the exact
     right Kan extension universal property of `Ran_j j` (yielding the non-trivial
     continuation monad `η x k = k x`, `μ Φ k = Φ (fun φ => φ k)`).
   - **Monadic Adjunction Recovery (`Alg(T_j) ≅ A`)**: For `j : 1 ↪ 2` (`() ↦ true`)
     with left adjoint `F : 2 → 1`, `T_j = const_true` is non-identity (`T_j ≠ Id_2`)
     and `K_j : 1 → Alg(T_j)` is an isomorphism of categories.
   - **Non-Recovery Counterexample (`Alg(T_j) ≇ A`)**: For `j : 2 → 1`, `T_j = Id_1`
     and `Alg(T_j) ≅ 1`, which cannot be isomorphic to `2` (since `false ≠ true`).
-/

namespace OMA.S_mo_315180

/-! ## Small Categories, Functors, Natural Transformations, and Isomorphisms -/

/-- A small category (categorical composition order: `comp g f` for `a → b → c`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of endpoints. -/
def castHom {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : C.Hom a₁ b₁) : C.Hom a₂ b₂ :=
  ha ▸ hb ▸ f

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def CatFunctor.id (C : SmallCat) : CatFunctor C C where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors (`G ∘ F` for `F : A → B`, `G : B → C`). -/
def CatFunctor.comp {A B C : SmallCat}
    (G : CatFunctor B C) (F : CatFunctor A B) : CatFunctor A C where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation `α : F ⇒ G`. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : (a : C.Obj) → D.Hom (F.obj a) (G.obj a)
  naturality : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.comp (G.map f) (app a) = D.comp (app b) (F.map f)

/-- Identity natural transformation. -/
def NatTrans.id {C D : SmallCat} (F : CatFunctor C D) : NatTrans F F where
  app a := D.id (F.obj a)
  naturality f := by rw [D.comp_id, D.id_comp]

/-- Vertical composition of natural transformations (`β ∘ α`). -/
def NatTrans.vcomp {C D : SmallCat} {F G H : CatFunctor C D}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app a := D.comp (β.app a) (α.app a)
  naturality f := by
    rw [← D.comp_assoc, β.naturality, D.comp_assoc, α.naturality, ← D.comp_assoc]

/-- Right whiskering `α · K : F ∘ K ⇒ G ∘ K`. -/
def NatTrans.whiskerRight {A B C : SmallCat} {F G : CatFunctor B C}
    (α : NatTrans F G) (K : CatFunctor A B) :
    NatTrans (CatFunctor.comp F K) (CatFunctor.comp G K) where
  app a := α.app (K.obj a)
  naturality f := α.naturality (K.map f)

/-- Left whiskering `H · α : H ∘ F ⇒ H ∘ G`. -/
def NatTrans.whiskerLeft {A B C : SmallCat} (H : CatFunctor B C)
    {F G : CatFunctor A B} (α : NatTrans F G) :
    NatTrans (CatFunctor.comp H F) (CatFunctor.comp H G) where
  app a := H.map (α.app a)
  naturality f := by
    dsimp [CatFunctor.comp]
    rw [← H.map_comp, α.naturality, H.map_comp]

/-- An isomorphism of small categories. -/
structure CatIso (C D : SmallCat) where
  toFun : CatFunctor C D
  invFun : CatFunctor D C
  left_inv : CatFunctor.comp invFun toFun = CatFunctor.id C
  right_inv : CatFunctor.comp toFun invFun = CatFunctor.id D

/-! ## Right Kan Extensions, Monads, and Eilenberg–Moore Algebras -/

/-- A right Kan extension `(T, ε)` of `j : A → B` along `j : A → B` (a codensity
extension): for every endofunctor `F : B → B`, the map `α ↦ ε ∘ (α · j)` is a
bijection `NatTrans F T ≃ NatTrans (F ∘ j) j`. -/
structure CodensityKan {A B : SmallCat} (j : CatFunctor A B) where
  T : CatFunctor B B
  counit : NatTrans (CatFunctor.comp T j) j
  univ : ∀ (F : CatFunctor B B) (β : NatTrans (CatFunctor.comp F j) j),
    ∃! (α : NatTrans F T), NatTrans.vcomp counit (NatTrans.whiskerRight α j) = β

/-- A monad `(T, η, μ)` on a small category `B`. -/
structure SmallMonad (B : SmallCat) where
  T : CatFunctor B B
  eta : NatTrans (CatFunctor.id B) T
  mu : NatTrans (CatFunctor.comp T T) T
  left_unit : ∀ b, B.comp (mu.app b) (eta.app (T.obj b)) = B.id (T.obj b)
  right_unit : ∀ b, B.comp (mu.app b) (T.map (eta.app b)) = B.id (T.obj b)
  assoc : ∀ b, B.comp (mu.app b) (mu.app (T.obj b)) = B.comp (mu.app b) (T.map (mu.app b))

/-- A morphism of monads `φ : S ⇒ M` on `B`. -/
structure MonadMorphism {B : SmallCat} (S M : SmallMonad B) where
  toNat : NatTrans S.T M.T
  map_eta : ∀ b, B.comp (toNat.app b) (S.eta.app b) = M.eta.app b
  map_mu : ∀ b,
    B.comp (toNat.app b) (S.mu.app b) =
      B.comp (M.mu.app b) (B.comp (M.T.map (toNat.app b)) (toNat.app (S.T.obj b)))

/-- An Eilenberg–Moore algebra `(b, act : T b → b)` for a monad `M` on `B`. -/
structure EMAlgebra {B : SmallCat} (M : SmallMonad B) where
  carrier : B.Obj
  act : B.Hom (M.T.obj carrier) carrier
  unit : B.comp act (M.eta.app carrier) = B.id carrier
  assoc : B.comp act (M.mu.app carrier) = B.comp act (M.T.map act)

/-- A homomorphism of Eilenberg–Moore algebras. -/
structure EMAlgHom {B : SmallCat} {M : SmallMonad B} (X Y : EMAlgebra M) where
  hom : B.Hom X.carrier Y.carrier
  comm : B.comp hom X.act = B.comp Y.act (M.T.map hom)

/-- The category `Alg(M)` of Eilenberg–Moore algebras of a monad `M` on `B`. -/
def emAlgCat {B : SmallCat} (M : SmallMonad B) : SmallCat where
  Obj := EMAlgebra M
  Hom := EMAlgHom
  id X := ⟨B.id X.carrier, by rw [M.T.map_id, B.id_comp, B.comp_id]⟩
  comp g f := ⟨B.comp g.hom f.hom, by
    rw [M.T.map_comp, B.comp_assoc, f.comm, ← B.comp_assoc, g.comm, B.comp_assoc]⟩
  id_comp f := by cases f; dsimp; congr 1; exact B.id_comp _
  comp_id f := by cases f; dsimp; congr 1; exact B.comp_id _
  comp_assoc h g f := by cases h; cases g; cases f; dsimp; congr 1; exact B.comp_assoc _ _ _

/-- The forgetful functor `U^M : Alg(M) → B`. -/
def emForget {B : SmallCat} (M : SmallMonad B) : CatFunctor (emAlgCat M) B where
  obj X := X.carrier
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction of algebras along a monad morphism `φ : S ⇒ M`, giving a functor
`φ^* : Alg(M) → Alg(S)` over `B`. -/
def restrictAlg {B : SmallCat} {S M : SmallMonad B} (φ : MonadMorphism S M) :
    CatFunctor (emAlgCat M) (emAlgCat S) where
  obj X :=
    { carrier := X.carrier
      act := B.comp X.act (φ.toNat.app X.carrier)
      unit := by
        cases X with | mk c act u a =>
        dsimp only
        rw [B.comp_assoc, φ.map_eta, u]
      assoc := by
        cases X with | mk c act u a =>
        dsimp only
        exact (B.comp_assoc act (φ.toNat.app c) (S.mu.app c)).trans <|
          (congrArg (B.comp act) (φ.map_mu c)).trans <|
          (B.comp_assoc act (M.mu.app c) _).symm.trans <|
          (congrArg (fun x => B.comp x _) a).trans <|
          (B.comp_assoc act (M.T.map act) _).trans <|
          (congrArg (B.comp act) <|
            (B.comp_assoc (M.T.map act) (M.T.map (φ.toNat.app c)) (φ.toNat.app (S.T.obj c))).symm.trans <|
            (congrArg (fun x => B.comp x (φ.toNat.app (S.T.obj c)))
              (M.T.map_comp act (φ.toNat.app c)).symm).trans <|
            φ.toNat.naturality (B.comp act (φ.toNat.app c))).trans <|
          (B.comp_assoc act (φ.toNat.app c) _).symm }
  map {X Y} f :=
    { hom := f.hom
      comm := by
        cases X with | mk cx ax ux axa =>
        cases Y with | mk cy ay uy aya =>
        cases f with | mk h hc =>
        dsimp only at hc ⊢
        calc B.comp h (B.comp ax (φ.toNat.app cx))
            = B.comp (B.comp h ax) (φ.toNat.app cx) := (B.comp_assoc _ _ _).symm
          _ = B.comp (B.comp ay (M.T.map h)) (φ.toNat.app cx) := by rw [hc]
          _ = B.comp ay (B.comp (M.T.map h) (φ.toNat.app cx)) := B.comp_assoc _ _ _
          _ = B.comp ay (B.comp (φ.toNat.app cy) (S.T.map h)) := by rw [φ.toNat.naturality]
          _ = B.comp (B.comp ay (φ.toNat.app cy)) (S.T.map h) := (B.comp_assoc _ _ _).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A lift of `j : A → B` to `Alg(S)` (a functor `L : A → Alg(S)` with `U^S ∘ L = j`). -/
structure MonadLift {A B : SmallCat} (j : CatFunctor A B) (S : SmallMonad B) where
  lift : CatFunctor A (emAlgCat S)
  fac : CatFunctor.comp (emForget S) lift = j

/-! ## Adjunctions (`F ⊣ j`) and Density -/

/-- A categorical adjunction `F ⊣ j` given by unit `η : Id_B ⇒ j ∘ F` and counit
`ε : F ∘ j ⇒ Id_A` satisfying the triangle identities. -/
structure SmallAdjunction {A B : SmallCat} (F : CatFunctor B A) (j : CatFunctor A B) where
  unit : NatTrans (CatFunctor.id B) (CatFunctor.comp j F)
  counit : NatTrans (CatFunctor.comp F j) (CatFunctor.id A)
  triangle_left : ∀ b, A.comp (counit.app (F.obj b)) (F.map (unit.app b)) = A.id (F.obj b)
  triangle_right : ∀ a, B.comp (j.map (counit.app a)) (unit.app (j.obj a)) = B.id (j.obj a)

/-- The adjunction monad `j ∘ F` induced by `F ⊣ j`. -/
def adjMonad {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) : SmallMonad B where
  T := CatFunctor.comp j F
  eta := adj.unit
  mu :=
    { app := fun b => j.map (adj.counit.app (F.obj b))
      naturality := fun f =>
        (j.map_comp (F.map f) (adj.counit.app (F.obj _))).symm.trans
          ((congrArg j.map (adj.counit.naturality (F.map f))).trans
            (j.map_comp (adj.counit.app (F.obj _)) (F.map (j.map (F.map f))))) }
  left_unit b := adj.triangle_right (F.obj b)
  right_unit b :=
    (j.map_comp (adj.counit.app (F.obj b)) (F.map (adj.unit.app b))).symm.trans
      ((congrArg j.map (adj.triangle_left b)).trans (j.map_id (F.obj b)))
  assoc b :=
    (j.map_comp (adj.counit.app (F.obj b)) (adj.counit.app (F.obj (j.obj (F.obj b))))).symm.trans
      ((congrArg j.map (adj.counit.naturality (adj.counit.app (F.obj b)))).trans
        (j.map_comp (adj.counit.app (F.obj b)) (F.map (j.map (adj.counit.app (F.obj b))))))

/-- A functor `j : A → B` is **dense** when `(Id_B, id_j)` is a right Kan extension
`Ran_j j`. -/
def IsDense {A B : SmallCat} (j : CatFunctor A B) : Prop :=
  ∀ (F : CatFunctor B B) (β : NatTrans (CatFunctor.comp F j) j),
    ∃! (α : NatTrans F (CatFunctor.id B)),
      NatTrans.vcomp (NatTrans.id j) (NatTrans.whiskerRight α j) = β

/-! ## Pointwise Continuation Codensity Monad on `Type` (for `j : 1 → Type`, `() ↦ Bool`) -/

/-- A `Type`-endofunctor (for expressing the pointwise codensity monad on `Type`). -/
structure TypeFunctor where
  obj : Type → Type
  map : {X Y : Type} → (X → Y) → obj X → obj Y
  map_id : ∀ {X} (x : obj X), map id x = x
  map_comp : ∀ {X Y Z} (g : Y → Z) (f : X → Y) (x : obj X),
    map (g ∘ f) x = map g (map f x)

/-- Natural transformation between `Type`-endofunctors. -/
structure TypeNat (F G : TypeFunctor) where
  app : (X : Type) → F.obj X → G.obj X
  naturality : ∀ {X Y} (f : X → Y) (x : F.obj X),
    G.map f (app X x) = app Y (F.map f x)

/-- The continuation endofunctor `Cont R X = (X → R) → R` on `Type`. -/
def contFunctor (R : Type) : TypeFunctor where
  obj X := (X → R) → R
  map f Φ k := Φ (k ∘ f)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-! ## Concrete Small Categories for Positive and Negative Witnesses -/

/-- The terminal category `1`. -/
def unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The walking arrow category `2` (`false → true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by
    cases a <;> cases b <;> cases c
    · left; rfl
    · right; rfl
    · left; rfl
    · right; rfl
    · exact Or.elim f.down (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    · right; rfl
    · exact Or.elim g.down (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    · right; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The inclusion `j : 1 ↪ 2` sending `() ↦ true`. -/
def trueInclFunctor : CatFunctor unitCat arrowCat where
  obj _ := true
  map _ := ⟨Or.inr rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The collapse functor `j : 2 → 1`. -/
def collapseFunctor : CatFunctor arrowCat unitCat where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Main Theorem (`mo-315180`) -/

/-- Complete structural characterization of codensity monads and their Eilenberg–Moore
algebras (MathOverflow 315180):
1. **Canonical Codensity Monad + Dubuc–Leinster Terminal Property**:
   Every codensity right Kan extension `R : CodensityKan j` canonically defines a monad
   `M` on `B` with underlying endofunctor `R.T` and canonical comparison lift
   `K_j : MonadLift j M`, such that for every monad `S` on `B` and every lift
   `L : MonadLift j S`, there exists a unique monad morphism `φ : MonadMorphism S M`
   satisfying `CatFunctor.comp (restrictAlg φ) K_j.lift = L.lift`.
2. **Adjunction Rule (`F ⊣ j`)**:
   Whenever `j : A → B` has a left adjoint `F : B → A`, `CodensityKan j` exists with
   underlying endofunctor `j ∘ F` and its induced codensity monad equals `adjMonad adj`
   (so `Alg(T_j) = Alg(j ∘ F)`).
3. **Density Rule (`IsDense j`)**:
   Whenever `j : A → B` is dense, `CodensityKan j` exists with underlying endofunctor
   `CatFunctor.id B`, and the forgetful functor `emForget M : Alg(T_j) → B` is part of
   an isomorphism of categories `CatIso (emAlgCat M) B`.
4. **Pointwise Witness (`Cont Bool = Ran_j j` for `j : 1 → Type, () ↦ Bool`)**:
   The continuation functor `contFunctor Bool` satisfies the exact right Kan extension
   universal property `∀ F : TypeFunctor, TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool)`,
   and `contFunctor Bool` is strictly non-identity (there exists `Φ : (Bool → Bool) → Bool`
   outside the image of `η : Bool → ((Bool → Bool) → Bool)`).
5. **Positive Adjunction Recovery Witness (`Alg(T_j) ≅ A` with `T_j ≠ Id_B`)**:
   For `trueInclFunctor : 1 ↪ 2`, there exists a codensity monad `M` on `arrowCat` with
   `M.T ≠ CatFunctor.id arrowCat` such that `Alg(M) ≅ unitCat`.
6. **Negative Non-Recovery Witness (`Alg(T_j) ≇ A`)**:
   For `collapseFunctor : 2 → 1`, `collapseFunctor` is dense, its codensity monad has
   `Alg(M) ≅ unitCat`, and `IsEmpty (CatIso (emAlgCat M) arrowCat)`. -/
theorem main :
    -- (1) Canonical codensity monad + Dubuc–Leinster terminal universal property
    (∀ {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j),
      ∃ (M : SmallMonad B) (K : MonadLift j M) (hT : M.T = R.T),
        (∀ a, B.comp (R.counit.app a)
          (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hT) (M.eta.app (j.obj a))) =
          B.id (j.obj a)) ∧
        (∀ (S : SmallMonad B) (L : MonadLift j S),
          ∃! (φ : MonadMorphism S M),
            CatFunctor.comp (restrictAlg φ) K.lift = L.lift)) ∧
    -- (2) Adjunction rule: F ⊣ j implies Ran_j j exists and equals the adjunction monad j ∘ F
    (∀ {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
       (adj : SmallAdjunction F j),
      ∃ (R : CodensityKan j) (hT : R.T = CatFunctor.comp j F),
        (∀ a, castHom (congrArg (fun G => G.obj (j.obj a)) hT) rfl (R.counit.app a) =
          j.map (adj.counit.app a)) ∧
        (∀ (M : SmallMonad B) (hMT : M.T = CatFunctor.comp j F),
          (∀ a, B.comp (j.map (adj.counit.app a))
            (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hMT) (M.eta.app (j.obj a))) =
            B.id (j.obj a)) →
          (∀ a, B.comp (j.map (adj.counit.app a))
            (castHom (congrArg (fun G => G.obj (G.obj (j.obj a))) hMT)
              (congrArg (fun G => G.obj (j.obj a)) hMT) (M.mu.app (j.obj a))) =
            B.comp (j.map (adj.counit.app a)) (j.map (F.map (j.map (adj.counit.app a))))) →
          M = adjMonad adj)) ∧
    -- (3) Density rule: IsDense j implies Alg(T_j) ≅ B
    (∀ {A B : SmallCat} {j : CatFunctor A B},
      IsDense j →
      ∃ (R : CodensityKan j) (M : SmallMonad B),
        R.T = CatFunctor.id B ∧ M.T = CatFunctor.id B ∧
        Nonempty (CatIso (emAlgCat M) B)) ∧
    -- (4) Pointwise Type witness: Cont Bool = Ran_j j for j(() ) = Bool, strictly non-identity
    ((∀ (F : TypeFunctor),
        Nonempty (TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool))) ∧
      (∃ Φ : (contFunctor Bool).obj Bool, ∀ b : Bool, (fun k => k b) ≠ Φ)) ∧
    -- (5) Positive witness: trueInclFunctor : 1 ↪ 2 has non-identity T_j and Alg(T_j) ≅ 1
    (∃ (R : CodensityKan trueInclFunctor) (M : SmallMonad arrowCat),
      M.T = R.T ∧ M.T ≠ CatFunctor.id arrowCat ∧
      Nonempty (CatIso (emAlgCat M) unitCat)) ∧
    -- (6) Negative witness: collapseFunctor : 2 → 1 is dense, Alg(T_j) ≅ 1, and Alg(T_j) ≇ 2
    (IsDense collapseFunctor ∧
      ∃ (M : SmallMonad unitCat),
        M.T = CatFunctor.id unitCat ∧
        Nonempty (CatIso (emAlgCat M) unitCat) ∧
        IsEmpty (CatIso (emAlgCat M) arrowCat)) := by
  sorry

end OMA.S_mo_315180
