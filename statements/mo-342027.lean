import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 342027: Adjoint actions in abstract tensor categories.
https://mathoverflow.net/questions/342027

In an Ab-enriched (additive) symmetric monoidal category `C`, an object `g`
equipped with a natural transformation `η : g ⊗ - ⟹ id_C` satisfying the
tensor-derivation (Leibniz) law

  (α_{g, a, b}) ≫ η_{a ⊗ b}
    = (η_a ⊗ id_b) + (β_{g, a} ⊗ id_b) ≫ α_{a, g, b} ≫ (id_a ⊗ η_b)

generalizes the adjoint representation of a Lie group in `Rep G` (Deligne's /
Vogel's categorical Lie algebra `Lie(C)` representing tensor derivations of the
identity functor).

We formalize:
1. Unit annihilation: every tensor derivation `(g, η)` annihilates the monoidal
   unit (`η_I = 0`).
2. Automatic Lie module action & Jacobi identity: every tensor derivation
   `(g, η)` equips every object `a : C.Obj` with a commutator-respecting action
   of `(g, η_g)`, makes `η_g : g ⊗ g ⟶ g` satisfy the internal Jacobi identity,
   and forces the symmetrized bracket `η_g + β_{g, g} ≫ η_g` to act by zero on
   every object of `C`.
3. Universal / faithful tensor derivations: any faithful (in particular,
   universal) tensor derivation `(g, η)` automatically makes `(g, η_g)` an
   internal Lie algebra in `C` (antisymmetric + Jacobi), and any two universal
   tensor derivations are uniquely isomorphic as internal Lie algebras.
4. Abelian-group functoriality of `Der^⊗(C)` and non-degenerate concrete
   witnesses in the additive symmetric monoidal category `Rep_ℤ(b₂)` of
   finite-basis `ℤ`-representations of the 2D non-abelian Lie algebra `b₂`:
   - Positive witness: the adjoint representation `b2Adjoint` carries a
     faithful, non-zero, non-abelian, antisymmetric tensor derivation.
   - Negative witness: the left unitor `λ : I ⊗ - ⟹ id` is a natural
     transformation that is NOT a tensor derivation (`λ_I ≠ 0`).
-/

namespace OMA.S_mo_342027

/-- An Ab-enriched (additive) symmetric monoidal category (diagram-order composition). -/
structure AddSymMonCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  -- Additive (Ab-enriched) structure on Hom-sets
  zero : ∀ {X Y : Obj}, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add zero f = f
  add_zero : ∀ {X Y : Obj} (f : Hom X Y), add f zero = f
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  add_left_neg : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero
  comp_zero : ∀ {X Y Z : Obj} (f : Hom X Y), comp f (zero (X := Y) (Y := Z)) = zero
  zero_comp : ∀ {X Y Z : Obj} (g : Hom Y Z), comp (zero (X := X) (Y := Y)) g = zero
  comp_add : ∀ {X Y Z : Obj} (f : Hom X Y) (g₁ g₂ : Hom Y Z),
    comp f (add g₁ g₂) = add (comp f g₁) (comp f g₂)
  add_comp : ∀ {X Y Z : Obj} (f₁ f₂ : Hom X Y) (g : Hom Y Z),
    comp (add f₁ f₂) g = add (comp f₁ g) (comp f₂ g)
  -- Symmetric monoidal structure
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ (X Y : Obj), tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  tensor_zero_left : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (g : Hom X₂ Y₂),
    tensorHom (zero (X := X₁) (Y := Y₁)) g = zero
  tensor_zero_right : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁),
    tensorHom f (zero (X := X₂) (Y := Y₂)) = zero
  tensor_add_left : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f₁ f₂ : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    tensorHom (add f₁ f₂) g = add (tensorHom f₁ g) (tensorHom f₂ g)
  tensor_add_right : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g₁ g₂ : Hom X₂ Y₂),
    tensorHom f (add g₁ g₂) = add (tensorHom f g₁) (tensorHom f g₂)
  unit : Obj
  assocIso : ∀ X Y Z : Obj, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z : Obj, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv_right : ∀ X Y Z : Obj,
    comp (assocIso X Y Z) (assocInv X Y Z) = id (tensorObj (tensorObj X Y) Z)
  assoc_inv_left : ∀ X Y Z : Obj,
    comp (assocInv X Y Z) (assocIso X Y Z) = id (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorHom (tensorHom f g) h) (assocIso Y₁ Y₂ Y₃) =
      comp (assocIso X₁ X₂ X₃) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Hom (tensorObj unit X) X
  leftUnitorInv : ∀ X : Obj, Hom X (tensorObj unit X)
  leftUnitor_inv_right : ∀ X : Obj, comp (leftUnitor X) (leftUnitorInv X) = id (tensorObj unit X)
  leftUnitor_inv_left : ∀ X : Obj, comp (leftUnitorInv X) (leftUnitor X) = id X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id unit) f) (leftUnitor Y) = comp (leftUnitor X) f
  rightUnitor : ∀ X : Obj, Hom (tensorObj X unit) X
  rightUnitorInv : ∀ X : Obj, Hom X (tensorObj X unit)
  rightUnitor_inv_right : ∀ X : Obj, comp (rightUnitor X) (rightUnitorInv X) = id (tensorObj X unit)
  rightUnitor_inv_left : ∀ X : Obj, comp (rightUnitorInv X) (rightUnitor X) = id X
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom f (id unit)) (rightUnitor Y) = comp (rightUnitor X) f
  braid : ∀ X Y : Obj, Hom (tensorObj X Y) (tensorObj Y X)
  braid_inv : ∀ X Y : Obj, comp (braid X Y) (braid Y X) = id (tensorObj X Y)
  braid_nat : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    comp (tensorHom f g) (braid Y₁ Y₂) = comp (braid X₁ X₂) (tensorHom g f)
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assocIso W X Y) (id Z))
      (comp (assocIso W (tensorObj X Y) Z) (tensorHom (id W) (assocIso X Y Z))) =
      comp (assocIso (tensorObj W X) Y Z) (assocIso W X (tensorObj Y Z))
  triangle : ∀ X Y : Obj,
    comp (assocIso X unit Y) (tensorHom (id X) (leftUnitor Y)) =
      tensorHom (rightUnitor X) (id Y)
  hexagon : ∀ X Y Z : Obj,
    comp (assocIso X Y Z) (comp (braid X (tensorObj Y Z)) (assocIso Y Z X)) =
      comp (tensorHom (braid X Y) (id Z))
        (comp (assocIso Y X Z) (tensorHom (id Y) (braid X Z)))

/-- A natural transformation `η : g ⊗ - ⟹ id_C`. -/
structure TensorNat (C : AddSymMonCat) (g : C.Obj) where
  app : ∀ a : C.Obj, C.Hom (C.tensorObj g a) a
  natural : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.comp (C.tensorHom (C.id g) f) (app b) = C.comp (app a) f

/-- The Leibniz / tensor-derivation condition for a natural transformation `g ⊗ - ⟹ id_C`. -/
def IsTensorDerivation {C : AddSymMonCat} {g : C.Obj} (η : TensorNat C g) : Prop :=
  ∀ a b : C.Obj,
    C.comp (C.assocIso g a b) (η.app (C.tensorObj a b)) =
      C.add (C.tensorHom (η.app a) (C.id b))
        (C.comp (C.tensorHom (C.braid g a) (C.id b))
          (C.comp (C.assocIso a g b) (C.tensorHom (C.id a) (η.app b))))

/-- A tensor derivation `(g, η)` in `C`. -/
structure TensorDeriv (C : AddSymMonCat) (g : C.Obj) extends TensorNat C g where
  leibniz : IsTensorDerivation toTensorNat

/-- Faithfulness of a tensor derivation `(g, η)`: morphisms `X ⟶ g` inducing the zero
derivation on all objects must vanish. -/
def IsFaithfulDeriv {C : AddSymMonCat} {g : C.Obj} (η : TensorDeriv C g) : Prop :=
  ∀ (X : C.Obj) (h : C.Hom X g),
    (∀ a : C.Obj, C.comp (C.tensorHom h (C.id a)) (η.app a) = C.zero) → h = C.zero

/-- Universal property of `Lie(C)`: `(g, η)` represents the functor `Der^⊗(C) : C^op ⟶ Ab`. -/
def IsUniversalDeriv {C : AddSymMonCat} {g : C.Obj} (η : TensorDeriv C g) : Prop :=
  ∀ (X : C.Obj) (δ : TensorDeriv C X),
    ∃ f : C.Hom X g,
      (∀ a : C.Obj, C.comp (C.tensorHom f (C.id a)) (η.app a) = δ.app a) ∧
      (∀ f' : C.Hom X g,
        (∀ a : C.Obj, C.comp (C.tensorHom f' (C.id a)) (η.app a) = δ.app a) → f' = f)

/-- The internal Jacobi identity for a bracket `μ : g ⊗ g ⟶ g` in `C`. -/
def SatisfiesJacobi {C : AddSymMonCat} {g : C.Obj}
    (μ : C.Hom (C.tensorObj g g) g) : Prop :=
  C.comp (C.tensorHom μ (C.id g)) μ =
    C.add
      (C.comp (C.assocIso g g g) (C.comp (C.tensorHom (C.id g) μ) μ))
      (C.neg (C.comp (C.tensorHom (C.braid g g) (C.id g))
        (C.comp (C.assocIso g g g) (C.comp (C.tensorHom (C.id g) μ) μ))))

/-- Antisymmetry for an internal bracket `μ : g ⊗ g ⟶ g`. -/
def SatisfiesAntisym {C : AddSymMonCat} {g : C.Obj}
    (μ : C.Hom (C.tensorObj g g) g) : Prop :=
  C.comp (C.braid g g) μ = C.neg μ

/-- The Lie module action identity for `η_a : g ⊗ a ⟶ a` over `(g, η_g)`. -/
def SatisfiesLieAction {C : AddSymMonCat} {g : C.Obj}
    (μ : C.Hom (C.tensorObj g g) g) (a : C.Obj)
    (act : C.Hom (C.tensorObj g a) a) : Prop :=
  C.comp (C.tensorHom μ (C.id a)) act =
    C.add
      (C.comp (C.assocIso g g a) (C.comp (C.tensorHom (C.id g) act) act))
      (C.neg (C.comp (C.tensorHom (C.braid g g) (C.id a))
        (C.comp (C.assocIso g g a) (C.comp (C.tensorHom (C.id g) act) act))))

/-! ### Concrete finite-basis `ℤ`-representations of the 2D non-abelian Lie algebra `b₂` -/

/-- Sum of an `Int`-valued function over a finite list. -/
def sumOver {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

/-- Small finite basis trees closed under tensor products. -/
inductive BasisTree : Type where
  | unit : BasisTree
  | bool : BasisTree
  | prod : BasisTree → BasisTree → BasisTree

/-- Concrete basis index type of a `BasisTree`. -/
def BasisTree.Idx : BasisTree → Type
  | .unit => Unit
  | .bool => Bool
  | .prod a b => a.Idx × b.Idx

/-- Exhaustive duplicate-free list of basis indices of a `BasisTree`. -/
def BasisTree.elems : (t : BasisTree) → List t.Idx
  | .unit => [()]
  | .bool => [false, true]
  | .prod a b => a.elems.flatMap (fun x => b.elems.map (fun y => (x, y)))

/-- A finite-basis `ℤ`-representation of the 2D non-abelian Lie algebra `b₂ = ⟨e₁, e₂ | [e₁, e₂] = e₂⟩`.
Matrix entries `act k i j` represent the coefficient of basis vector `j` in `e_k · i`. -/
structure B2Rep : Type where
  tree : BasisTree
  act1 : tree.Idx → tree.Idx → Int
  act2 : tree.Idx → tree.Idx → Int
  lie_rel : ∀ i j : tree.Idx,
    sumOver tree.elems (fun k => act2 i k * act1 k j) -
      sumOver tree.elems (fun k => act1 i k * act2 k j) = act2 i j

/-- Left-unitor natural transformation `I ⊗ - ⟹ id_C` in any `AddSymMonCat`. -/
def leftUnitorNat (C : AddSymMonCat) : TensorNat C C.unit where
  app := C.leftUnitor
  natural := fun f => C.leftUnitor_nat f

/-- Main theorem for MathOverflow 342027:
1. Unit annihilation, automatic Lie module action, internal Jacobi identity,
   and annihilation by the symmetrized bracket for EVERY tensor derivation `(g, η)`.
2. Every faithful tensor derivation `(g, η)` automatically makes `(g, η_g)` an
   internal Lie algebra in `C`; any two universal tensor derivations are
   uniquely isomorphic via an internal Lie algebra isomorphism intertwining `η₁` and `η₂`.
3. `Der^⊗(C)` is an Ab-valued contravariant functor (closed under zero, addition,
   negation, and precomposition along morphisms `Y ⟶ X`).
4. Concrete non-degenerate positive & negative witnesses in `Rep_ℤ(b₂)`:
   there exists an `AddSymMonCat` `C` with `C.Obj = B2Rep` admitting a
   faithful, non-zero, antisymmetric tensor derivation `(g, η)` (the adjoint
   action of `b₂`), while `leftUnitorNat C` is a natural transformation
   `I ⊗ - ⟹ id_C` that fails to be a tensor derivation. -/
theorem main :
    -- (1) Universal properties of any tensor derivation `(g, η)`
    (∀ (C : AddSymMonCat) (g : C.Obj) (η : TensorDeriv C g),
      η.app C.unit = C.zero ∧
      (∀ a : C.Obj, SatisfiesLieAction (η.app g) a (η.app a)) ∧
      SatisfiesJacobi (η.app g) ∧
      (∀ a : C.Obj,
        C.comp (C.tensorHom (C.add (η.app g) (C.comp (C.braid g g) (η.app g))) (C.id a))
          (η.app a) = C.zero)) ∧
    -- (2) Faithful & universal tensor derivations yield canonical internal Lie algebras
    (∀ (C : AddSymMonCat) (g : C.Obj) (η : TensorDeriv C g),
      IsFaithfulDeriv η →
        SatisfiesAntisym (η.app g) ∧ SatisfiesJacobi (η.app g)) ∧
    (∀ (C : AddSymMonCat) (g₁ g₂ : C.Obj)
        (η₁ : TensorDeriv C g₁) (η₂ : TensorDeriv C g₂),
      IsUniversalDeriv η₁ → IsUniversalDeriv η₂ →
        SatisfiesAntisym (η₁.app g₁) ∧ SatisfiesJacobi (η₁.app g₁) ∧
        SatisfiesAntisym (η₂.app g₂) ∧ SatisfiesJacobi (η₂.app g₂) ∧
        ∃ (u : C.Hom g₁ g₂) (uInv : C.Hom g₂ g₁),
          C.comp u uInv = C.id g₁ ∧
          C.comp uInv u = C.id g₂ ∧
          C.comp (η₁.app g₁) u = C.comp (C.tensorHom u u) (η₂.app g₂) ∧
          (∀ a : C.Obj, C.comp (C.tensorHom u (C.id a)) (η₂.app a) = η₁.app a) ∧
          (∀ v : C.Hom g₁ g₂,
            (∀ a : C.Obj, C.comp (C.tensorHom v (C.id a)) (η₂.app a) = η₁.app a) →
              v = u)) ∧
    -- (3) Contravariant Ab-group structure on `Der^⊗(C)`
    (∀ (C : AddSymMonCat) (X Y : C.Obj) (f : C.Hom Y X) (δ₁ δ₂ : TensorDeriv C X),
      (∃ δ₀ : TensorDeriv C X, ∀ a, δ₀.app a = C.zero) ∧
      (∃ δs : TensorDeriv C X, ∀ a, δs.app a = C.add (δ₁.app a) (δ₂.app a)) ∧
      (∃ δn : TensorDeriv C X, ∀ a, δn.app a = C.neg (δ₁.app a)) ∧
      (∃ δf : TensorDeriv C Y, ∀ a, δf.app a = C.comp (C.tensorHom f (C.id a)) (δ₁.app a))) ∧
    -- (4) Concrete non-degenerate positive & negative witnesses in `Rep_ℤ(b₂)`
    (∃ (C : AddSymMonCat) (_ : C.Obj = B2Rep),
      (∃ (g : C.Obj) (η : TensorDeriv C g),
        IsFaithfulDeriv η ∧
        η.app g ≠ C.zero ∧
        SatisfiesAntisym (η.app g) ∧
        SatisfiesJacobi (η.app g)) ∧
      ¬ IsTensorDerivation (leftUnitorNat C)) := by
  sorry

end OMA.S_mo_342027
