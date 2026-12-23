import Mathlib

/-!
# Monadicity of the composite of an operad and a monad

MathOverflow question 269059:
Let T be a monad on a category C such that the category of T-algebras carries a
biclosed monoidal structure, and let O be a set-theoretic non-symmetric operad.
Is the adjunction between C and the category of O-algebras in T-algebras always
monadic?
-/

namespace OMA.S_mo_269059

open CategoryTheory MonoidalCategory

universe u v w

/-- A set-theoretic non-symmetric (plain) operad, presented via partial
compositions `comp a b n : ops (a + 1 + b) → ops n → ops (a + n + b)`
inserting an `n`-ary operation into slot `a` (with `a` inputs to its left and
`b` inputs to its right). -/
structure NonSymOperad where
  ops : ℕ → Type w
  unit : ops 1
  comp : ∀ (a b n : ℕ), ops (a + 1 + b) → ops n → ops (a + n + b)
  comp_unit_left : ∀ (n : ℕ) (θ : ops n),
    cast (congrArg ops (by omega : 0 + n + 0 = n)) (comp 0 0 n unit θ) = θ
  comp_unit_right : ∀ (a b : ℕ) (θ : ops (a + 1 + b)),
    comp a b 1 θ unit = θ
  comp_seq_assoc : ∀ (a b c d n : ℕ)
      (θ : ops (a + 1 + b)) (ψ : ops (c + 1 + d)) (χ : ops n),
    cast (congrArg ops (by omega : (a + c) + n + (d + b) = a + (c + n + d) + b))
      (comp (a + c) (d + b) n
        (cast (congrArg ops (by omega : a + (c + 1 + d) + b = (a + c) + 1 + (d + b)))
          (comp a b (c + 1 + d) θ ψ))
        χ) =
    comp a b (c + n + d) θ (comp c d n ψ χ)
  comp_par_assoc : ∀ (a b c n₁ n₂ : ℕ)
      (θ : ops (a + 1 + b + 1 + c)) (ψ₁ : ops n₁) (ψ₂ : ops n₂),
    cast (congrArg ops (by omega : (a + n₁ + b) + n₂ + c = a + n₁ + (b + n₂ + c)))
      (comp (a + n₁ + b) c n₂
        (cast (congrArg ops (by omega : a + n₁ + (b + 1 + c) = (a + n₁ + b) + 1 + c))
          (comp a (b + 1 + c) n₁
            (cast (congrArg ops (by omega : a + 1 + b + 1 + c = a + 1 + (b + 1 + c))) θ)
            ψ₁))
        ψ₂) =
    comp a (b + n₂ + c) n₁
      (cast (congrArg ops (by omega : (a + 1 + b) + n₂ + c = a + 1 + (b + n₂ + c)))
        (comp (a + 1 + b) c n₂ θ ψ₂))
      ψ₁

/-- Left-associated `n`-fold tensor power of an object in a monoidal category. -/
def tensorPow {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] (X : V) : ℕ → V
  | 0 => 𝟙_ V
  | n + 1 => tensorPow X n ⊗ X

/-- Functorial action of `tensorPow` on morphisms. -/
def tensorPowMap {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V]
    {X Y : V} (f : X ⟶ Y) : ∀ n : ℕ, tensorPow X n ⟶ tensorPow Y n
  | 0 => 𝟙 (𝟙_ V)
  | n + 1 => tensorPowMap f n ⊗ₘ f

/-- Canonical isomorphism `tensorPow X 1 ≅ X`. -/
def tensorPowOneIso {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] (X : V) :
    tensorPow X 1 ≅ X :=
  λ_ X

/-- Canonical isomorphism `tensorPow X p ⊗ tensorPow X q ≅ tensorPow X (p + q)`. -/
def tensorPowAddIso {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] (X : V) :
    ∀ (p q : ℕ), tensorPow X p ⊗ tensorPow X q ≅ tensorPow X (p + q)
  | p, 0 => ρ_ (tensorPow X p)
  | p, q + 1 =>
    (α_ (tensorPow X p) (tensorPow X q) X).symm ≪≫
      whiskerRightIso (tensorPowAddIso X p q) X

/-- Insertion of an `n`-ary morphism `g : tensorPow X n ⟶ X` at slot `a` among
`a + n + b` tensor factors. -/
def tensorPowInsert {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V]
    (X : V) (a b n : ℕ) (g : tensorPow X n ⟶ X) :
    tensorPow X (a + n + b) ⟶ tensorPow X (a + 1 + b) :=
  (tensorPowAddIso X (a + n) b).inv ≫
    (((tensorPowAddIso X a n).inv ≫
      (𝟙 (tensorPow X a) ⊗ₘ (g ≫ (tensorPowOneIso X).inv)) ≫
      (tensorPowAddIso X a 1).hom) ▷ tensorPow X b) ≫
    (tensorPowAddIso X (a + 1) b).hom

/-- An algebra over a non-symmetric operad `O` in a monoidal category `V`. -/
structure OperadAlgebra (O : NonSymOperad.{w}) (V : Type u)
    [Category.{v} V] [MonoidalCategory.{v} V] where
  X : V
  action : ∀ n : ℕ, O.ops n → (tensorPow X n ⟶ X)
  map_unit : action 1 O.unit = (tensorPowOneIso X).hom
  map_comp : ∀ (a b n : ℕ) (θ : O.ops (a + 1 + b)) (ψ : O.ops n),
    action (a + n + b) (O.comp a b n θ ψ) =
      tensorPowInsert X a b n (action n ψ) ≫ action (a + 1 + b) θ

/-- A morphism of `O`-algebras in `V`. -/
structure OperadAlgebraHom {O : NonSymOperad.{w}} {V : Type u}
    [Category.{v} V] [MonoidalCategory.{v} V]
    (A B : OperadAlgebra O V) where
  f : A.X ⟶ B.X
  comm : ∀ (n : ℕ) (θ : O.ops n), tensorPowMap f n ≫ B.action n θ = A.action n θ ≫ f

instance {O : NonSymOperad.{w}} {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] :
    Category.{v} (OperadAlgebra O V) where
  Hom A B := OperadAlgebraHom A B
  id A :=
    { f := 𝟙 A.X
      comm := fun n θ => by
        have h : ∀ k : ℕ, tensorPowMap (𝟙 A.X) k = 𝟙 (tensorPow A.X k) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            change tensorPowMap (𝟙 A.X) k ⊗ₘ 𝟙 A.X = 𝟙 (tensorPow A.X k ⊗ A.X)
            rw [ih, MonoidalCategory.id_tensorHom_id]
        rw [h n, Category.id_comp, Category.comp_id] }
  comp {A B C} g h :=
    { f := g.f ≫ h.f
      comm := fun n θ => by
        have hc : ∀ k : ℕ, tensorPowMap (g.f ≫ h.f) k =
            tensorPowMap g.f k ≫ tensorPowMap h.f k := by
          intro k
          induction k with
          | zero =>
            change 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)
            rw [Category.id_comp]
          | succ k ih =>
            change tensorPowMap (g.f ≫ h.f) k ⊗ₘ (g.f ≫ h.f) =
              (tensorPowMap g.f k ⊗ₘ g.f) ≫ (tensorPowMap h.f k ⊗ₘ h.f)
            rw [ih, MonoidalCategory.tensorHom_comp_tensorHom]
        rw [hc n, Category.assoc, h.comm n θ, ← Category.assoc, g.comm n θ, Category.assoc] }
  id_comp {A B} g := by
    cases g
    simp
  comp_id {A B} g := by
    cases g
    simp
  assoc {A B C D} f g h := by
    cases f; cases g; cases h
    simp [Category.assoc]

/-- The forgetful functor from `O`-algebras in `V` to `V`. -/
def OperadAlgebra.forget (O : NonSymOperad.{w}) (V : Type u)
    [Category.{v} V] [MonoidalCategory.{v} V] : OperadAlgebra O V ⥤ V where
  obj A := A.X
  map g := g.f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- MathOverflow 269059: If `T` is a monad on `C` whose category of algebras
`T.Algebra` carries a biclosed monoidal structure (both `tensorLeft X` and
`tensorRight X` are left adjoints for every `X`), and `O` is a set-theoretic
non-symmetric operad, then any adjunction between `C` and the category of
`O`-algebras in `T.Algebra` whose right adjoint is the composite forgetful
functor is monadic. -/
theorem main :
    ∀ {C : Type u} [Category.{v} C]
      (T : CategoryTheory.Monad C)
      [MonoidalCategory.{v} T.Algebra]
      [∀ X : T.Algebra, (MonoidalCategory.tensorLeft X).IsLeftAdjoint]
      [∀ X : T.Algebra, (MonoidalCategory.tensorRight X).IsLeftAdjoint]
      (O : NonSymOperad.{w})
      {F : C ⥤ OperadAlgebra O T.Algebra}
      (adj : F ⊣ (OperadAlgebra.forget O T.Algebra ⋙ T.forget)),
      (CategoryTheory.Monad.comparison adj).IsEquivalence := by
  sorry

end OMA.S_mo_269059
