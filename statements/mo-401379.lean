import Mathlib.Logic.Equiv.Defs

/-!
# Frobenius Law in a Monoidal Category (MathOverflow 401379)

Formalizes the coherence, strictification, and lax-monoidal obstruction for the
Frobenius law in a monoidal category:
1. Every small monoidal category `C` admits a strictification: a strict monoidal
   category `S` together with a strong monoidal equivalence `E : S ≃⊗ C`.
2. Any strong monoidal equivalence preserves and reflects the associator-inserted
   Frobenius law, so the Frobenius law in a general (non-strict) monoidal category
   is equivalent to the strict Frobenius law in its strictification.
3. Non-degenerate witness: there exists a genuinely non-strict monoidal category `C`
   (relations with Cartesian product, as in categorical quantum mechanics) carrying
   a non-trivial Frobenius algebra satisfying the associator-inserted Frobenius law.
4. Lax/skew monoidal obstruction: in a left skew (lax) monoidal category, the right
   Frobenius law is well-defined without an inverse associator, whereas there exists
   a left skew monoidal category with a monoid-and-comonoid object `A` whose
   associator `α_{A,A,A}` is not invertible, obstructing the standard left Frobenius
   law `(μ ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ δ) = δ ∘ μ`.
-/

namespace OMA.S_mo_401379

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Transport a morphism along equalities of its domain and codomain. -/
def castHom {C : SmallCat} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- An isomorphism in a small category. -/
structure Iso {C : SmallCat} (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv_id : C.comp hom inv = C.id X
  inv_hom_id : C.comp inv hom = C.id Y

/-- Predicate asserting that a morphism is an isomorphism. -/
def IsIso {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors (in diagrammatic order). -/
def compFunctor {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- The identity functor on a small category. -/
def idFunctor (C : SmallCat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A natural isomorphism between two functors. -/
structure NatIso {C D : SmallCat} (F G : Functor C D) where
  app : ∀ X : C.Obj, Iso (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y).hom = D.comp (app X).hom (G.map f)

/-- A small monoidal category with invertible associator and unitors. -/
structure MonoidalCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  unit : Obj
  assoc : ∀ X Y Z : Obj, Iso (C := toSmallCat) (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorHom (tensorHom f g) h) (assoc Y₁ Y₂ Y₃).hom =
    comp (assoc X₁ X₂ X₃).hom (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Iso (C := toSmallCat) (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id unit) f) (leftUnitor Y).hom = comp (leftUnitor X).hom f
  rightUnitor : ∀ X : Obj, Iso (C := toSmallCat) (tensorObj X unit) X
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom f (id unit)) (rightUnitor Y).hom = comp (rightUnitor X).hom f
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assoc W X Y).hom (id Z))
      (comp (assoc W (tensorObj X Y) Z).hom (tensorHom (id W) (assoc X Y Z).hom)) =
    comp (assoc (tensorObj W X) Y Z).hom (assoc W X (tensorObj Y Z)).hom
  triangle : ∀ X Y : Obj,
    comp (assoc X unit Y).hom (tensorHom (id X) (leftUnitor Y).hom) =
    tensorHom (rightUnitor X).hom (id Y)

/-- A strict small monoidal category: tensor product is strictly associative and unital. -/
structure StrictMonoidalCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  unit : Obj
  tensorObj_assoc : ∀ X Y Z : Obj, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  tensorObj_unit_left : ∀ X : Obj, tensorObj unit X = X
  tensorObj_unit_right : ∀ X : Obj, tensorObj X unit = X
  tensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    castHom (C := toSmallCat) (tensorObj_assoc X₁ X₂ X₃) (tensorObj_assoc Y₁ Y₂ Y₃) (tensorHom (tensorHom f g) h) =
    tensorHom f (tensorHom g h)
  tensorHom_unit_left : ∀ {X Y : Obj} (f : Hom X Y),
    castHom (C := toSmallCat) (tensorObj_unit_left X) (tensorObj_unit_left Y) (tensorHom (id unit) f) = f
  tensorHom_unit_right : ∀ {X Y : Obj} (f : Hom X Y),
    castHom (C := toSmallCat) (tensorObj_unit_right X) (tensorObj_unit_right Y) (tensorHom f (id unit)) = f

/-- View a strict monoidal category as a monoidal category with identity-cast associator and unitors. -/
def StrictMonoidalCat.toMonoidalCat (S : StrictMonoidalCat) : MonoidalCat where
  toSmallCat := S.toSmallCat
  tensorObj := S.tensorObj
  tensorHom := S.tensorHom
  tensor_id := S.tensor_id
  tensor_comp := S.tensor_comp
  unit := S.unit
  assoc := fun X Y Z => {
    hom := castHom (C := S.toSmallCat) rfl (S.tensorObj_assoc X Y Z) (S.id _)
    inv := castHom (C := S.toSmallCat) (S.tensorObj_assoc X Y Z) rfl (S.id _)
    hom_inv_id := by
      have hgen : ∀ {A B : S.Obj} (h : A = B),
          S.comp (castHom (C := S.toSmallCat) rfl h (S.id A)) (castHom (C := S.toSmallCat) h rfl (S.id A)) = S.id A := by
        intro A B h; subst h; exact S.id_comp (S.id A)
      exact hgen (S.tensorObj_assoc X Y Z)
    inv_hom_id := by
      have hgen : ∀ {A B : S.Obj} (h : A = B),
          S.comp (castHom (C := S.toSmallCat) h rfl (S.id A)) (castHom (C := S.toSmallCat) rfl h (S.id A)) = S.id B := by
        intro A B h; subst h; exact S.id_comp (S.id A)
      exact hgen (S.tensorObj_assoc X Y Z)
  }
  assoc_nat := fun {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h => by
    have hgen : ∀ {A A' B B' : S.Obj} (hA : A = A') (hB : B = B')
        (u : S.Hom A B) (v : S.Hom A' B'),
        castHom (C := S.toSmallCat) hA hB u = v →
        S.comp u (castHom (C := S.toSmallCat) rfl hB (S.id B)) =
        S.comp (castHom (C := S.toSmallCat) rfl hA (S.id A)) v := by
      intro A A' B B' hA hB u v huv; subst hA; subst hB; subst huv; dsimp only [castHom]; rw [S.comp_id, S.id_comp]
    exact hgen (S.tensorObj_assoc X₁ X₂ X₃) (S.tensorObj_assoc Y₁ Y₂ Y₃) _ _ (S.tensorHom_assoc f g h)
  leftUnitor := fun X => {
    hom := castHom (C := S.toSmallCat) rfl (S.tensorObj_unit_left X) (S.id _)
    inv := castHom (C := S.toSmallCat) (S.tensorObj_unit_left X) rfl (S.id _)
    hom_inv_id := by
      have hgen : ∀ {A B : S.Obj} (h : A = B),
          S.comp (castHom (C := S.toSmallCat) rfl h (S.id A)) (castHom (C := S.toSmallCat) h rfl (S.id A)) = S.id A := by
        intro A B h; subst h; exact S.id_comp (S.id A)
      exact hgen (S.tensorObj_unit_left X)
    inv_hom_id := by
      have hgen : ∀ {A B : S.Obj} (h : A = B),
          S.comp (castHom (C := S.toSmallCat) h rfl (S.id A)) (castHom (C := S.toSmallCat) rfl h (S.id A)) = S.id B := by
        intro A B h; subst h; exact S.id_comp (S.id A)
      exact hgen (S.tensorObj_unit_left X)
  }
  leftUnitor_nat := fun {X Y} f => by
    have hgen : ∀ {A A' B B' : S.Obj} (hA : A = A') (hB : B = B')
        (u : S.Hom A B) (v : S.Hom A' B'),
        castHom (C := S.toSmallCat) hA hB u = v →
        S.comp u (castHom (C := S.toSmallCat) rfl hB (S.id B)) =
        S.comp (castHom (C := S.toSmallCat) rfl hA (S.id A)) v := by
      intro A A' B B' hA hB u v huv; subst hA; subst hB; subst huv; dsimp only [castHom]; rw [S.comp_id, S.id_comp]
    exact hgen (S.tensorObj_unit_left X) (S.tensorObj_unit_left Y) _ _ (S.tensorHom_unit_left f)
  rightUnitor := fun X => {
    hom := castHom (C := S.toSmallCat) rfl (S.tensorObj_unit_right X) (S.id _)
    inv := castHom (C := S.toSmallCat) (S.tensorObj_unit_right X) rfl (S.id _)
    hom_inv_id := by
      have hgen : ∀ {A B : S.Obj} (h : A = B),
          S.comp (castHom (C := S.toSmallCat) rfl h (S.id A)) (castHom (C := S.toSmallCat) h rfl (S.id A)) = S.id A := by
        intro A B h; subst h; exact S.id_comp (S.id A)
      exact hgen (S.tensorObj_unit_right X)
    inv_hom_id := by
      have hgen : ∀ {A B : S.Obj} (h : A = B),
          S.comp (castHom (C := S.toSmallCat) h rfl (S.id A)) (castHom (C := S.toSmallCat) rfl h (S.id A)) = S.id B := by
        intro A B h; subst h; exact S.id_comp (S.id A)
      exact hgen (S.tensorObj_unit_right X)
  }
  rightUnitor_nat := fun {X Y} f => by
    have hgen : ∀ {A A' B B' : S.Obj} (hA : A = A') (hB : B = B')
        (u : S.Hom A B) (v : S.Hom A' B'),
        castHom (C := S.toSmallCat) hA hB u = v →
        S.comp u (castHom (C := S.toSmallCat) rfl hB (S.id B)) =
        S.comp (castHom (C := S.toSmallCat) rfl hA (S.id A)) v := by
      intro A A' B B' hA hB u v huv; subst hA; subst hB; subst huv; dsimp only [castHom]; rw [S.comp_id, S.id_comp]
    exact hgen (S.tensorObj_unit_right X) (S.tensorObj_unit_right Y) _ _ (S.tensorHom_unit_right f)
  pentagon := fun W X Y Z => by
    have htidL : ∀ {A B : S.Obj} (h : A = B),
        S.tensorHom (castHom (C := S.toSmallCat) rfl h (S.id A)) (S.id Z) =
        castHom (C := S.toSmallCat) rfl (congrArg (fun T => S.tensorObj T Z) h) (S.id (S.tensorObj A Z)) := by
      intro A B h; subst h; exact S.tensor_id A Z
    have htidR : ∀ {A B : S.Obj} (h : A = B),
        S.tensorHom (S.id W) (castHom (C := S.toSmallCat) rfl h (S.id A)) =
        castHom (C := S.toSmallCat) rfl (congrArg (S.tensorObj W) h) (S.id (S.tensorObj W A)) := by
      intro A B h; subst h; exact S.tensor_id W A
    have hcc : ∀ {A B C : S.Obj} (h1 : A = B) (h2 : B = C),
        S.comp (castHom (C := S.toSmallCat) rfl h1 (S.id A)) (castHom (C := S.toSmallCat) rfl h2 (S.id B)) =
        castHom (C := S.toSmallCat) rfl (h1.trans h2) (S.id A) := by
      intro A B C h1 h2; subst h1; subst h2; exact S.id_comp _
    rw [htidL (S.tensorObj_assoc W X Y), htidR (S.tensorObj_assoc X Y Z), hcc, hcc, hcc]
  triangle := fun X Y => by
    have htidL : ∀ {A B : S.Obj} (h : A = B),
        S.tensorHom (castHom (C := S.toSmallCat) rfl h (S.id A)) (S.id Y) =
        castHom (C := S.toSmallCat) rfl (congrArg (fun T => S.tensorObj T Y) h) (S.id (S.tensorObj A Y)) := by
      intro A B h; subst h; exact S.tensor_id A Y
    have htidR : ∀ {A B : S.Obj} (h : A = B),
        S.tensorHom (S.id X) (castHom (C := S.toSmallCat) rfl h (S.id A)) =
        castHom (C := S.toSmallCat) rfl (congrArg (S.tensorObj X) h) (S.id (S.tensorObj X A)) := by
      intro A B h; subst h; exact S.tensor_id X A
    have hcc : ∀ {A B C : S.Obj} (h1 : A = B) (h2 : B = C),
        S.comp (castHom (C := S.toSmallCat) rfl h1 (S.id A)) (castHom (C := S.toSmallCat) rfl h2 (S.id B)) =
        castHom (C := S.toSmallCat) rfl (h1.trans h2) (S.id A) := by
      intro A B C h1 h2; subst h1; subst h2; exact S.id_comp _
    rw [htidR (S.tensorObj_unit_left Y), htidL (S.tensorObj_unit_right X), hcc]

/-- A strong monoidal functor between monoidal categories. -/
structure StrongMonoidalFunctor (C D : MonoidalCat) extends Functor C.toSmallCat D.toSmallCat where
  eps : Iso (C := D.toSmallCat) D.unit (obj C.unit)
  mu : ∀ X Y : C.Obj, Iso (C := D.toSmallCat) (D.tensorObj (obj X) (obj Y)) (obj (C.tensorObj X Y))
  mu_nat : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
    D.comp (D.tensorHom (map f) (map g)) (mu Y₁ Y₂).hom =
    D.comp (mu X₁ X₂).hom (map (C.tensorHom f g))
  assoc_coh : ∀ X Y Z : C.Obj,
    D.comp (D.tensorHom (mu X Y).hom (D.id (obj Z)))
      (D.comp (mu (C.tensorObj X Y) Z).hom (map (C.assoc X Y Z).hom)) =
    D.comp (D.assoc (obj X) (obj Y) (obj Z)).hom
      (D.comp (D.tensorHom (D.id (obj X)) (mu Y Z).hom) (mu X (C.tensorObj Y Z)).hom)
  leftUnitor_coh : ∀ X : C.Obj,
    D.comp (D.tensorHom eps.hom (D.id (obj X)))
      (D.comp (mu C.unit X).hom (map (C.leftUnitor X).hom)) =
    (D.leftUnitor (obj X)).hom
  rightUnitor_coh : ∀ X : C.Obj,
    D.comp (D.tensorHom (D.id (obj X)) eps.hom)
      (D.comp (mu X C.unit).hom (map (C.rightUnitor X).hom)) =
    (D.rightUnitor (obj X)).hom

/-- A strong monoidal equivalence between monoidal categories. -/
structure StrongMonoidalEquiv (C D : MonoidalCat) where
  toFun : StrongMonoidalFunctor C D
  invFun : StrongMonoidalFunctor D C
  unitIso : NatIso (idFunctor C.toSmallCat) (compFunctor toFun.toFunctor invFun.toFunctor)
  counitIso : NatIso (compFunctor invFun.toFunctor toFun.toFunctor) (idFunctor D.toSmallCat)

/-- A monoid-and-comonoid (bimagmatic unital-counital) object in a monoidal category. -/
structure MonComonObj (C : MonoidalCat) where
  carrier : C.Obj
  mul : C.Hom (C.tensorObj carrier carrier) carrier
  one : C.Hom C.unit carrier
  mul_assoc :
    C.comp (C.tensorHom mul (C.id carrier)) mul =
    C.comp (C.assoc carrier carrier carrier).hom (C.comp (C.tensorHom (C.id carrier) mul) mul)
  one_mul :
    C.comp (C.tensorHom one (C.id carrier)) mul = (C.leftUnitor carrier).hom
  mul_one :
    C.comp (C.tensorHom (C.id carrier) one) mul = (C.rightUnitor carrier).hom
  comul : C.Hom carrier (C.tensorObj carrier carrier)
  counit : C.Hom carrier C.unit
  comul_coassoc :
    C.comp comul (C.comp (C.tensorHom comul (C.id carrier)) (C.assoc carrier carrier carrier).hom) =
    C.comp comul (C.tensorHom (C.id carrier) comul)
  counit_comul :
    C.comp comul (C.comp (C.tensorHom counit (C.id carrier)) (C.leftUnitor carrier).hom) = C.id carrier
  comul_counit :
    C.comp comul (C.comp (C.tensorHom (C.id carrier) counit) (C.rightUnitor carrier).hom) = C.id carrier

/-- The associator-inserted Frobenius law in a general monoidal category:
    `(μ ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ δ) = δ ∘ μ = (1 ⊗ μ) ∘ α ∘ (δ ⊗ 1)` (written in diagrammatic order). -/
def SatisfiesFrobeniusLaw {C : MonoidalCat} (A : MonComonObj C) : Prop :=
  C.comp (C.tensorHom (C.id A.carrier) A.comul)
    (C.comp (C.assoc A.carrier A.carrier A.carrier).inv (C.tensorHom A.mul (C.id A.carrier))) =
    C.comp A.mul A.comul ∧
  C.comp (C.tensorHom A.comul (C.id A.carrier))
    (C.comp (C.assoc A.carrier A.carrier A.carrier).hom (C.tensorHom (C.id A.carrier) A.mul)) =
    C.comp A.mul A.comul

/-- The strict Frobenius law in a strict monoidal category (using only `castHom` of `tensorObj_assoc`). -/
def SatisfiesStrictFrobeniusLaw {S : StrictMonoidalCat} (A : MonComonObj S.toMonoidalCat) : Prop :=
  S.comp (S.tensorHom (S.id A.carrier) A.comul)
    (castHom (C := S.toSmallCat) (S.tensorObj_assoc A.carrier A.carrier A.carrier) rfl
      (S.tensorHom A.mul (S.id A.carrier))) =
    S.comp A.mul A.comul ∧
  S.comp (S.tensorHom A.comul (S.id A.carrier))
    (castHom (C := S.toSmallCat) (S.tensorObj_assoc A.carrier A.carrier A.carrier).symm rfl
      (S.tensorHom (S.id A.carrier) A.mul)) =
    S.comp A.mul A.comul

/-- Transport of a monoid-and-comonoid object along a strong monoidal functor. -/
def mapMonComon {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (A : MonComonObj C) :
    MonComonObj D where
  carrier := F.obj A.carrier
  mul := D.comp (F.mu A.carrier A.carrier).hom (F.map A.mul)
  one := D.comp F.eps.hom (F.map A.one)
  mul_assoc := by
    have h1 := congrArg F.map A.mul_assoc
    rw [F.map_comp, F.map_comp, F.map_comp] at h1
    have hnatL := F.mu_nat A.mul (C.id A.carrier)
    rw [F.map_id] at hnatL
    have hnatR := F.mu_nat (C.id A.carrier) A.mul
    rw [F.map_id] at hnatR
    have hcoh := F.assoc_coh A.carrier A.carrier A.carrier
    have htL : D.tensorHom (D.comp (F.mu A.carrier A.carrier).hom (F.map A.mul)) (D.id (F.obj A.carrier)) =
        D.comp (D.tensorHom (F.mu A.carrier A.carrier).hom (D.id (F.obj A.carrier)))
          (D.tensorHom (F.map A.mul) (D.id (F.obj A.carrier))) := by
      rw [← D.tensor_comp, D.id_comp]
    have htR : D.tensorHom (D.id (F.obj A.carrier)) (D.comp (F.mu A.carrier A.carrier).hom (F.map A.mul)) =
        D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).hom)
          (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.mul)) := by
      rw [← D.tensor_comp, D.id_comp]
    rw [htL, D.comp_assoc, ← D.comp_assoc (D.tensorHom (F.map A.mul) (D.id _)),
      hnatL, D.comp_assoc, h1,
      ← D.comp_assoc (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).hom,
      ← D.comp_assoc (D.tensorHom (F.mu A.carrier A.carrier).hom (D.id (F.obj A.carrier))),
      hcoh, D.comp_assoc, D.comp_assoc]
    congr 1
    rw [htR, D.comp_assoc]
    congr 1
    rw [← D.comp_assoc (D.tensorHom (D.id _) (F.map A.mul)), hnatR, D.comp_assoc]
  one_mul := by
    have h1 := congrArg F.map A.one_mul
    rw [F.map_comp] at h1
    have hnat := F.mu_nat A.one (C.id A.carrier)
    rw [F.map_id] at hnat
    have ht : D.tensorHom (D.comp F.eps.hom (F.map A.one)) (D.id (F.obj A.carrier)) =
        D.comp (D.tensorHom F.eps.hom (D.id (F.obj A.carrier)))
          (D.tensorHom (F.map A.one) (D.id (F.obj A.carrier))) := by
      rw [← D.tensor_comp, D.id_comp]
    rw [ht, D.comp_assoc, ← D.comp_assoc (D.tensorHom (F.map A.one) _),
      hnat, D.comp_assoc, h1]
    exact F.leftUnitor_coh A.carrier
  mul_one := by
    have h1 := congrArg F.map A.mul_one
    rw [F.map_comp] at h1
    have hnat := F.mu_nat (C.id A.carrier) A.one
    rw [F.map_id] at hnat
    have ht : D.tensorHom (D.id (F.obj A.carrier)) (D.comp F.eps.hom (F.map A.one)) =
        D.comp (D.tensorHom (D.id (F.obj A.carrier)) F.eps.hom)
          (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.one)) := by
      rw [← D.tensor_comp, D.id_comp]
    rw [ht, D.comp_assoc, ← D.comp_assoc (D.tensorHom _ (F.map A.one)),
      hnat, D.comp_assoc, h1]
    exact F.rightUnitor_coh A.carrier
  comul := D.comp (F.map A.comul) (F.mu A.carrier A.carrier).inv
  counit := D.comp (F.map A.counit) F.eps.inv
  comul_coassoc := by
    have h1 := congrArg F.map A.comul_coassoc
    rw [F.map_comp, F.map_comp, F.map_comp] at h1
    have hnatL := F.mu_nat A.comul (C.id A.carrier)
    rw [F.map_id] at hnatL
    have hnatR := F.mu_nat (C.id A.carrier) A.comul
    rw [F.map_id] at hnatR
    have hcoh := F.assoc_coh A.carrier A.carrier A.carrier
    have hL : D.comp (F.mu A.carrier A.carrier).inv
        (D.comp (D.tensorHom (D.comp (F.map A.comul) (F.mu A.carrier A.carrier).inv) (D.id (F.obj A.carrier)))
          (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom) =
        D.comp (F.map (C.tensorHom A.comul (C.id A.carrier)))
          (D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).hom)
            (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
              (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv))) := by
      -- Multiply on the left by mu and on the right by (1 ⊗ mu) ∘ mu
      have hmid : D.comp (D.tensorHom (F.map A.comul) (D.id (F.obj A.carrier)))
          (D.comp (D.tensorHom (F.mu A.carrier A.carrier).inv (D.id (F.obj A.carrier)))
            (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom
              (D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).hom)
                (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom))) =
          D.comp (F.mu A.carrier A.carrier).hom
            (D.comp (F.map (C.tensorHom A.comul (C.id A.carrier)))
              (F.map (C.assoc A.carrier A.carrier A.carrier).hom)) := by
        rw [← hcoh, ← D.comp_assoc (D.tensorHom (F.mu _ _).inv _),
          ← D.tensor_comp, (F.mu _ _).inv_hom_id, D.id_comp, D.tensor_id, D.id_comp,
          ← D.comp_assoc, hnatL, D.comp_assoc]
      have hmid2 := congrArg (fun t => D.comp (F.mu A.carrier A.carrier).inv
        (D.comp t (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
          (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)))) hmid
      simp only [D.comp_assoc] at hmid2
      rw [← D.comp_assoc (F.mu A.carrier A.carrier).inv (F.mu A.carrier A.carrier).hom,
        (F.mu A.carrier A.carrier).inv_hom_id, D.id_comp] at hmid2
      have hcancel : D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).hom)
          (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom
            (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
              (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv))) =
          D.id _ := by
        rw [← D.comp_assoc (F.mu _ _).hom, (F.mu _ _).hom_inv_id, D.id_comp,
          ← D.tensor_comp, D.id_comp, (F.mu _ _).hom_inv_id, D.tensor_id]
      rw [hcancel, D.comp_id] at hmid2
      have htL : D.tensorHom (D.comp (F.map A.comul) (F.mu A.carrier A.carrier).inv) (D.id (F.obj A.carrier)) =
          D.comp (D.tensorHom (F.map A.comul) (D.id (F.obj A.carrier)))
            (D.tensorHom (F.mu A.carrier A.carrier).inv (D.id (F.obj A.carrier))) := by
        rw [← D.tensor_comp, D.id_comp]
      rw [htL]
      simp only [D.comp_assoc]
      exact hmid2
    have hR : D.comp (F.mu A.carrier A.carrier).inv
        (D.tensorHom (D.id (F.obj A.carrier)) (D.comp (F.map A.comul) (F.mu A.carrier A.carrier).inv)) =
        D.comp (F.map (C.tensorHom (C.id A.carrier) A.comul))
          (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
            (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)) := by
      have hstep := congrArg (fun t => D.comp (F.mu A.carrier A.carrier).inv
        (D.comp t (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
          (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)))) hnatR
      simp only [D.comp_assoc] at hstep
      rw [← D.comp_assoc (F.mu A.carrier A.carrier).inv (F.mu A.carrier A.carrier).hom,
        (F.mu A.carrier A.carrier).inv_hom_id, D.id_comp,
        ← D.comp_assoc (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom,
        (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom_inv_id, D.id_comp] at hstep
      have htR : D.tensorHom (D.id (F.obj A.carrier)) (D.comp (F.map A.comul) (F.mu A.carrier A.carrier).inv) =
          D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.comul))
            (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv) := by
        rw [← D.tensor_comp, D.id_comp]
      rw [htR]
      exact hstep
    rw [D.comp_assoc, hL, D.comp_assoc, hR]
    have hL2 : D.comp (F.map A.comul) (D.comp (F.map (C.tensorHom A.comul (C.id A.carrier)))
        (D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).hom)
          (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
            (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)))) =
      D.comp (D.comp (F.map A.comul) (D.comp (F.map (C.tensorHom A.comul (C.id A.carrier)))
          (F.map (C.assoc A.carrier A.carrier A.carrier).hom)))
        (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).inv
          (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)) := by
      simp only [D.comp_assoc]
    rw [hL2, h1]
    simp only [D.comp_assoc]
  counit_comul := by
    have h1 := congrArg F.map A.counit_comul
    rw [F.map_comp, F.map_comp, F.map_id] at h1
    have hnat := F.mu_nat A.counit (C.id A.carrier)
    rw [F.map_id] at hnat
    have hcoh := F.leftUnitor_coh A.carrier
    have hstep : D.comp (F.mu A.carrier A.carrier).inv
        (D.comp (D.tensorHom (D.comp (F.map A.counit) F.eps.inv) (D.id (F.obj A.carrier)))
          (D.leftUnitor (F.obj A.carrier)).hom) =
        D.comp (F.map (C.tensorHom A.counit (C.id A.carrier))) (F.map (C.leftUnitor A.carrier).hom) := by
      have ht : D.tensorHom (D.comp (F.map A.counit) F.eps.inv) (D.id (F.obj A.carrier)) =
          D.comp (D.tensorHom (F.map A.counit) (D.id (F.obj A.carrier)))
            (D.tensorHom F.eps.inv (D.id (F.obj A.carrier))) := by
        rw [← D.tensor_comp, D.id_comp]
      rw [← hcoh, ht, D.comp_assoc,
        ← D.comp_assoc (D.tensorHom F.eps.inv _), ← D.tensor_comp,
        F.eps.inv_hom_id, D.id_comp, D.tensor_id, D.id_comp,
        ← D.comp_assoc (D.tensorHom (F.map A.counit) _), hnat,
        ← D.comp_assoc (F.mu _ _).inv, ← D.comp_assoc (F.mu _ _).inv,
        (F.mu _ _).inv_hom_id, D.id_comp]
    rw [D.comp_assoc, hstep, h1]
  comul_counit := by
    have h1 := congrArg F.map A.comul_counit
    rw [F.map_comp, F.map_comp, F.map_id] at h1
    have hnat := F.mu_nat (C.id A.carrier) A.counit
    rw [F.map_id] at hnat
    have hcoh := F.rightUnitor_coh A.carrier
    have hstep : D.comp (F.mu A.carrier A.carrier).inv
        (D.comp (D.tensorHom (D.id (F.obj A.carrier)) (D.comp (F.map A.counit) F.eps.inv))
          (D.rightUnitor (F.obj A.carrier)).hom) =
        D.comp (F.map (C.tensorHom (C.id A.carrier) A.counit)) (F.map (C.rightUnitor A.carrier).hom) := by
      have ht : D.tensorHom (D.id (F.obj A.carrier)) (D.comp (F.map A.counit) F.eps.inv) =
          D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.map A.counit))
            (D.tensorHom (D.id (F.obj A.carrier)) F.eps.inv) := by
        rw [← D.tensor_comp, D.id_comp]
      rw [← hcoh, ht, D.comp_assoc,
        ← D.comp_assoc (D.tensorHom _ F.eps.inv), ← D.tensor_comp,
        F.eps.inv_hom_id, D.id_comp, D.tensor_id, D.id_comp,
        ← D.comp_assoc (D.tensorHom _ (F.map A.counit)), hnat,
        ← D.comp_assoc (F.mu _ _).inv, ← D.comp_assoc (F.mu _ _).inv,
        (F.mu _ _).inv_hom_id, D.id_comp]
    rw [D.comp_assoc, hstep, h1]

/-- A left skew (lax) monoidal category: natural associator and unitors satisfying
    Mac Lane's pentagon and skew unit laws, without requiring invertibility. -/
structure LaxMonoidalCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  unit : Obj
  assoc : ∀ X Y Z : Obj, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorHom (tensorHom f g) h) (assoc Y₁ Y₂ Y₃) =
    comp (assoc X₁ X₂ X₃) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Hom (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id unit) f) (leftUnitor Y) = comp (leftUnitor X) f
  rightUnitor : ∀ X : Obj, Hom X (tensorObj X unit)
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp f (rightUnitor Y) = comp (rightUnitor X) (tensorHom f (id unit))
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assoc W X Y) (id Z))
      (comp (assoc W (tensorObj X Y) Z) (tensorHom (id W) (assoc X Y Z))) =
    comp (assoc (tensorObj W X) Y Z) (assoc W X (tensorObj Y Z))
  unit_left_assoc : ∀ X Y : Obj,
    comp (assoc unit X Y) (leftUnitor (tensorObj X Y)) = tensorHom (leftUnitor X) (id Y)
  unit_mid_assoc : ∀ X Y : Obj,
    comp (tensorHom (rightUnitor X) (id Y))
      (comp (assoc X unit Y) (tensorHom (id X) (leftUnitor Y))) = id (tensorObj X Y)
  unit_right_assoc : ∀ X Y : Obj,
    comp (rightUnitor (tensorObj X Y)) (assoc X Y unit) = tensorHom (id X) (rightUnitor Y)
  unit_coh : comp (rightUnitor unit) (leftUnitor unit) = id unit

/-- A monoid-and-comonoid object in a left skew (lax) monoidal category. -/
structure LaxMonComonObj (L : LaxMonoidalCat) where
  carrier : L.Obj
  mul : L.Hom (L.tensorObj carrier carrier) carrier
  one : L.Hom L.unit carrier
  mul_assoc :
    L.comp (L.tensorHom mul (L.id carrier)) mul =
    L.comp (L.assoc carrier carrier carrier) (L.comp (L.tensorHom (L.id carrier) mul) mul)
  one_mul :
    L.comp (L.tensorHom one (L.id carrier)) mul = L.leftUnitor carrier
  mul_one :
    L.comp (L.rightUnitor carrier) (L.comp (L.tensorHom (L.id carrier) one) mul) = L.id carrier
  comul : L.Hom carrier (L.tensorObj carrier carrier)
  counit : L.Hom carrier L.unit
  comul_coassoc :
    L.comp comul (L.comp (L.tensorHom comul (L.id carrier)) (L.assoc carrier carrier carrier)) =
    L.comp comul (L.tensorHom (L.id carrier) comul)
  counit_comul :
    L.comp comul (L.comp (L.tensorHom counit (L.id carrier)) (L.leftUnitor carrier)) = L.id carrier
  comul_counit :
    L.comp comul (L.tensorHom (L.id carrier) counit) = L.rightUnitor carrier

/-- The right Frobenius law in a left skew (lax) monoidal category, which uses only `α`
    and never requires `α⁻¹`. -/
def SatisfiesRightFrobeniusLaw {L : LaxMonoidalCat} (A : LaxMonComonObj L) : Prop :=
  L.comp (L.tensorHom A.comul (L.id A.carrier))
    (L.comp (L.assoc A.carrier A.carrier A.carrier) (L.tensorHom (L.id A.carrier) A.mul)) =
    L.comp A.mul A.comul

/--
Main theorem for MO 401379 (Frobenius law in a monoidal category):
1. **Strictification & Coherence**: Every small monoidal category `C` admits a strict
   monoidal category `S` and a strong monoidal equivalence `E : S ≃⊗ C`; moreover,
   for every strong monoidal equivalence `E : C ≃⊗ D` and every `A : MonComonObj C`,
   `SatisfiesFrobeniusLaw A ↔ SatisfiesFrobeniusLaw (mapMonComon E.toFun A)`,
   and in any strict monoidal category `S`, `SatisfiesFrobeniusLaw A ↔ SatisfiesStrictFrobeniusLaw A`.
2. **Non-degenerate CQM Witness**: There exists a genuinely non-strict monoidal
   category `C` (with an object `A` satisfying `(A ⊗ A) ⊗ A ≠ A ⊗ (A ⊗ A)`) and a
   non-trivial Frobenius algebra `A` in `C` (having at least two distinct endomorphisms)
   satisfying the associator-inserted Frobenius law.
3. **Lax/Skew Monoidal Obstruction**: There exists a left skew (lax) monoidal category `L`
   and a monoid-and-comonoid object `A` in `L` whose associator
   `α_{A,A,A} : (A ⊗ A) ⊗ A → A ⊗ (A ⊗ A)` is not an isomorphism (`¬ IsIso`), showing that
   the standard left Frobenius law `(μ ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ δ) = δ ∘ μ` cannot be formed
   in a general lax monoidal category without additional invertibility hypotheses.
-/
theorem main :
    (∀ C : MonoidalCat,
      ∃ (S : StrictMonoidalCat) (E : StrongMonoidalEquiv S.toMonoidalCat C),
        ∀ A : MonComonObj C,
          SatisfiesFrobeniusLaw A ↔ SatisfiesStrictFrobeniusLaw (mapMonComon E.invFun A)) ∧
    (∀ {C D : MonoidalCat} (E : StrongMonoidalEquiv C D) (A : MonComonObj C),
      SatisfiesFrobeniusLaw A ↔ SatisfiesFrobeniusLaw (mapMonComon E.toFun A)) ∧
    (∃ (C : MonoidalCat) (A : MonComonObj C),
      C.tensorObj (C.tensorObj A.carrier A.carrier) A.carrier ≠
        C.tensorObj A.carrier (C.tensorObj A.carrier A.carrier) ∧
      (∃ f g : C.Hom A.carrier A.carrier, f ≠ g) ∧
      SatisfiesFrobeniusLaw A) ∧
    (∃ (L : LaxMonoidalCat) (A : LaxMonComonObj L),
      ¬ IsIso (C := L.toSmallCat) (L.assoc A.carrier A.carrier A.carrier)) := by
  sorry

end OMA.S_mo_401379
