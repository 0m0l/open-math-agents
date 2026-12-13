import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Weak detection of the commutative Frobenius PROP over the two-element field

Source: https://mathoverflow.net/questions/74897/when-can-we-tell-if-props-algebraic-theories-etc-are-faithfully-detected-in-a

We answer the explicit question asking for an example that fails weak detection.
The two diagrams are the sphere and its composite with itself. The generating
object of the PROP is a commutative Frobenius object.
-/

namespace OMA.S_mo_74897

open CategoryTheory MonoidalCategory

universe u v

/-- The usual commutative Frobenius generators and relations in a symmetric
monoidal category, written with explicit unitors and associator. -/
structure FrobeniusObject (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  X : C
  mul : X ⊗ X ⟶ X
  unit : 𝟙_ C ⟶ X
  comul : X ⟶ X ⊗ X
  counit : X ⟶ 𝟙_ C
  mul_assoc : (mul ⊗ₘ 𝟙 X) ≫ mul = (α_ X X X).hom ≫ (𝟙 X ⊗ₘ mul) ≫ mul
  unit_mul : (unit ⊗ₘ 𝟙 X) ≫ mul = (λ_ X).hom
  mul_unit : (𝟙 X ⊗ₘ unit) ≫ mul = (ρ_ X).hom
  mul_comm : (β_ X X).hom ≫ mul = mul
  comul_assoc : comul ≫ (comul ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom = comul ≫ (𝟙 X ⊗ₘ comul)
  counit_comul : comul ≫ (counit ⊗ₘ 𝟙 X) = (λ_ X).inv
  comul_counit : comul ≫ (𝟙 X ⊗ₘ counit) = (ρ_ X).inv
  comul_comm : comul ≫ (β_ X X).hom = comul
  frobenius_left : (𝟙 X ⊗ₘ comul) ≫ (α_ X X X).inv ≫ (mul ⊗ₘ 𝟙 X) = mul ≫ comul
  frobenius_right : (comul ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom ≫ (𝟙 X ⊗ₘ mul) = mul ≫ comul

/-- Objects before imposing the usual coherent isomorphisms. -/
inductive Wire
  | circle
  | empty
  | tensor : Wire → Wire → Wire

/-- Diagrams in the symmetric monoidal presentation. -/
inductive Diagram : Wire → Wire → Type
  | id (X) : Diagram X X
  | create : Diagram .empty .circle
  | cap : Diagram .circle .empty
  | merge : Diagram (.tensor .circle .circle) .circle
  | split : Diagram .circle (.tensor .circle .circle)
  | assoc (X Y Z) : Diagram (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | assocInv (X Y Z) : Diagram (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
  | left (X) : Diagram (.tensor .empty X) X
  | leftInv (X) : Diagram X (.tensor .empty X)
  | right (X) : Diagram (.tensor X .empty) X
  | rightInv (X) : Diagram X (.tensor X .empty)
  | braid (X Y) : Diagram (.tensor X Y) (.tensor Y X)
  | tensor {W X Y Z} : Diagram W X → Diagram Y Z → Diagram (.tensor W Y) (.tensor X Z)
  | comp {X Y Z} : Diagram X Y → Diagram Y Z → Diagram X Z

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

@[simp]
def evalWire (A : FrobeniusObject C) : Wire → C
  | .circle => A.X
  | .empty => 𝟙_ C
  | .tensor X Y => evalWire A X ⊗ evalWire A Y

/-- Interpretation of every generator, tensor product and composite in a model. -/
def eval (A : FrobeniusObject C) :
    {X Y : Wire} → Diagram X Y → (evalWire A X ⟶ evalWire A Y)
  | _, _, .id _ => 𝟙 _
  | _, _, .create => A.unit
  | _, _, .cap => A.counit
  | _, _, .merge => A.mul
  | _, _, .split => A.comul
  | _, _, .assoc X Y Z => (α_ (evalWire A X) (evalWire A Y) (evalWire A Z)).hom
  | _, _, .assocInv X Y Z => (α_ (evalWire A X) (evalWire A Y) (evalWire A Z)).inv
  | _, _, .left X => (λ_ (evalWire A X)).hom
  | _, _, .leftInv X => (λ_ (evalWire A X)).inv
  | _, _, .right X => (ρ_ (evalWire A X)).hom
  | _, _, .rightInv X => (ρ_ (evalWire A X)).inv
  | _, _, .braid X Y => (β_ (evalWire A X) (evalWire A Y)).hom
  | _, _, .tensor f g => eval A f ⊗ₘ eval A g
  | _, _, .comp f g => eval A f ≫ eval A g

/-- Equality in the universal interpretation of the presentation. -/
def Equivalent {X Y : Wire} (f g : Diagram X Y) : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (A : FrobeniusObject C), eval A f = eval A g

def sphere : Diagram .empty .empty := .comp .create .cap

def twoSpheres : Diagram .empty .empty := .comp sphere sphere

end Diagram

/-- The typed morphisms of the commutative Frobenius presentation. -/
instance diagramSetoid (X Y : Wire) : Setoid (Diagram X Y) where
  r := Diagram.Equivalent
  iseqv := ⟨fun _ _ _ _ _ _ => rfl,
    fun h C _ _ _ A => (h C A).symm,
    fun h k C _ _ _ A => (h C A).trans (k C A)⟩

abbrev PresentedHom (X Y : Wire) := Quotient (diagramSetoid X Y)

abbrev diagram {X Y : Wire} (f : Diagram X Y) : PresentedHom X Y := ⟦f⟧

namespace PresentedHom

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The quotient identifies precisely those diagrams with equal interpretations
in every symmetric monoidal category with a chosen Frobenius object. -/
def interpret (A : FrobeniusObject C) {X Y : Wire} (f : PresentedHom X Y) :
    Diagram.evalWire A X ⟶ Diagram.evalWire A Y :=
  Quotient.lift (Diagram.eval A) (fun _ _ h => (show Diagram.Equivalent _ _ from h) C A) f

end PresentedHom

theorem main :
    (diagram Diagram.sphere : PresentedHom Wire.empty Wire.empty) ≠ diagram Diagram.twoSpheres ∧
    (∀ A : FrobeniusObject (FGModuleCat (ZMod 2)),
      PresentedHom.interpret A (diagram Diagram.sphere) =
        PresentedHom.interpret A (diagram Diagram.twoSpheres)) ∧
    Nonempty (FrobeniusObject (FGModuleCat (ZMod 2))) := by
  sorry

end OMA.S_mo_74897
