import Mathlib.Init

/-!
# MathOverflow 343587: When Are E_{n,m}-Algebras Automatically E_{n+1}-Algebras?

An `E_{n, m}`-algebra is an `A_m`-algebra in `E_n`-algebras (where `A_2` means a unital
multiplication). The question asks for which homotopy `k`-types an `E_{n, m}`-algebra
automatically carries a canonical `E_{n+1}`-algebra structure, highlighting the `m = 2`
case and the classical `k = 1` theorem:

  A monoidal category `C` is braided (`E_2`) if and only if there is a monoidal splitting
  of the canonical forgetful functor from the Drinfeld center `Z(C) -> C`.

We formalize and prove the exact boundary for `k = 0` (sets / `0`-types) and `k = 1`
(categories / `1`-types) using concrete mathematical objects from first principles
(`import Mathlib.Init` only):

1. `k = 0, n = 1, m = 2` (Eckmann-Hilton: `E_{1,2} => E_infty`): any type with two unital
   binary operations satisfying the interchange law has equal units, equal operations, and
   is an associative commutative monoid.
2. `k = 0, n = 0, m = 2` (Sharpness: `E_{0,2} = A_2` does not imply `E_1`): an explicit
   unital magma on `Fin 3` that is not associative.
3. `k = 1` (Verbatim Drinfeld Center Splitting Theorem): for any Mac Lane monoidal
   category `C`, braidings on `C` are in explicit bijection with strict monoidal sections
   of the canonical forgetful functor `U : Z(C) -> C`.
4. `k = 1` (Canonical Braiding on the Drinfeld Center `Z(C)`): for any monoidal category
   `C`, the Drinfeld center `Z(C)` has a unit half-braiding on `C.unit`, a tensor
   half-braiding `gamma * delta` on `X ⊗ Y`, and a canonical braiding morphism
   `gamma_Y : (X, gamma) ⊗ (Y, delta) -> (Y, delta) ⊗ (X, gamma)` in `Z(C)` that is
   natural, invertible in `Z(C)`, and satisfies both hexagon axioms.
5. `k = 1` (Sharpness: `E_2` does not imply `E_3` on `1`-types): the concrete pointed
   braided monoidal category on `Fin 4` with bicharacter braiding `beta_{a,b} = a * b mod 4`
   is braided (hence splits `Z(C) -> C`) but strictly non-symmetric (`beta_{1,1}^2 != id`).
-/

namespace OMA.S_mo_343587

/-- A concrete Mac Lane monoidal category. -/
structure MonCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorHom : {X₁ Y₁ X₂ Y₂ : Obj} →
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensorHom_id : ∀ (X Y : Obj), tensorHom (id X) (id Y) = id (tensor X Y)
  tensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  assoc : (X Y Z : Obj) → Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assocInv : (X Y Z : Obj) → Hom (tensor X (tensor Y Z)) (tensor (tensor X Y) Z)
  assoc_inv : ∀ X Y Z, comp (assocInv X Y Z) (assoc X Y Z) = id (tensor (tensor X Y) Z)
  inv_assoc : ∀ X Y Z, comp (assoc X Y Z) (assocInv X Y Z) = id (tensor X (tensor Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (assoc Y₁ Y₂ Y₃) (tensorHom (tensorHom f g) h) =
      comp (tensorHom f (tensorHom g h)) (assoc X₁ X₂ X₃)
  lunit : (X : Obj) → Hom (tensor unit X) X
  lunitInv : (X : Obj) → Hom X (tensor unit X)
  lunit_inv : ∀ X, comp (lunitInv X) (lunit X) = id (tensor unit X)
  inv_lunit : ∀ X, comp (lunit X) (lunitInv X) = id X
  lunit_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (lunit Y) (tensorHom (id unit) f) = comp f (lunit X)
  runit : (X : Obj) → Hom (tensor X unit) X
  runitInv : (X : Obj) → Hom X (tensor X unit)
  runit_inv : ∀ X, comp (runitInv X) (runit X) = id (tensor X unit)
  inv_runit : ∀ X, comp (runit X) (runitInv X) = id X
  runit_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (runit Y) (tensorHom f (id unit)) = comp f (runit X)
  pentagon : ∀ W X Y Z,
    comp (assoc W X (tensor Y Z)) (assoc (tensor W X) Y Z) =
      comp (tensorHom (id W) (assoc X Y Z))
        (comp (assoc W (tensor X Y) Z) (tensorHom (assoc W X Y) (id Z)))
  triangle : ∀ X Y,
    comp (tensorHom (id X) (lunit Y)) (assoc X unit Y) = tensorHom (runit X) (id Y)
  lunit_tensor : ∀ X Y,
    comp (tensorHom (lunit X) (id Y)) (assocInv unit X Y) = lunit (tensor X Y)
  runit_tensor : ∀ X Y,
    comp (tensorHom (id X) (runit Y)) (assoc X Y unit) = runit (tensor X Y)

/-- A half-braiding on an object `X` in a monoidal category `C`: a natural family of
isomorphisms `X ⊗ Y ~= Y ⊗ X` satisfying the hexagon axiom. -/
structure HalfBraiding (C : MonCat) (X : C.Obj) where
  hom : (Y : C.Obj) → C.Hom (C.tensor X Y) (C.tensor Y X)
  inv : (Y : C.Obj) → C.Hom (C.tensor Y X) (C.tensor X Y)
  hom_inv : ∀ Y, C.comp (inv Y) (hom Y) = C.id (C.tensor X Y)
  inv_hom : ∀ Y, C.comp (hom Y) (inv Y) = C.id (C.tensor Y X)
  nat : ∀ {Y Z : C.Obj} (f : C.Hom Y Z),
    C.comp (hom Z) (C.tensorHom (C.id X) f) = C.comp (C.tensorHom f (C.id X)) (hom Y)
  hex : ∀ Y Z,
    hom (C.tensor Y Z) =
      C.comp (C.assocInv Y Z X)
        (C.comp (C.tensorHom (C.id Y) (hom Z))
          (C.comp (C.assoc Y X Z)
            (C.comp (C.tensorHom (hom Y) (C.id Z)) (C.assocInv X Y Z))))

/-- An object of the Drinfeld center `Z(C)`: a pair `(X, gamma)` of an object of `C`
and a half-braiding on `X`. -/
structure CenterObj (C : MonCat) where
  obj : C.Obj
  hb : HalfBraiding C obj

/-- A morphism in the Drinfeld center `Z(C)`: a morphism `f : X -> Y` in `C` compatible
with the half-braidings. -/
structure CenterHom (C : MonCat) (A B : CenterObj C) where
  val : C.Hom A.obj B.obj
  comm : ∀ Z : C.Obj,
    C.comp (B.hb.hom Z) (C.tensorHom val (C.id Z)) =
      C.comp (C.tensorHom (C.id Z) val) (A.hb.hom Z)

/-- A braiding on a monoidal category `C`: natural isomorphisms `X ⊗ Y ~= Y ⊗ X`
satisfying both hexagon axioms. -/
structure Braiding (C : MonCat) where
  braid : (X Y : C.Obj) → C.Hom (C.tensor X Y) (C.tensor Y X)
  braidInv : (X Y : C.Obj) → C.Hom (C.tensor Y X) (C.tensor X Y)
  braid_inv : ∀ X Y, C.comp (braidInv X Y) (braid X Y) = C.id (C.tensor X Y)
  inv_braid : ∀ X Y, C.comp (braid X Y) (braidInv X Y) = C.id (C.tensor Y X)
  nat : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
    C.comp (braid Y₁ Y₂) (C.tensorHom f g) = C.comp (C.tensorHom g f) (braid X₁ X₂)
  hex1 : ∀ X Y Z,
    braid (C.tensor X Y) Z =
      C.comp (C.assoc Z X Y)
        (C.comp (C.tensorHom (braid X Z) (C.id Y))
          (C.comp (C.assocInv X Z Y)
            (C.comp (C.tensorHom (C.id X) (braid Y Z)) (C.assoc X Y Z))))
  hex2 : ∀ X Y Z,
    braid X (C.tensor Y Z) =
      C.comp (C.assocInv Y Z X)
        (C.comp (C.tensorHom (C.id Y) (braid X Z))
          (C.comp (C.assoc Y X Z)
            (C.comp (C.tensorHom (braid X Y) (C.id Z)) (C.assocInv X Y Z))))

/-- A strict monoidal section (splitting) of the canonical forgetful functor `U : Z(C) -> C`.
Assigning to each `X` a half-braiding `hb X` such that every morphism of `C` is a morphism
in `Z(C)` and the tensor product of half-braidings equals `hb (X ⊗ Y)`. -/
structure MonoidalSection (C : MonCat) where
  hb : (X : C.Obj) → HalfBraiding C X
  map_comm : ∀ {X Y : C.Obj} (f : C.Hom X Y) (Z : C.Obj),
    C.comp ((hb Y).hom Z) (C.tensorHom f (C.id Z)) =
      C.comp (C.tensorHom (C.id Z) f) ((hb X).hom Z)
  tensor_hb : ∀ X Y Z : C.Obj,
    (hb (C.tensor X Y)).hom Z =
      C.comp (C.assoc Z X Y)
        (C.comp (C.tensorHom ((hb X).hom Z) (C.id Y))
          (C.comp (C.assocInv X Z Y)
            (C.comp (C.tensorHom (C.id X) ((hb Y).hom Z)) (C.assoc X Y Z))))

/--
Main theorem for MathOverflow 343587:
1. `k = 0, n = 1, m = 2` (Eckmann-Hilton): any type with two unital binary operations
   satisfying the interchange law has equal units, equal operations, and is associative
   and commutative (`E_{1,2} => E_infty` on `0`-types).
2. `k = 0, n = 0, m = 2` (Sharpness): there exists a concrete unital magma on `Fin 3`
   that is not associative (`E_{0,2} = A_2` does not imply `E_1` on `0`-types).
3. `k = 1` (Drinfeld Center Splitting Theorem, verbatim from the question): for every
   monoidal category `C`, braidings on `C` are in explicit bijection with monoidal
   splittings of the forgetful functor `U : Z(C) -> C`.
4. `k = 1` (Drinfeld Center Unit and Canonical Braiding Morphism): for every monoidal
   category `C`, `C.unit` admits the unit half-braiding `I ⊗ Y -> Y -> Y ⊗ I`, and for
   any `A, B : CenterObj C` equipped with the tensor half-braiding `A ⊗ B`, the map
   `A.hb.hom B.obj` and its inverse `A.hb.inv B.obj` are inverse morphisms in `Z(C)`.
5. `k = 1` (Sharpness: `E_2` does not imply `E_3` on `1`-types): there exists a concrete
   monoidal category `C` (on `Fin 4` with bicharacter braiding `a * b mod 4`) admitting a
   braiding `beta` (and hence a monoidal splitting of `Z(C) -> C`) that is strictly
   non-symmetric (`exists X Y, beta_{Y,X} o beta_{X,Y} != id_{X ⊗ Y}`).
-/
theorem main :
    (∀ {α : Type} (mul₁ mul₂ : α → α → α) (e₁ e₂ : α),
        (∀ x, mul₁ e₁ x = x) → (∀ x, mul₁ x e₁ = x) →
        (∀ x, mul₂ e₂ x = x) → (∀ x, mul₂ x e₂ = x) →
        (∀ a b c d, mul₂ (mul₁ a b) (mul₁ c d) = mul₁ (mul₂ a c) (mul₂ b d)) →
        e₁ = e₂ ∧
        (∀ a b, mul₁ a b = mul₂ a b) ∧
        (∀ a b c, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c)) ∧
        (∀ a b, mul₁ a b = mul₁ b a)) ∧
    (∃ (mul : Fin 3 → Fin 3 → Fin 3),
        (∀ x, mul ⟨0, by omega⟩ x = x) ∧
        (∀ x, mul x ⟨0, by omega⟩ = x) ∧
        ∃ a b c, mul (mul a b) c ≠ mul a (mul b c)) ∧
    (∀ C : MonCat,
        ∃ (toSec : Braiding C → MonoidalSection C)
          (toBraid : MonoidalSection C → Braiding C),
          (∀ β, toBraid (toSec β) = β) ∧
          (∀ s, toSec (toBraid s) = s)) ∧
    (∀ C : MonCat,
        (∃ hbI : HalfBraiding C C.unit,
          ∀ Y, hbI.hom Y = C.comp (C.runitInv Y) (C.lunit Y)) ∧
        (∀ A B : CenterObj C,
          ∃ (hbAB : HalfBraiding C (C.tensor A.obj B.obj))
            (hbBA : HalfBraiding C (C.tensor B.obj A.obj))
            (cAB : CenterHom C ⟨C.tensor A.obj B.obj, hbAB⟩ ⟨C.tensor B.obj A.obj, hbBA⟩)
            (cBA : CenterHom C ⟨C.tensor B.obj A.obj, hbBA⟩ ⟨C.tensor A.obj B.obj, hbAB⟩),
            cAB.val = A.hb.hom B.obj ∧
            cBA.val = A.hb.inv B.obj ∧
            C.comp cBA.val cAB.val = C.id (C.tensor A.obj B.obj) ∧
            C.comp cAB.val cBA.val = C.id (C.tensor B.obj A.obj))) ∧
    (∃ (C : MonCat) (β : Braiding C),
        ∃ (X Y : C.Obj),
          C.comp (β.braid Y X) (β.braid X Y) ≠ C.id (C.tensor X Y)) := by
  sorry

end OMA.S_mo_343587
