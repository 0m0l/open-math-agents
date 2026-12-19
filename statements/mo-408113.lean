import Mathlib.Logic.Equiv.Defs

/-!
# Left-Abelian, Right-Abelian, and Abelian Categories (MO 408113)

A preadditive category with a zero object and all binary biproducts is:
- **abelian** if it has all kernels and cokernels, every monomorphism is a kernel,
  and every epimorphism is a cokernel;
- **left-abelian** if it has all kernels and all cokernels of kernels, and for every
  morphism `f : X → Y`, its canonical factorization `h : Z → Y` through
  `g = coker(ker f) : X → Z` (with `h ∘ g = f`) is a monomorphism;
- **right-abelian** (dually) if it has all cokernels and all kernels of cokernels,
  and for every morphism `f : X → Y`, its canonical factorization `h : X → Z` through
  `m = ker(coker f) : Z → Y` (with `m ∘ h = f`) is an epimorphism;
- **balanced** if every morphism that is both a monomorphism and an epimorphism is
  an isomorphism.

We formalize the exact characterization for locally small additive categories:
1. An additive category is abelian if and only if it is left-abelian, right-abelian,
   and balanced.
2. The naive converse without balancedness is false: there exists an additive category
   that is both left-abelian and right-abelian, yet not abelian.
3. There exists a non-trivial abelian category (with a non-zero identity morphism).
-/

namespace OMA.S_mo_408113

structure PreadditiveCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero X Y
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (h₁ h₂ : Hom Y Z) (f : Hom X Y),
    comp (add h₁ h₂) f = add (comp h₁ f) (comp h₂ f)
  comp_zero : ∀ {X Y Z} (h : Hom Y Z), comp h (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z

structure HasZeroObj (C : PreadditiveCat) where
  zeroObj : C.Obj
  from_zero : ∀ X (f : C.Hom zeroObj X), f = C.zero zeroObj X
  to_zero : ∀ X (f : C.Hom X zeroObj), f = C.zero X zeroObj

structure HasBiproducts (C : PreadditiveCat) where
  biprod : C.Obj → C.Obj → C.Obj
  inl : ∀ X Y, C.Hom X (biprod X Y)
  inr : ∀ X Y, C.Hom Y (biprod X Y)
  fst : ∀ X Y, C.Hom (biprod X Y) X
  snd : ∀ X Y, C.Hom (biprod X Y) Y
  fst_inl : ∀ X Y, C.comp (fst X Y) (inl X Y) = C.id X
  snd_inr : ∀ X Y, C.comp (snd X Y) (inr X Y) = C.id Y
  fst_inr : ∀ X Y, C.comp (fst X Y) (inr X Y) = C.zero Y X
  snd_inl : ∀ X Y, C.comp (snd X Y) (inl X Y) = C.zero X Y
  total : ∀ X Y, C.add (C.comp (inl X Y) (fst X Y)) (C.comp (inr X Y) (snd X Y)) = C.id (biprod X Y)

structure AdditiveCat where
  cat : PreadditiveCat
  zeroObj : HasZeroObj cat
  biproducts : HasBiproducts cat

def IsMono (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (u v : C.Hom W X), C.comp f u = C.comp f v → u = v

def IsEpi (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (u v : C.Hom Y W), C.comp u f = C.comp v f → u = v

def IsIso (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

def IsKernel (C : PreadditiveCat) {X Y K : C.Obj} (f : C.Hom X Y) (k : C.Hom K X) : Prop :=
  C.comp f k = C.zero K Y ∧
  ∀ {W : C.Obj} (g : C.Hom W X), C.comp f g = C.zero W Y →
    ∃! u : C.Hom W K, C.comp k u = g

def IsCokernel (C : PreadditiveCat) {X Y Q : C.Obj} (f : C.Hom X Y) (q : C.Hom Y Q) : Prop :=
  C.comp q f = C.zero X Q ∧
  ∀ {W : C.Obj} (g : C.Hom Y W), C.comp g f = C.zero X W →
    ∃! u : C.Hom Q W, C.comp u q = g

def IsLeftAbelian (A : AdditiveCat) : Prop :=
  (∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y),
    ∃ (K : A.cat.Obj) (k : A.cat.Hom K X), IsKernel A.cat f k) ∧
  (∀ {X Y K : A.cat.Obj} (f : A.cat.Hom X Y) (k : A.cat.Hom K X),
    IsKernel A.cat f k →
    ∃ (Z : A.cat.Obj) (g : A.cat.Hom X Z), IsCokernel A.cat k g) ∧
  (∀ {X Y K Z : A.cat.Obj} (f : A.cat.Hom X Y) (k : A.cat.Hom K X) (g : A.cat.Hom X Z),
    IsKernel A.cat f k → IsCokernel A.cat k g →
    ∀ (h : A.cat.Hom Z Y), A.cat.comp h g = f → IsMono A.cat h)

def IsRightAbelian (A : AdditiveCat) : Prop :=
  (∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y),
    ∃ (Q : A.cat.Obj) (q : A.cat.Hom Y Q), IsCokernel A.cat f q) ∧
  (∀ {X Y Q : A.cat.Obj} (f : A.cat.Hom X Y) (q : A.cat.Hom Y Q),
    IsCokernel A.cat f q →
    ∃ (Z : A.cat.Obj) (m : A.cat.Hom Z Y), IsKernel A.cat q m) ∧
  (∀ {X Y Q Z : A.cat.Obj} (f : A.cat.Hom X Y) (q : A.cat.Hom Y Q) (m : A.cat.Hom Z Y),
    IsCokernel A.cat f q → IsKernel A.cat q m →
    ∀ (h : A.cat.Hom X Z), A.cat.comp m h = f → IsEpi A.cat h)

def IsBalanced (A : AdditiveCat) : Prop :=
  ∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y), IsMono A.cat f → IsEpi A.cat f → IsIso A.cat f

def IsAbelian (A : AdditiveCat) : Prop :=
  (∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y),
    ∃ (K : A.cat.Obj) (k : A.cat.Hom K X), IsKernel A.cat f k) ∧
  (∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y),
    ∃ (Q : A.cat.Obj) (q : A.cat.Hom Y Q), IsCokernel A.cat f q) ∧
  (∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y),
    IsMono A.cat f → ∃ (Z : A.cat.Obj) (g : A.cat.Hom Y Z), IsKernel A.cat g f) ∧
  (∀ {X Y : A.cat.Obj} (f : A.cat.Hom X Y),
    IsEpi A.cat f → ∃ (W : A.cat.Obj) (g : A.cat.Hom W X), IsCokernel A.cat g f)

def IsNonTrivial (A : AdditiveCat) : Prop :=
  ∃ X : A.cat.Obj, A.cat.id X ≠ A.cat.zero X X

theorem main :
    (∀ A : AdditiveCat,
      IsAbelian A ↔ IsLeftAbelian A ∧ IsRightAbelian A ∧ IsBalanced A) ∧
    (∃ A : AdditiveCat, IsAbelian A ∧ IsNonTrivial A) ∧
    (∃ A : AdditiveCat, IsLeftAbelian A ∧ IsRightAbelian A ∧ ¬ IsAbelian A) := by
  sorry

end OMA.S_mo_408113
