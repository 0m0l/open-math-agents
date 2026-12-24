import Mathlib

/-!
# Necessity of shapes for coherence results in category theory

Source: https://mathoverflow.net/questions/242174

We formalize the example in the question. The objects are the sets of integer tuples of every
finite length, including zero. Morphisms are independent sign changes of coordinates, and tensor
concatenates tuples and their sign masks. As the post specifies no ambient morphisms, we take
these coordinate sign changes as the morphisms. The tensor is strictly associative on objects
and morphisms. Choose the associator that negates the first and third blocks and fixes the
middle block. On four inputs its five whiskered instances satisfy the pentagon. Once the
parenthesizations are identified by strict associativity, the five instances are endomorphisms
of the same functor. They generate precisely the 16 independent choices of signs on the four
blocks, with composition given by bitwise exclusive or. Distinct choices are distinguished
at every input of four positive lengths, hence also as families over all inputs.
-/

namespace OMA.S_mo_242174

open CategoryTheory

structure Obj where
  length : ℕ

abbrev Tuple (X : Obj) := Fin X.length → ℤ

/-- A sign mask is false outside its source tuple. -/
structure SignHom (X Y : Obj) where
  mask : ℕ → Bool
  sameLength : X.length = Y.length
  outside : ∀ i, X.length ≤ i → mask i = false

def SignHom.ext_mask {X Y : Obj} {f g : SignHom X Y} (h : f.mask = g.mask) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

def identity (X : Obj) : SignHom X X :=
  ⟨fun _ => false, rfl, fun _ _ => rfl⟩

def compose {X Y Z : Obj} (f : SignHom X Y) (g : SignHom Y Z) : SignHom X Z where
  mask i := Bool.xor (f.mask i) (g.mask i)
  sameLength := f.sameLength.trans g.sameLength
  outside i h := by rw [f.outside i h, g.outside i (f.sameLength ▸ h)]; rfl

instance : Category Obj where
  Hom := SignHom
  id := identity
  comp := compose
  id_comp f := SignHom.ext_mask (funext fun i => by
    change Bool.xor false (f.mask i) = f.mask i
    cases f.mask i <;> rfl)
  comp_id f := SignHom.ext_mask (funext fun i => by
    change Bool.xor (f.mask i) false = f.mask i
    cases f.mask i <;> rfl)
  assoc f g h := SignHom.ext_mask (funext fun i => by
    change Bool.xor (Bool.xor (f.mask i) (g.mask i)) (h.mask i) =
      Bool.xor (f.mask i) (Bool.xor (g.mask i) (h.mask i))
    cases f.mask i <;> cases g.mask i <;> cases h.mask i <;> rfl)

def tensorObj (X Y : Obj) : Obj := ⟨X.length + Y.length⟩

def concatMask (n : ℕ) (f g : ℕ → Bool) (i : ℕ) : Bool :=
  if i < n then f i else g (i - n)

def tensorHom {X Y X' Y' : Obj} (f : SignHom X X') (g : SignHom Y Y') :
    SignHom (tensorObj X Y) (tensorObj X' Y') where
  mask := concatMask X.length f.mask g.mask
  sameLength := congrArg₂ Nat.add f.sameLength g.sameLength
  outside i h := by
    change X.length + Y.length ≤ i at h
    rw [concatMask, if_neg (by omega), g.outside _ (by omega)]

def signIso {X Y : Obj} (f : SignHom X Y) : X ≅ Y where
  hom := f
  inv := ⟨f.mask, f.sameLength.symm, fun i h => f.outside i (f.sameLength.symm ▸ h)⟩
  hom_inv_id := SignHom.ext_mask (funext fun i => by
    change Bool.xor (f.mask i) (f.mask i) = false
    cases f.mask i <;> rfl)
  inv_hom_id := SignHom.ext_mask (funext fun i => by
    change Bool.xor (f.mask i) (f.mask i) = false
    cases f.mask i <;> rfl)

def assocMask (a b c i : ℕ) : Bool :=
  decide (i < a ∨ a + b ≤ i ∧ i < a + b + c)

def assocIso (X Y Z : Obj) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  signIso ⟨assocMask X.length Y.length Z.length, Nat.add_assoc .., fun i h => by
    change X.length + Y.length + Z.length ≤ i at h
    unfold assocMask
    exact decide_eq_false (by omega)⟩

def unitObj : Obj := ⟨0⟩

def leftUnit (X : Obj) : tensorObj unitObj X ≅ X :=
  signIso ⟨fun i => decide (i < X.length), Nat.zero_add _, fun i h => by
    change 0 + X.length ≤ i at h
    exact decide_eq_false (by omega)⟩

def rightUnit (X : Obj) : tensorObj X unitObj ≅ X :=
  signIso ⟨fun i => decide (i < X.length), Nat.add_zero _, fun i h => by
    change X.length + 0 ≤ i at h
    exact decide_eq_false (by omega)⟩

instance signTensor : MonoidalCategoryStruct Obj where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft X {_ _} f := tensorHom (identity X) f
  whiskerRight f X := tensorHom f (identity X)
  tensorUnit := unitObj
  associator := assocIso
  leftUnitor := leftUnit
  rightUnitor := rightUnit

def act {X : Obj} (mask : ℕ → Bool) (x : Tuple X) : Tuple X :=
  fun i => if mask i then -x i else x i

def permOfMask (X : Obj) (mask : ℕ → Bool) : Equiv.Perm (Tuple X) :=
  Function.Involutive.toPerm (act mask) (fun x => funext fun i => by
    change (if mask i then -(if mask i then -x i else x i)
      else (if mask i then -x i else x i)) = x i
    cases mask i <;> simp)

/-- The five forward edges of the pentagon, with their sources and targets flattened. -/
def edgeMask (A B C D : Obj) (e : Fin 5) : ℕ → Bool :=
  ![(tensorHom (assocIso A B C).hom (identity D)).mask,
    (assocIso A (tensorObj B C) D).hom.mask,
    (tensorHom (identity A) (assocIso B C D).hom).mask,
    (assocIso (tensorObj A B) C D).hom.mask,
    (assocIso A B (tensorObj C D)).hom.mask] e

abbrev Signs := Bool × Bool × Bool × Bool

def xorSigns (s t : Signs) : Signs :=
  (Bool.xor s.1 t.1, Bool.xor s.2.1 t.2.1,
    Bool.xor s.2.2.1 t.2.2.1, Bool.xor s.2.2.2 t.2.2.2)

def blockMask (A B C D : Obj) (s : Signs) (i : ℕ) : Bool :=
  if i < A.length then s.1
  else if i < A.length + B.length then s.2.1
  else if i < A.length + B.length + C.length then s.2.2.1
  else if i < A.length + B.length + C.length + D.length then s.2.2.2
  else false

def Flat (A B C D : Obj) : Obj := tensorObj (tensorObj (tensorObj A B) C) D

abbrev FourMaps := (A B C D : Obj) → Equiv.Perm (Tuple (Flat A B C D))

def signFamily (s : Signs) : FourMaps :=
  fun A B C D => permOfMask (Flat A B C D) (blockMask A B C D s)

def wordMask (A B C D : Obj) : List (Fin 5) → ℕ → Bool
  | [], _ => false
  | e :: es, i => Bool.xor (edgeMask A B C D e i) (wordMask A B C D es i)

/-- Reverse edges use the same masks, since each sign change is its own inverse. -/
def generated : Set FourMaps :=
  Set.range fun w : List (Fin 5) => fun A B C D =>
    permOfMask (Flat A B C D) (wordMask A B C D w)

theorem main :
    (∃ M : MonoidalCategory Obj, M.toMonoidalCategoryStruct = signTensor) ∧
    (∀ X Y Z, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)) ∧
    (∀ {X Y Z X' Y' Z' : Obj} (f : SignHom X X') (g : SignHom Y Y') (h : SignHom Z Z'),
      (tensorHom (tensorHom f g) h).mask = (tensorHom f (tensorHom g h)).mask) ∧
    (∀ (X Y : Obj) (f : SignHom X X) (g : SignHom Y Y) (x : Tuple X) (y : Tuple Y),
      act (X := tensorObj X Y) (tensorHom f g).mask (Fin.append x y) =
        Fin.append (act f.mask x) (act g.mask y)) ∧
    (∀ A B C D : Obj, MonoidalCategory.Pentagon A B C D) ∧
    generated = Set.range signFamily ∧
    (∀ A B C D s t, signFamily (xorSigns s t) A B C D =
      signFamily s A B C D * signFamily t A B C D) ∧
    (∀ A B C D : Obj, 0 < A.length → 0 < B.length → 0 < C.length → 0 < D.length →
      Function.Injective (fun s => signFamily s A B C D)) ∧
    generated.ncard = 16 := by
  sorry

end OMA.S_mo_242174
