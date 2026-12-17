import Mathlib.Data.Set.Basic

/-!
# Invertible elements in generalized fields

Source: https://mathoverflow.net/questions/86961

A finitary clone is a concrete presentation of an algebraic monad. Every
finitary clone has a faithful concrete presentation on a countably generated
free algebra. The interchange law on operations is Durov's commutativity
condition. Compatible aritywise equivalence relations present strict
quotients. A quotient is subtrivial exactly when its two binary projections
are identified.
-/

namespace OMA.S_mo_86961

universe u v

def Commutes {X : Type u} {n m : ℕ} (f : (Fin n → X) → X)
    (g : (Fin m → X) → X) : Prop :=
  ∀ a : Fin n → Fin m → X,
    f (fun i => g (a i)) = g (fun j => f (fun i => a i j))

structure Clone (X : Type u) where
  ops : (n : ℕ) → Set ((Fin n → X) → X)
  hasProj : ∀ {n} (i : Fin n), (fun x => x i) ∈ ops n
  hasComp : ∀ {n m} {f : (Fin n → X) → X} {g : Fin n → (Fin m → X) → X},
    f ∈ ops n → (∀ i, g i ∈ ops m) → (fun x => f (fun i => g i x)) ∈ ops m
  commutes : ∀ {n m} {f : (Fin n → X) → X} {g : (Fin m → X) → X},
    f ∈ ops n → g ∈ ops m → Commutes f g

namespace Clone

variable {X : Type u} {Y : Type v}

abbrev Op (C : Clone X) (n : ℕ) := {f // f ∈ C.ops n}

instance {C : Clone X} {n : ℕ} : CoeFun (C.Op n) (fun _ => (Fin n → X) → X) :=
  ⟨Subtype.val⟩

def proj (C : Clone X) {n : ℕ} (i : Fin n) : C.Op n :=
  ⟨fun x => x i, C.hasProj i⟩

def comp (C : Clone X) {n m : ℕ} (f : C.Op n) (g : Fin n → C.Op m) : C.Op m :=
  ⟨fun x => f (fun i => g i x), C.hasComp f.property (fun i => (g i).property)⟩

def left (C : Clone X) : C.Op 2 := C.proj 0
def right (C : Clone X) : C.Op 2 := C.proj 1
def one (C : Clone X) : C.Op 1 := C.proj 0

def zeroAt (C : Clone X) (z : C.Op 0) (n : ℕ) : C.Op n :=
  C.comp z (Fin.elim0 : Fin 0 → C.Op n)

def scale (C : Clone X) {n : ℕ} (s : C.Op 1) (f : C.Op n) : C.Op n :=
  C.comp s (fun _ => f)

structure Congruence (C : Clone X) where
  rel : ∀ {n}, C.Op n → C.Op n → Prop
  refl : ∀ {n} (f : C.Op n), rel f f
  symm : ∀ {n} {f g : C.Op n}, rel f g → rel g f
  trans : ∀ {n} {f g h : C.Op n}, rel f g → rel g h → rel f h
  comp : ∀ {n m} {f g : C.Op n} {a b : Fin n → C.Op m},
    rel f g → (∀ i, rel (a i) (b i)) → rel (C.comp f a) (C.comp g b)

def IsField (C : Clone X) : Prop :=
  C.left ≠ C.right ∧
    ∀ R : C.Congruence, (∀ n (f g : C.Op n), R.rel f g → f = g) ∨ R.rel C.left C.right

def IsDomain (C : Clone X) : Prop :=
  ∀ s : C.Op 1, (∀ z : C.Op 0, s ≠ C.zeroAt z 1) →
    ∀ n : ℕ, Function.Injective (C.scale (n := n) s)

structure Hom (C : Clone X) (D : Clone Y) where
  map : ∀ {n}, C.Op n → D.Op n
  map_proj : ∀ {n} (i : Fin n), map (C.proj i) = D.proj i
  map_comp : ∀ {n m} (f : C.Op n) (a : Fin n → C.Op m),
    map (C.comp f a) = D.comp (map f) (fun i => map (a i))

def Embeds (C : Clone X) (D : Clone Y) : Prop :=
  ∃ h : C.Hom D, ∀ n, Function.Injective (h.map (n := n))

end Clone

def NoninvertibleField : Prop :=
  ∃ (X : Type) (C : Clone X) (z : C.Op 0) (s : C.Op 1),
    C.IsField ∧ s ≠ C.zeroAt z 1 ∧ ∀ t : C.Op 1, C.scale s t ≠ C.one

def DomainWithoutFieldEmbedding : Prop :=
  ∃ (X : Type) (C : Clone X),
    C.left ≠ C.right ∧ C.IsDomain ∧
    ∀ (Y : Type u) (D : Clone Y), D.IsField → ¬ C.Embeds D

theorem main : NoninvertibleField ∧ DomainWithoutFieldEmbedding.{u} := by
  sorry

end OMA.S_mo_86961
