import Mathlib

namespace OMA.S_mo_425376

universe u

-- Identify cells with their iterated identities. Composition is in diagram order.
structure Cat (n : ℕ) where
  C : Type u
  s : ℕ → C → C
  t : ℕ → C → C
  m : ℕ → C → C → C
  top : ∀ i ≥ n, ∀ x, s i x = x ∧ t i x = x
  glob : ∀ i j x, s i (s j x) = s (min i j) x ∧ t i (t j x) = t (min i j) x ∧
    s i (t j x) = (if i < j then s i x else t j x) ∧
    t i (s j x) = (if i < j then t i x else s j x)
  unit : ∀ i x, m i (s i x) x = x ∧ m i x (t i x) = x
  ends : ∀ i x y, t i x = s i y → s i (m i x y) = s i x ∧ t i (m i x y) = t i y
  assoc : ∀ i x y z, t i x = s i y → t i y = s i z → m i (m i x y) z = m i x (m i y z)
  faces : ∀ i j, i < j → ∀ x y, t i x = s i y →
    s j (m i x y) = m i (s j x) (s j y) ∧ t j (m i x y) = m i (t j x) (t j y)
  exchange : ∀ i j, i < j → ∀ a b c d, t i a = s i b → t i c = s i d →
    t j a = s j c → t j b = s j d → m j (m i a b) (m i c d) = m i (m j a c) (m j b d)

variable {n : ℕ} {A B X Y : Cat.{u} n}

structure Hom (X Y : Cat.{u} n) where
  f : X.C → Y.C
  faces : ∀ i x, f (X.s i x) = Y.s i (f x) ∧ f (X.t i x) = Y.t i (f x)
  comp : ∀ i x y, X.t i x = X.s i y → f (X.m i x y) = Y.m i (f x) (f y)

def Cat.arrow (X : Cat n) (i : ℕ) (x y a : X.C) : Prop :=
  X.s (i+1) a = a ∧ X.s i a = x ∧ X.t i a = y

-- Equivalence of i-cells with r dimensions remaining.
def Cat.equiv (X : Cat n) : ℕ → ℕ → X.C → X.C → Prop
  | 0, _, x, y => x = y
  | r+1, i, x, y => ∃ a b, X.arrow i x y a ∧ X.arrow i y x b ∧
    X.equiv r (i+1) x (X.m i a b) ∧ X.equiv r (i+1) (X.m i b a) y

def Cat.groupoid (X : Cat n) : Prop :=
  ∀ i < n, ∀ a, X.s (i+1) a = a → ∃ b, X.arrow i (X.t i a) (X.s i a) b ∧
    X.equiv (n-(i+1)) (i+1) (X.s i a) (X.m i a b) ∧
    X.equiv (n-(i+1)) (i+1) (X.m i b a) (X.t i a)

-- Boundary lifting up to R. Dimension n+1 detects faithfulness on parallel n-cells.
def covers (F : Hom X Y) (R : ℕ → Y.C → Y.C → Prop) : Prop :=
  (∀ y, Y.s 0 y = y → ∃ x, X.s 0 x = x ∧ R 0 (F.f x) y) ∧
  ∀ i ≤ n, ∀ x y, X.s i x = x → X.s i y = y →
    (∀ j < i, X.s j x = X.s j y ∧ X.t j x = X.t j y) →
    ∀ b, Y.arrow i (F.f x) (F.f y) b → ∃ a, X.arrow i x y a ∧ R (i+1) (F.f a) b

def lifts (I : Hom A B) (F : Hom X Y) : Prop :=
  ∀ (g : Hom A X) (h : Hom B Y), F.f ∘ g.f = h.f ∘ I.f →
    ∃ d : Hom B X, d.f ∘ I.f = g.f ∧ F.f ∘ d.f = h.f

-- LMW cofibrations lift against strict boundary surjections.
def cofibration (I : Hom A B) : Prop :=
  ∀ (U V : Cat.{u} n) (p : Hom U V), covers p (fun _ => Eq) → lifts I p

def folkFibration (F : Hom X Y) : Prop :=
  ∀ (U V : Cat.{u} n) (I : Hom U V), cofibration I →
    covers I (fun i => V.equiv (n-i) i) → lifts I F

theorem main : ∀ (n : ℕ) (X Y : Cat.{u} n) (F : Hom X Y), X.groupoid → Y.groupoid →
    (∀ i < n, ∀ x b, X.s i x = x → Y.s (i+1) b = b → Y.s i b = F.f x →
      ∃ a, X.s (i+1) a = a ∧ X.s i a = x ∧ F.f a = b) ↔ folkFibration F := by sorry

end OMA.S_mo_425376
