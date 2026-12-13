import Mathlib

/-!
# Mendelson's finite class axioms imply predicative comprehension without Foundation
Source: https://mathoverflow.net/questions/245644

QUESTION: Does the derivation of the full predicative class comprehension schema from
Mendelson's finite axioms require the axiom of Regularity?
ANSWER: No. Class existence is a consequence of B1–B7 with set pairing, a set to use
as a dummy variable, and extensionality. In particular, extensionality gives the diagonal
relation without assuming that self-membership is always false.
ENCODING: Classes are the objects of an arbitrary first-order membership structure.
Sets are the objects that belong to a class. The seven conditions follow Mendelson's
B1–B7, including the versions of the tuple axioms that only constrain pairs or triples.
The function for unordered set pairs is specified by the pairing axiom, and the tuple
codes are left-nested Kuratowski pairs. The syntax allows arbitrary free class parameters,
set variables, and quantification over sets. Other Boolean connectives and the universal
set quantifier are abbreviations. We prove semantic consequence, so first-order
completeness gives derivability. Mendelson's Proposition 4.4 proves this before his
section on Regularity. The page has a comment suggesting the negative answer.
-/

namespace OMA.S_mo_245644

universe u

def IsSet {C : Type u} (mem : C → C → Prop) (x : C) : Prop := ∃ a, mem x a

abbrev S {C : Type u} (mem : C → C → Prop) := {x : C // IsSet mem x}

def orderedPair {C : Type u} {mem : C → C → Prop} (pair : S mem → S mem → S mem)
    (x y : S mem) : S mem :=
  pair (pair x x) (pair x y)

def tuple {C : Type u} {mem : C → C → Prop} (pair : S mem → S mem → S mem) :
    (n : ℕ) → (Fin (n + 1) → S mem) → S mem
  | 0, x => x 0
  | n + 1, x => orderedPair pair (tuple pair n (x ∘ Fin.castSucc)) (x (Fin.last (n + 1)))

structure FiniteClassAxioms {C : Type u} (mem : C → C → Prop)
    (pair : S mem → S mem → S mem) : Prop where
  extensionality : ∀ a b, (∀ x : S mem, mem x.val a ↔ mem x.val b) → a = b
  someSet : Nonempty (S mem)
  pairing : ∀ x y z : S mem, mem z.val (pair x y).val ↔ z = x ∨ z = y
  b1 : ∃ A : C, ∀ x y : S mem,
    mem (orderedPair pair x y).val A ↔ mem x.val y.val
  b2 : ∀ A B : C, ∃ D : C, ∀ x : S mem, mem x.val D ↔ mem x.val A ∧ mem x.val B
  b3 : ∀ A : C, ∃ D : C, ∀ x : S mem, mem x.val D ↔ ¬ mem x.val A
  b4 : ∀ A : C, ∃ D : C, ∀ x : S mem,
    mem x.val D ↔ ∃ y : S mem, mem (orderedPair pair x y).val A
  b5 : ∀ A : C, ∃ D : C, ∀ x y : S mem,
    mem (orderedPair pair x y).val D ↔ mem x.val A
  b6 : ∀ A : C, ∃ D : C, ∀ x y z : S mem,
    mem (orderedPair pair (orderedPair pair x y) z).val D ↔
      mem (orderedPair pair (orderedPair pair y z) x).val A
  b7 : ∀ A : C, ∃ D : C, ∀ x y z : S mem,
    mem (orderedPair pair (orderedPair pair x y) z).val D ↔
      mem (orderedPair pair (orderedPair pair x z) y).val A

abbrev Variable (n m : ℕ) := Fin (n + 1) ⊕ Fin m

inductive Predicative (m : ℕ) : ℕ → Type
  | member {n : ℕ} (x y : Variable n m) : Predicative m n
  | equal {n : ℕ} (x y : Variable n m) : Predicative m n
  | neg {n : ℕ} (p : Predicative m n) : Predicative m n
  | conj {n : ℕ} (p q : Predicative m n) : Predicative m n
  | existsSet {n : ℕ} (p : Predicative m (n + 1)) : Predicative m n

def value {C : Type u} {mem : C → C → Prop} {n m : ℕ}
    (x : Fin (n + 1) → S mem) (p : Fin m → C) : Variable n m → C :=
  Sum.elim (fun i => (x i).val) p

def realize {C : Type u} (mem : C → C → Prop) {m : ℕ} (p : Fin m → C) :
    {n : ℕ} → Predicative m n → (Fin (n + 1) → S mem) → Prop
  | _, .member i j, x => mem (value x p i) (value x p j)
  | _, .equal i j, x => value x p i = value x p j
  | _, .neg q, x => ¬ realize mem p q x
  | _, .conj q r, x => realize mem p q x ∧ realize mem p r x
  | _, .existsSet q, x => ∃ y : S mem, realize mem p q (Fin.snoc x y)

theorem main :
    ∀ (C : Type u) (mem : C → C → Prop) (pair : S mem → S mem → S mem),
      FiniteClassAxioms mem pair →
      ∀ (n m : ℕ) (p : Fin m → C) (φ : Predicative m n),
        ∃ A : C, ∀ x : Fin (n + 1) → S mem,
          mem (tuple pair n x).val A ↔ realize mem p φ x := by
  sorry

end OMA.S_mo_245644
