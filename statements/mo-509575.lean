import Mathlib

/-!
https://mathoverflow.net/questions/509575 asks whether replacing unique
bounded comprehension by existence preserves synonymy with the theory in
question 484444. The two sorts form one disjoint union, with a predicate for
the numbers and its complement for the sets. Membership is typed. The
cardinality function is extended by the identity on numbers as a canonical
encoding of a function defined only on sets. The order is defined by proper
inclusion as in the question. Comprehension ranges over finite first-order
formulas with parameters. Synonymy is mutual explicit definability on the
same underlying domain: parameter-free formulas define each primitive in
either direction and recover the original structure in both round trips.
Even the sort predicate is allowed to be redefined. The question has no
posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_509575

structure Str (D : Type) where
  num : D → Prop
  mem : D → D → Prop
  size : D → D

inductive F : Type → Type 1 where
  | eq {V} (x y : V) : F V
  | num {V} (x : V) : F V
  | mem {V} (x X : V) : F V
  | size {V} (X n : V) : F V
  | neg {V} (p : F V) : F V
  | conj {V} (p q : F V) : F V
  | ex {V} (p : F (Option V)) : F V

def env {V D : Type} (x : D) (v : V → D) (i : Option V) := i.elim x v

def eval {D : Type} (M : Str D) : {V : Type} → F V → (V → D) → Prop
  | _, .eq x y, v => v x = v y
  | _, .num x, v => M.num (v x)
  | _, .mem x X, v => M.mem (v x) (v X)
  | _, .size X n, v => M.size (v X) = v n
  | _, .neg p, v => ¬ eval M p v
  | _, .conj p q, v => eval M p v ∧ eval M q v
  | _, .ex p, v => ∃ x, eval M p (env x v)

def Proper {D} (M : Str D) (Y X : D) :=
  (∀ y, M.mem y Y → M.mem y X) ∧ ∃ y, M.mem y X ∧ ¬M.mem y Y

def Lt {D} (M : Str D) (a b : D) :=
  ∃ Y X, ¬M.num Y ∧ ¬M.num X ∧ Proper M Y X ∧ M.size Y = a ∧ M.size X = b

def Le {D} (M : Str D) (a b : D) := a = b ∨ Lt M a b

def Cut {D} (M : Str D) (n : D) (p : F (Option D)) (X : D) :=
  ¬M.num X ∧ ∀ y, M.mem y X ↔ M.num y ∧ ¬ Lt M n y ∧ eval M p (env y id)

structure Models {D : Type} (unique : Bool) (M : Str D) : Prop where
  inhabitedNum : ∃ n, M.num n
  typed : ∀ x X, M.mem x X → M.num x ∧ ¬M.num X
  sizeType : ∀ X, M.num (M.size X)
  sizeOnNum : ∀ n, M.num n → M.size n = n
  numbers : ∀ n, M.num n → ∃ X, ¬M.num X ∧ M.size X = n
  comprehension : ∀ n, M.num n → ∀ p, ∃ X, Cut M n p X ∧
    (unique = true → ∀ Y, Cut M n p Y → Y = X)
  irreflexive : ∀ n, ¬ Lt M n n
  actuation : ∀ X a, ¬M.num X → Lt M a (M.size X) →
    ∃ Y, ¬M.num Y ∧ Proper M Y X ∧ M.size Y = a
  order : ∀ X, (∃ x, M.mem x X) → ∃ y, M.mem y X ∧ ∀ z, M.mem z X → Le M y z

structure View where
  numbers : F Unit
  members : F Bool
  sizes : F Bool

def Defines {D} (v : View) (M N : Str D) :=
  (∀ x, N.num x ↔ eval M v.numbers (fun _ => x)) ∧
  (∀ x y, N.mem x y ↔ eval M v.members (fun b => if b then y else x)) ∧
  (∀ x y, N.size x = y ↔ eval M v.sizes (fun b => if b then y else x))

def synonymous : Prop :=
  ∃ u v : View,
    (∀ (D : Type) (M : Str D), Models false M →
      ∃ N, Models true N ∧ Defines u M N ∧ Defines v N M) ∧
    (∀ (D : Type) (N : Str D), Models true N →
      ∃ M, Models false M ∧ Defines v N M ∧ Defines u M N)

theorem main : synonymous := by
  sorry

end OMA.S_mo_509575
