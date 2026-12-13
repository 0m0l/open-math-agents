import Mathlib

/-!
Source: https://mathoverflow.net/questions/499093

Scope: refute the proposed sufficient condition for consistent gappiness.
The witness is a finite equational variety, with an associative operation and
an element with infinitely many powers. Every algebra in the variety injects
into its actual set of subalgebras via singleton generation. In particular,
the obstruction uses no choice. The general classification is outside the scope.
-/

namespace OMA.S_mo_499093

universe u

/-- An algebra in the fixed signature with one nullary and two binary symbols. -/
structure Algebra (A : Type u) where
  zero : A
  add : A → A → A
  sup : A → A → A

/-- Terms in three variables, sufficient to state the defining equations. -/
inductive Term where
  | var (index : Fin 3)
  | zero
  | add (left right : Term)
  | sup (left right : Term)

def Term.eval {A : Type u} (M : Algebra A) (v : Fin 3 → A) : Term → A
  | .var i => v i
  | .zero => M.zero
  | .add s t => M.add (s.eval M v) (t.eval M v)
  | .sup s t => M.sup (s.eval M v) (t.eval M v)

abbrev x : Term := .var 0
abbrev y : Term := .var 1
abbrev z : Term := .var 2

/-- A monoid, a join semilattice, and the equation x ∨ (x + y) = x + y. -/
def equations : List (Term × Term) :=
  [(.add .zero x, x),
   (.add x .zero, x),
   (.add (.add x y) z, .add x (.add y z)),
   (.sup x x, x),
   (.sup x y, .sup y x),
   (.sup (.sup x y) z, .sup x (.sup y z)),
   (.sup x (.add x y), .add x y)]

def Models {A : Type u} (M : Algebra A) : Prop :=
  ∀ e ∈ equations, ∀ v : Fin 3 → A, e.1.eval M v = e.2.eval M v

/-- Subsets closed under all the operations of the same signature. -/
def Closed {A : Type u} (M : Algebra A) (S : Set A) : Prop :=
  M.zero ∈ S ∧
  (∀ x ∈ S, ∀ y ∈ S, M.add x y ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, M.sup x y ∈ S)

def Subalgebras {A : Type u} (M : Algebra A) :=
  {S : Set A // Closed M S}

def power {A : Type u} (M : Algebra A) (a : A) : ℕ → A
  | 0 => M.zero
  | n + 1 => M.add (power M a n) a

/-- The first clause gives the least subalgebra containing a; the second is
the countability implication in the question, written using actual injections. -/
def NoGap {A : Type u} (M : Algebra A) : Prop :=
  (∃ generate : A → Subalgebras M, Function.Injective generate ∧
    ∀ a, a ∈ (generate a).val ∧
      ∀ S : Subalgebras M, a ∈ S.val → (generate a).val ⊆ S.val) ∧
  ((∃ enumerate : Subalgebras M → ℕ, Function.Injective enumerate) →
    ∃ enumerate : A → ℕ, Function.Injective enumerate)

theorem main :
    (∀ (A : Type u) (M : Algebra A), Models M →
      (∀ a b c, M.add (M.add a b) c = M.add a (M.add b c)) ∧ NoGap M) ∧
    ∃ (M : Algebra ℕ) (a : ℕ), Models M ∧
      Function.Injective (power M a) ∧ (Set.range (power M a)).Infinite := by
  sorry

end OMA.S_mo_499093
