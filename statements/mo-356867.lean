import Mathlib

namespace OMA.S_mo_356867

/- A concrete example for MO 356867. Finite relational vocabulary with one
distinguished unary predicate. Smallness controls the number of possible
reducts, not the size of the models or the number of expansion axioms.

For example, take the two-sorted incidence structure of natural numbers
and subsets of naturals, with zero and successor on the number sort
(all coded by finitely many relations). One base sentence specifies the
standard number sort by requiring every number to be a finite successor
of zero, and requires exactly one set of each membership pattern by a
conjunction over all subsets of naturals. This fixes the reduct up to
isomorphism. For each pattern r, a separate universal implication can
prescribe P or its negation on the element of pattern r. These continuum
many independent constraints are allowed, as are finite disjunctions
coupling the choices. The compactness argument does not require that the
reduct be countable, rigid or explicitly presented. -/
namespace LocalLogic

structure Sig where
  size : ℕ
  ar : Fin size → ℕ

structure Red (L : Sig) where
  D : Type
  inhabited : Nonempty D
  rel : (r : Fin L.size) → (Fin (L.ar r) → D) → Prop

variable {L : Sig} {n : ℕ}

/-- L_{∞,ω}(Q), with small index types for conjunctions and finite contexts.
Q means "there are uncountably many". -/
inductive F (L : Sig) : ℕ → Type 1
  | eq {n : ℕ} (i j : Fin n) : F L n
  | atom {n : ℕ} (r : Fin L.size) (t : Fin (L.ar r) → Fin n) : F L n
  | pred {n : ℕ} (i : Fin n) : F L n
  | neg {n : ℕ} (p : F L n) : F L n
  | disj {n : ℕ} (p q : F L n) : F L n
  | conj {n : ℕ} (I : Type) (p : I → F L n) : F L n
  | all {n : ℕ} (p : F L (n+1)) : F L n
  | unc {n : ℕ} (p : F L (n+1)) : F L n

def eval (M : Red L) (P : M.D → Bool) :
    {n : ℕ} → F L n → (Fin n → M.D) → Prop
  | _, .eq i j, a => a i = a j
  | _, .atom r t, a => M.rel r (a ∘ t)
  | _, .pred i, a => P (a i) = true
  | _, .neg p, a => ¬ eval M P p a
  | _, .disj p q, a => eval M P p a ∨ eval M P q a
  | _, .conj I p, a => ∀ i : I, eval M P (p i) a
  | _, .all p, a => ∀ x : M.D, eval M P p (Fin.cons x a)
  | _, .unc p, a => ¬ {x : M.D | eval M P p (Fin.cons x a)}.Countable

def holds (M : Red L) (P : M.D → Bool) (p : F L 0) := eval M P p Fin.elim0

def Sat (T : Set (F L 0)) := ∃ (M : Red L) (P : M.D → Bool), ∀ p ∈ T, holds M P p

/-- The ordinary fragment permits even uncountable conjunctions, so in
particular includes every L_{ω₁,ω} sentence with its usual semantics. -/
def Ordinary : {n : ℕ} → F L n → Prop
  | _, .neg p => Ordinary p
  | _, .disj p q => Ordinary p ∧ Ordinary q
  | _, .conj I p => ∀ i : I, Ordinary (p i)
  | _, .all p => Ordinary p
  | _, .unc _ => False
  | _, _ => True

/-- Arbitrary formulas independent of the new relation may be used as guards. -/
def Guard (p : F L n) := ∀ (M : Red L) (a : Fin n → M.D) (P R : M.D → Bool),
  eval M P p a ↔ eval M R p a

inductive Constraint : {n : ℕ} → F L n → Prop
  | guard {n : ℕ} {p : F L n} (h : Guard p) : Constraint p
  | pos {n : ℕ} (i : Fin n) : Constraint (.pred i)
  | neg {n : ℕ} (i : Fin n) : Constraint (.neg (.pred i))
  | disj {n : ℕ} {p q : F L n} : Constraint p → Constraint q → Constraint (.disj p q)
  | conj {n : ℕ} {I : Type} {p : I → F L n} :
      (∀ i, Constraint (p i)) → Constraint (.conj I p)
  | all {n : ℕ} {p : F L (n+1)} : Constraint p → Constraint (.all p)

def Iso (M N : Red L) := ∃ e : M.D ≃ N.D, ∀ r t, M.rel r t ↔ N.rel r (e ∘ t)

/-- One member bounds the reduct spectrum up to isomorphism. -/
def SmallTheory (T : Set (F L 0)) (I : Type 1) :=
  (∀ p ∈ T, Constraint p) ∧ ∃ b ∈ T, ∃ A : I → Red L,
    ∀ (M : Red L) (P : M.D → Bool), holds M P b → ∃ i, Iso (A i) M

def StrictlyStronger (L : Sig) := ∃ p : F L 0, ∀ q : F L 0, Ordinary q →
  ¬ ∀ (M : Red L) (P : M.D → Bool), holds M P p ↔ holds M P q

def LocalCompactness (L : Sig) := ∀ (I : Type 1) [Countable I] (T : Set (F L 0)),
  SmallTheory T I →
  (∀ D ⊆ T, D.Countable → (Finite I → D.Finite) → Sat D) → Sat T

end LocalLogic

open LocalLogic

theorem main : ∀ L : Sig, StrictlyStronger L ∧ LocalCompactness L := by sorry

end OMA.S_mo_356867
