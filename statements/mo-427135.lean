import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.ModularLattice
import Mathlib.Tactic.DeriveCountable

namespace OMA.S_mo_427135

/-- Terms in a language with one binary operation and no constants. -/
inductive BTerm (α : Type) where
  | var : α → BTerm α
  | mul : BTerm α → BTerm α → BTerm α
  deriving Countable

namespace BTerm

def eval {α β : Type} (op : β → β → β) (a : α → β) : BTerm α → β
  | var x => a x
  | mul l r => op (eval op a l) (eval op a r)

def relabel {α β : Type} (f : α → β) : BTerm α → BTerm β
  | var x => var (f x)
  | mul l r => mul (relabel f l) (relabel f r)

def leaves {α : Type} : BTerm α → List α
  | var x => [x]
  | mul l r => leaves l ++ leaves r

end BTerm

/-- A universally quantified equation in a magma. -/
def Holds {α β : Type} (op : β → β → β) (s t : BTerm α) : Prop :=
  ∀ a : α → β, BTerm.eval op a s = BTerm.eval op a t

/-- The right-hand ultrafilter is the outer limit, as in the question. -/
def beta {α : Type} (op : α → α → α) (p q : Ultrafilter α) : Ultrafilter α :=
  q.bind (fun b => p.map (fun a => op a b))

def Preserved (s t : BTerm ℕ) : Prop :=
  ∀ op : ℕ → ℕ → ℕ, Holds op s t → Holds (beta op) s t

/-- Give the occurrences on both sides fresh names according to one common order.
An occurrence can be shared between the two sides only if its original variable agrees.
The resulting equation must follow in ordinary magmas on the natural numbers. -/
def Criterion (s t : BTerm ℕ) : Prop :=
  ∃ u v : BTerm (ℕ × ℕ), u.relabel Prod.snd = s ∧ v.relabel Prod.snd = t ∧
    u.leaves.Pairwise (fun a b => a.1 > b.1) ∧
    v.leaves.Pairwise (fun a b => a.1 > b.1) ∧
    (∀ op : ℕ → ℕ → ℕ, Holds op s t → Holds op u v)

/-- Classification of the preserved equations, with nonmodularity of the additive examples. -/
theorem main : (∀ s t : BTerm ℕ, Preserved s t ↔ Criterion s t) ∧
    (letI : Mul (Ultrafilter ℕ) := ⟨beta (· + ·)⟩;
      ¬ IsModularLattice (Con (Ultrafilter ℕ))) ∧
    (letI : Mul (Ultrafilter ℤ) := ⟨beta (· + ·)⟩;
      ¬ IsModularLattice (Con (Ultrafilter ℤ))) := by sorry

end OMA.S_mo_427135
