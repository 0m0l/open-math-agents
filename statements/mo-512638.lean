import Mathlib.ModelTheory.Semantics

/-!
# The finitary partition principle and choice for finite sets

Guozhen Shen asks whether the two principles are equivalent over ZF.
We quantify over models of ZF in the language of membership. The partitions,
finite sets, and graphs of functions in both principles belong to the model.
The injection may send a block to any element of the underlying set.
Only the choice function must select an element of each of its arguments.

Source: https://mathoverflow.net/questions/512638
Formalization: accorneroluca, with Codex (gpt-6).
-/

namespace OMA.S_mo_512638

open FirstOrder

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language := ⟨fun _ => Empty, MembershipSymbol⟩

variable {M : Type*}

def holds {k : ℕ} (e : M → M → Prop) (φ : setLanguage.Formula (Fin k))
    (assignment : Fin k → M) : Prop :=
  letI : setLanguage.Structure M := {
    funMap := fun {_} f => nomatch f
    RelMap := fun {_} r => match r with
      | MembershipSymbol.mem => fun args => e (args 0) (args 1) }
  φ.Realize assignment

def emptySet (e : M → M → Prop) (a : M) : Prop := ∀ x, ¬ e x a

def subset (e : M → M → Prop) (a b : M) : Prop := ∀ x, e x a → e x b

def pairSet (e : M → M → Prop) (p a b : M) : Prop :=
  ∀ x, e x p ↔ x = a ∨ x = b

def adjoin (e : M → M → Prop) (result a x : M) : Prop :=
  ∀ z, e z result ↔ e z a ∨ z = x

/-- Separation and replacement range over all first-order formulas with
arbitrarily many parameters. The first free slots hold the input and, for
replacement, the output. -/
structure IsZF (e : M → M → Prop) : Prop where
  extensionality : ∀ a b, (∀ x, e x a ↔ e x b) → a = b
  empty : ∃ a, emptySet e a
  pairing : ∀ a b, ∃ p, pairSet e p a b
  union : ∀ a, ∃ u, ∀ x, e x u ↔ ∃ b, e b a ∧ e x b
  power : ∀ a, ∃ p, ∀ x, e x p ↔ subset e x a
  infinity : ∃ i, (∃ z, emptySet e z ∧ e z i) ∧
    ∀ x, e x i → ∃ s, adjoin e s x x ∧ e s i
  foundation : ∀ a, (∃ x, e x a) → ∃ b, e b a ∧ ∀ x, e x a → ¬ e x b
  separation : ∀ (k : ℕ) (φ : setLanguage.Formula (Fin (k + 1)))
    (params : Fin k → M) (a : M), ∃ b, ∀ x,
      e x b ↔ e x a ∧ holds e φ (Fin.cases x params)
  replacement : ∀ (k : ℕ) (φ : setLanguage.Formula (Fin (k + 2)))
    (params : Fin k → M) (a : M),
    (∀ x, e x a → ∃! y, holds e φ (Fin.cases x (Fin.cases y params))) →
    ∃ b, ∀ y, e y b ↔ ∃ x, e x a ∧ holds e φ (Fin.cases x (Fin.cases y params))

/-- Kuratowski finiteness inside the model: every family of subsets
containing the empty set and closed under adjoining elements contains a. -/
def internallyFinite (e : M → M → Prop) (a : M) : Prop :=
  ∀ family, (∀ s, e s family → subset e s a) →
    (∃ z, emptySet e z ∧ e z family) →
    (∀ s x, e s family → e x a → ∃ t, adjoin e t s x ∧ e t family) →
    e a family

/-- The model's ordered pair is {{x}, {x,y}}. -/
def orderedPair (e : M → M → Prop) (p x y : M) : Prop :=
  ∃ s t, pairSet e s x x ∧ pairSet e t x y ∧ pairSet e p s t

def entry (e : M → M → Prop) (g x y : M) : Prop :=
  ∃ p, e p g ∧ orderedPair e p x y

/-- An internal graph with exactly the specified domain. Each pair obeys
the given restriction on its input and output. -/
def graphOn (e : M → M → Prop) (g d : M) (allowed : M → M → Prop) : Prop :=
  (∀ p, e p g → ∃ x y, e x d ∧ orderedPair e p x y ∧ allowed x y) ∧
  ∀ x, e x d → ∃! y, entry e g x y

def finitaryPartition (e : M → M → Prop) (a p : M) : Prop :=
  (∀ b, e b p → subset e b a ∧ (∃ x, e x b) ∧ internallyFinite e b) ∧
  ∀ x, e x a → ∃! b, e b p ∧ e x b

def finitaryPartitionPrinciple (e : M → M → Prop) : Prop :=
  ∀ a p, finitaryPartition e a p →
    ∃ g, graphOn e g p (fun _ y => e y a) ∧
      ∀ x x' y, entry e g x y → entry e g x' y → x = x'

/-- It suffices to take a set of nonempty finite sets. For an indexed family,
compose its indexing function with a choice function on its range. -/
def finiteSetChoice (e : M → M → Prop) : Prop :=
  ∀ family, (∀ b, e b family → (∃ x, e x b) ∧ internallyFinite e b) →
    ∃ g, graphOn e g family (fun b x => e x b)

theorem main : ∀ (M : Type*) (_ : Nonempty M) (e : M → M → Prop),
    IsZF e → (finitaryPartitionPrinciple e ↔ finiteSetChoice e) := by
  sorry

end OMA.S_mo_512638
