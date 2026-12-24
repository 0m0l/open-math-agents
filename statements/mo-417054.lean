import Mathlib

namespace OMA.S_mo_417054
namespace Tower

inductive Rel where
  | below | form | sub | truth

abbrev ar : Rel → ℕ
  | .below => 2
  | .form => 1
  | .sub => 3
  | .truth => 2

abbrev Str (A : Type*) := (r : Rel) → (Fin (ar r) → A) → Prop

abbrev args : Option Rel → ℕ
  | none => 2
  | some r => ar r

/-- First-order syntax with de Bruijn indices. A missing symbol means
equality. Each missing argument leaves a slot for a parameter or x. -/
inductive Shape : ℕ → Type where
  | atom {n} (r : Option Rel) (t : Fin (args r) → Option (Fin n)) : Shape n
  | neg {n} (p : Shape n) : Shape n
  | conj {n} (p q : Shape n) : Shape n
  | ex {n} (p : Shape (n+1)) : Shape n

def Slot : {n : ℕ} → Shape n → Type
  | _, .atom _ t => {i // t i = none}
  | _, .neg p => Slot p
  | _, .conj p q => Sum (Slot p) (Slot q)
  | _, .ex p => Slot p

variable {A : Type*}

def atomVal (R : Str A) : (r : Option Rel) → (Fin (args r) → A) → Prop
  | none, a => a 0 = a 1
  | some r, a => R r a

def fill {n : ℕ} {r : Option Rel} (t : Fin (args r) → Option (Fin n))
    (v : {i // t i = none} → A) (b : Fin n → A) (i : Fin (args r)) : A :=
  match h : t i with
  | none => v ⟨i,h⟩
  | some j => b j

def Sat (R : Str A) : {n : ℕ} → (p : Shape n) → (Slot p → A) → (Fin n → A) → Prop
  | _, .atom r t, v, b => atomVal R r (fill t v b)
  | _, .neg p, v, b => ¬ Sat R p v b
  | _, .conj p q, v, b => Sat R p (fun i => v (.inl i)) b ∧ Sat R q (fun i => v (.inr i)) b
  | _, .ex p, v, b => ∃ a, Sat R p v (Fin.cons a b)

abbrev Formula (M : Type*) := Σ p : Shape 0, Slot p → Option M

def substX (f : Formula A) (a : A) : Formula A :=
  ⟨f.1, fun i => some ((f.2 i).getD a)⟩

def TrueSentence (R : Str A) (f : Formula A) : Prop :=
  ∃ v : Slot f.1 → A, (∀ i, f.2 i = some (v i)) ∧ Sat R f.1 v Fin.elim0

def guardX (R : Str A) (b : A) : (r : Rel) → (Fin (ar r) → A) → Prop
  | .truth, u => R .below ![u 0, b]
  | _, _ => True

/-- First-order interpretation with parameter b. Take the tagged sum of
the whole domain and the definable form predicate. Tags are encoded by
equal/unequal auxiliary coordinates ignored within each sort. -/
def Interprets (R : Str A) : Prop :=
  ∃ (b : A) (h : A ≃ A) (e : Formula A → A),
    Function.Injective e ∧
    (∀ y, R .form ![y] ↔ ∃ f, e f = y) ∧
    (∀ r (v : Fin (ar r) → A), R r v ↔
      R r (h ∘ v) ∧ guardX R b r (h ∘ v)) ∧
    (∀ f a g, R .sub ![e f, h a, e g] ↔ substX f a = g) ∧
    (∀ f, R .truth ![b, e f] ↔ TrueSentence R f)

end Tower

open Tower

theorem main : ∃ (A : Type) (_ : Nontrivial A) (R : Str A), Interprets R := by sorry

end OMA.S_mo_417054
