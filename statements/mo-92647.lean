import Mathlib

/-!
# Power classes in Ackermann set theory

Source: https://mathoverflow.net/questions/92647

The language has a membership relation and a distinguished class `V` of all
sets. In the set comprehension schema the defining formula is in the pure
membership language and every parameter denotes a set. Class comprehension
allows `V` and arbitrary class parameters, but collects only sets.

The two models give both sides of the independence question in the Lean
metatheory. In particular, failure of a power class is possible in a model
of the original theory with Foundation, and it cannot be forced by that theory.
-/

namespace OMA.S_mo_92647

/-- Formulas with `n` free variable slots in the pure membership language.
Joint denial and existential quantification generate the logical operations. -/
inductive MemFormula : ℕ → Type
  | equal {n} (i j : Fin n) : MemFormula n
  | member {n} (i j : Fin n) : MemFormula n
  | nor {n} (p q : MemFormula n) : MemFormula n
  | ex {n} (p : MemFormula (n + 1)) : MemFormula n

def MemFormula.realize {C : Type*} (r : C → C → Prop) :
    {n : ℕ} → MemFormula n → (Fin n → C) → Prop
  | _, .equal i j, a => a i = a j
  | _, .member i j, a => r (a i) (a j)
  | _, .nor p q, a => ¬ (p.realize r a ∨ q.realize r a)
  | _, .ex p, a => ∃ x, p.realize r (Fin.cons x a)

def Subclass {C : Type*} (r : C → C → Prop) (x y : C) : Prop :=
  ∀ z, r z x → r z y

/-- The four Ackermann principles, with well-founded membership for Foundation. -/
structure Ackermann {C : Type*} (r : C → C → Prop) (V : C) : Prop where
  extensionality : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  completeness : ∀ x, r x V → ∀ y, (r y x ∨ Subclass r y x) → r y V
  classComprehension : ∀ n (p : MemFormula (n + 2)) (a : Fin n → C),
    ∃ y, ∀ x, r x y ↔ r x V ∧ p.realize r (Fin.cons x (Fin.cons V a))
  setComprehension : ∀ n (p : MemFormula (n + 1)) (a : Fin n → C),
    (∀ i, r (a i) V) → (∀ x, p.realize r (Fin.cons x a) → r x V) →
    ∃ y, r y V ∧ ∀ x, r x y ↔ p.realize r (Fin.cons x a)
  foundation : WellFounded r

/-- A power class contains every subclass, including any proper subclasses. -/
def HasPower {C : Type*} (r : C → C → Prop) (x : C) : Prop :=
  ∃ y, ∀ z, r z y ↔ Subclass r z x

theorem main :
    (∃ (C : Type 1) (r : C → C → Prop) (V : C),
      Ackermann r V ∧ ∀ x, HasPower r x) ∧
    (∃ (C : Type 1) (r : C → C → Prop) (V : C),
      Ackermann r V ∧ HasPower r V ∧ ∃ x, ¬ r x V ∧ ¬ HasPower r x) := by
  sorry

end OMA.S_mo_92647
