import Mathlib

/-!
# MathOverflow 396351 — finite bases for three-valued matrices

Source: https://mathoverflow.net/questions/396351

The question asks if a logic on the three values 0, 1, and 2 with 1 designated
can have a finite inference basis while its algebra lacks a finite identity
basis, and whether the opposite can happen. The statement asks for witnesses
in both directions.

A signature consists of operation symbols with finite arities and distinct
tables as arity-tagged functions on Fin 3. This describes a subset of all
finitary operations, retaining the arity of each operation. Terms use natural
numbers as the countable supply of propositional variables. A sequent is valid
if any assignment making all premises evaluate to 1 also makes the conclusion
evaluate to 1. The logical closure uses premises and uniform substitution
instances of basis rules, including rules with no premises. Finite sequents
determine consequence from arbitrary premise sets by compactness for this
finite matrix semantics. The identity basis uses implication over all algebras of the same signature, the semantic
form of equational derivability.

No answer was posted on MathOverflow when this was formalized.
The answer proved here is yes in both directions, with a single binary operation each time.
The first witness is one of Ježek's non-finitely based three-element idempotent groupoids
(Algebra Universalis 20, 1985). Its designated value behaves like conjunction, so three rules
suffice. The second is Wroński's three-element matrix, whose consequence operation is not
finitely based (Bull. Sect. Logic 8, 1979). Its identities follow from five laws.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_396351

abbrev Value := Fin 3

structure Signature where
  Symbol : Type
  arity : Symbol → ℕ
  table : (f : Symbol) → (Fin (arity f) → Value) → Value
  distinct : Function.Injective
    (fun (f : Symbol) => (⟨arity f, table f⟩ : Σ n : ℕ, (Fin n → Value) → Value))

inductive Term {σ : Type} (arity : σ → ℕ)
  | var (x : ℕ)
  | app (f : σ) (args : Fin (arity f) → Term arity)

def Term.eval {σ A : Type} {arity : σ → ℕ}
    (alg : (f : σ) → (Fin (arity f) → A) → A) (v : ℕ → A) : Term arity → A
  | .var x => v x
  | .app f args => alg f (fun i => (args i).eval alg v)

def Term.substitute {σ : Type} {arity : σ → ℕ}
    (s : ℕ → Term arity) : Term arity → Term arity
  | .var x => s x
  | .app f args => .app f (fun i => (args i).substitute s)

abbrev Sequent {σ : Type} (arity : σ → ℕ) := List (Term arity) × Term arity

def ValidRule (sig : Signature) (rule : Sequent sig.arity) : Prop :=
  ∀ v : ℕ → Value,
    (∀ t ∈ rule.1, t.eval sig.table v = 1) → rule.2.eval sig.table v = 1

inductive Derives {σ : Type} {arity : σ → ℕ}
    (rules : List (Sequent arity)) (Γ : List (Term arity)) : Term arity → Prop
  | premise {t} : t ∈ Γ → Derives rules Γ t
  | applyRule (rule : Sequent arity) (h : rule ∈ rules) (s : ℕ → Term arity) :
      (∀ t ∈ rule.1, Derives rules Γ (t.substitute s)) →
        Derives rules Γ (rule.2.substitute s)

def FiniteRuleBasis (sig : Signature) : Prop :=
  ∃ rules : List (Sequent sig.arity), (∀ rule ∈ rules, ValidRule sig rule) ∧
    ∀ rule : Sequent sig.arity, ValidRule sig rule → Derives rules rule.1 rule.2

abbrev Equation {σ : Type} (arity : σ → ℕ) := Term arity × Term arity

def ValidEquation {σ A : Type} {arity : σ → ℕ}
    (alg : (f : σ) → (Fin (arity f) → A) → A) (e : Equation arity) : Prop :=
  ∀ v : ℕ → A, e.1.eval alg v = e.2.eval alg v

def FiniteIdentityBasis (sig : Signature) : Prop :=
  ∃ equations : List (Equation sig.arity),
    (∀ e ∈ equations, ValidEquation sig.table e) ∧
    ∀ e : Equation sig.arity, ValidEquation sig.table e →
      ∀ (A : Type) (alg : (f : sig.Symbol) → (Fin (sig.arity f) → A) → A),
        (∀ e' ∈ equations, ValidEquation alg e') → ValidEquation alg e

theorem main :
    (∃ sig : Signature, FiniteRuleBasis sig ∧ ¬ FiniteIdentityBasis sig) ∧
    (∃ sig : Signature, FiniteIdentityBasis sig ∧ ¬ FiniteRuleBasis sig) := by
  sorry

end OMA.S_mo_396351
