import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Which sentences are 'irreducibly' self-referential over PA?

Source: https://mathoverflow.net/questions/417499

A sentence `φ` in the first-order language of Peano arithmetic `{0, S, +, *}` is called
*irreducibly self-referential* over `PA` if there exists a unary formula `χ(x₀)` such that for
every sentence `ψ`, the three conditions
1. `PA ⊢ φ ↔ ψ`,
2. `PA ⊢ ψ ↔ χ(⌜ψ⌝)`, and
3. `PA ⊢ χ(⌜ψ⌝) ↔ φ`
are pairwise equivalent (where `⌜ψ⌝` denotes the standard numeral of the Gödel code of `ψ`).

The question asks to determine which sentences of `PA` are irreducibly self-referential over `PA`
(in particular, whether every sentence is, only the `PA`-decidable sentences are, or whether this
property non-trivially divides the `PA`-independent sentences). Every sentence of first-order
Peano arithmetic is irreducibly self-referential over `PA`.
-/

namespace OMA.S_mo_417499

/-- Terms in the first-order language of Peano arithmetic `{0, S, +, *}`. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- Formulas in the first-order language of Peano arithmetic. -/
inductive Formula : Type
  | bot : Formula
  | eq : Term → Term → Formula
  | imp : Formula → Formula → Formula
  | all : ℕ → Formula → Formula

/-- Negation `¬ φ`, defined as `φ → ⊥`. -/
def Formula.neg (φ : Formula) : Formula :=
  φ.imp .bot

/-- Conjunction `φ ∧ ψ`, defined as `¬ (φ → ¬ ψ)`. -/
def Formula.and (φ ψ : Formula) : Formula :=
  (φ.imp ψ.neg).neg

/-- Biconditional `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def Formula.iff (φ ψ : Formula) : Formula :=
  (φ.imp ψ).and (ψ.imp φ)

/-- The standard numeral `Sⁿ(0)` representing `n : ℕ`. -/
def numeral : ℕ → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- The finite set of variables occurring in a term. -/
def Term.vars : Term → Finset ℕ
  | .var x => {x}
  | .zero => ∅
  | .succ t => t.vars
  | .add t₁ t₂ => t₁.vars ∪ t₂.vars
  | .mul t₁ t₂ => t₁.vars ∪ t₂.vars

/-- The finite set of free variables of a formula. -/
def Formula.freeVars : Formula → Finset ℕ
  | .bot => ∅
  | .eq t₁ t₂ => t₁.vars ∪ t₂.vars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars.erase x

/-- A formula is a sentence if it has no free variables. -/
def Formula.IsSentence (φ : Formula) : Prop :=
  φ.freeVars = ∅

/-- A formula is a unary formula `χ(x₀)` if its only possible free variable is `x₀`. -/
def Formula.IsUnaryFormula (χ : Formula) : Prop :=
  χ.freeVars ⊆ {0}

/-- Substitution of a term `u` for the variable `x` in a term. -/
def Term.subst (t : Term) (x : ℕ) (u : Term) : Term :=
  match t with
  | .var y => if y = x then u else .var y
  | .zero => .zero
  | .succ t₁ => .succ (t₁.subst x u)
  | .add t₁ t₂ => .add (t₁.subst x u) (t₂.subst x u)
  | .mul t₁ t₂ => .mul (t₁.subst x u) (t₂.subst x u)

/-- Substitution of a term `u` for free occurrences of the variable `x` in a formula. -/
def Formula.subst (φ : Formula) (x : ℕ) (u : Term) : Formula :=
  match φ with
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.subst x u) (t₂.subst x u)
  | .imp φ₁ φ₂ => .imp (φ₁.subst x u) (φ₂.subst x u)
  | .all y ψ => if y = x then .all y ψ else .all y (ψ.subst x u)

/-- Standard capture-freeness predicate: `u` is free for `x` in `φ`. -/
def Formula.Substitutable (φ : Formula) (x : ℕ) (u : Term) : Prop :=
  match φ with
  | .bot => True
  | .eq _ _ => True
  | .imp φ₁ φ₂ => φ₁.Substitutable x u ∧ φ₂.Substitutable x u
  | .all y ψ => y = x ∨ x ∉ ψ.freeVars ∨ (y ∉ u.vars ∧ ψ.Substitutable x u)

/-- Standard injective primitive-recursive Gödel numbering of arithmetic terms. -/
def Term.code : Term → ℕ
  | .var x => Nat.pair 0 x
  | .zero => Nat.pair 1 0
  | .succ t => Nat.pair 2 t.code
  | .add t₁ t₂ => Nat.pair 3 (Nat.pair t₁.code t₂.code)
  | .mul t₁ t₂ => Nat.pair 4 (Nat.pair t₁.code t₂.code)

/-- Standard injective primitive-recursive Gödel numbering of arithmetic formulas. -/
def Formula.code : Formula → ℕ
  | .bot => Nat.pair 0 0
  | .eq t₁ t₂ => Nat.pair 1 (Nat.pair t₁.code t₂.code)
  | .imp φ ψ => Nat.pair 2 (Nat.pair φ.code ψ.code)
  | .all x φ => Nat.pair 3 (Nat.pair x φ.code)

/-- Provability in first-order Peano arithmetic `PA` (classical first-order logic with equality,
the successor, addition, and multiplication axioms, and the full first-order induction schema). -/
inductive PAProves : Formula → Prop
  | propK (φ ψ : Formula) : PAProves (φ.imp (ψ.imp φ))
  | propS (φ ψ θ : Formula) :
      PAProves ((φ.imp (ψ.imp θ)).imp ((φ.imp ψ).imp (φ.imp θ)))
  | dne (φ : Formula) : PAProves (φ.neg.neg.imp φ)
  | allElim (x : ℕ) (φ : Formula) (t : Term) :
      φ.Substitutable x t → PAProves ((Formula.all x φ).imp (φ.subst x t))
  | allImp (x : ℕ) (φ ψ : Formula) :
      PAProves ((Formula.all x (φ.imp ψ)).imp ((Formula.all x φ).imp (Formula.all x ψ)))
  | allIntro (x : ℕ) (φ : Formula) :
      x ∉ φ.freeVars → PAProves (φ.imp (.all x φ))
  | eqRefl (t : Term) : PAProves (.eq t t)
  | eqSubst (x : ℕ) (φ : Formula) (t₁ t₂ : Term) :
      φ.Substitutable x t₁ → φ.Substitutable x t₂ →
      PAProves ((Formula.eq t₁ t₂).imp ((φ.subst x t₁).imp (φ.subst x t₂)))
  | succNeZero : PAProves (.all 0 ((Formula.eq (.succ (.var 0)) .zero).neg))
  | succInj :
      PAProves (.all 0 (.all 1
        ((Formula.eq (.succ (.var 0)) (.succ (.var 1))).imp (.eq (.var 0) (.var 1)))))
  | addZero : PAProves (.all 0 (.eq (.add (.var 0) .zero) (.var 0)))
  | addSucc :
      PAProves (.all 0 (.all 1
        (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))))
  | mulZero : PAProves (.all 0 (.eq (.mul (.var 0) .zero) .zero))
  | mulSucc :
      PAProves (.all 0 (.all 1
        (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))))
  | induction (x : ℕ) (φ : Formula) :
      PAProves ((φ.subst x .zero).imp
        ((Formula.all x (φ.imp (φ.subst x (.succ (.var x))))).imp (.all x φ)))
  | mp {φ ψ : Formula} : PAProves (φ.imp ψ) → PAProves φ → PAProves ψ
  | gen (x : ℕ) {φ : Formula} : PAProves φ → PAProves (.all x φ)

/-- A sentence `φ` is irreducibly self-referential over `PA` if there is a unary formula `χ(x₀)`
such that for every sentence `ψ`, the three conditions `PA ⊢ φ ↔ ψ`, `PA ⊢ ψ ↔ χ(⌜ψ⌝)`, and
`PA ⊢ χ(⌜ψ⌝) ↔ φ` are pairwise equivalent. -/
def IsIrreduciblySelfReferential (φ : Formula) : Prop :=
  ∃ χ : Formula, χ.IsUnaryFormula ∧
    ∀ ψ : Formula, ψ.IsSentence →
      (PAProves (φ.iff ψ) ↔ PAProves (ψ.iff (χ.subst 0 (numeral ψ.code)))) ∧
      (PAProves (ψ.iff (χ.subst 0 (numeral ψ.code))) ↔
        PAProves ((χ.subst 0 (numeral ψ.code)).iff φ))

/-- Every sentence in the first-order language of Peano arithmetic is irreducibly
self-referential over `PA`. -/
theorem main : ∀ φ : Formula, φ.IsSentence → IsIrreduciblySelfReferential φ := by
  sorry

end OMA.S_mo_417499
