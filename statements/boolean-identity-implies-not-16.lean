import Mathlib

/-!
# A single Boolean identity of weight at most 16 in implication and negation

Source: https://fitelson.org/new_shortest_single_axioms.pdf (Fitelson and Walsh, §2)
Credit: @TheBeems
-/

namespace OMA.S_boolean_identity_implies_not_16

inductive Formula where
  | atom : ℕ → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula

def weight : Formula → ℕ
  | .atom _ => 1
  | .neg p => 1 + weight p
  | .imp p q => 1 + weight p + weight q

def evalBool (v : ℕ → Bool) : Formula → Bool
  | .atom i => v i
  | .neg p => !(evalBool v p)
  | .imp p q => (!(evalBool v p)) || evalBool v q

def valid (p q : Formula) : Prop :=
  ∀ v : ℕ → Bool, evalBool v p = evalBool v q

def replaceAtoms (σ : ℕ → Formula) : Formula → Formula
  | .atom i => σ i
  | .neg p => .neg (replaceAtoms σ p)
  | .imp p q => .imp (replaceAtoms σ p) (replaceAtoms σ q)

/-- Equational derivability from the sole identity lhs = rhs. -/
inductive Derives (lhs rhs : Formula) : Formula → Formula → Prop where
  | givenEq : Derives lhs rhs lhs rhs
  | refl (p : Formula) : Derives lhs rhs p p
  | symm {p q} : Derives lhs rhs p q → Derives lhs rhs q p
  | trans {p q r} : Derives lhs rhs p q → Derives lhs rhs q r → Derives lhs rhs p r
  | subst (σ : ℕ → Formula) {p q} :
      Derives lhs rhs p q → Derives lhs rhs (replaceAtoms σ p) (replaceAtoms σ q)
  | negCongr {p q} : Derives lhs rhs p q → Derives lhs rhs (.neg p) (.neg q)
  | impCongr {p q r s} : Derives lhs rhs p q → Derives lhs rhs r s →
      Derives lhs rhs (.imp p r) (.imp q s)

/-- The extra two symbols are the equality sign and the variable on the right. -/
theorem main :
    ∃ (t : Formula) (x : ℕ), weight t + 2 ≤ 16 ∧ valid t (.atom x) ∧
      ∀ p q : Formula, valid p q → Derives t (.atom x) p q := by
  sorry

end OMA.S_boolean_identity_implies_not_16
