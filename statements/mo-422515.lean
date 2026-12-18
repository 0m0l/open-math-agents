import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic

/-!
# What does full higher-order semantics require of the metatheory?

Source: https://mathoverflow.net/questions/422515 (H.C Manu)
Credit: @samuelkahessay

The question asks in what way full semantics forces a stronger background.
We give a semantic lower bound. Determining full second-order validity
already suffices to determine truth in full second-order arithmetic. The
translation prefixes a fixed antecedent, the second-order Peano axioms.
It works uniformly with a numeral parameter, so collecting the valid
instances yields the set of natural numbers defined by any such formula.

The language uses relational versions of successor, addition and multiplication.
Number and set variables have separate indices. We initialize all free number
variables to the parameter and all free set variables to the empty predicate.
Sentences are the parameter-independent case. Both induction and the set
quantifier range over all predicates, without a Henkin domain restriction.
-/

namespace OMA.S_mo_422515

structure Arithmetic (D : Type) where
  zero : D
  succ : D → D
  add : D → D → D
  mul : D → D → D

def standard : Arithmetic ℕ := ⟨0, Nat.succ, Nat.add, Nat.mul⟩

variable {D : Type}

def Peano (M : Arithmetic D) : Prop :=
  Function.Injective M.succ ∧ (∀ x, M.succ x ≠ M.zero) ∧
  (∀ x, M.add x M.zero = x) ∧ (∀ x y, M.add x (M.succ y) = M.succ (M.add x y)) ∧
  (∀ x, M.mul x M.zero = M.zero) ∧ (∀ x y, M.mul x (M.succ y) = M.add (M.mul x y) x) ∧
  ∀ P : D → Prop, P M.zero → (∀ x, P x → P (M.succ x)) → ∀ x, P x

inductive Formula where
  | falsum
  | eq (i j : ℕ)
  | zero (i : ℕ)
  | succ (i j : ℕ)
  | add (i j k : ℕ)
  | mul (i j k : ℕ)
  | mem (i j : ℕ)
  | imp (p q : Formula)
  | allNum (i : ℕ) (p : Formula)
  | allSet (i : ℕ) (p : Formula)

def holds (M : Arithmetic D) : Formula → (ℕ → D) → (ℕ → D → Prop) → Prop
  | .falsum, _, _ => False
  | .eq i j, x, _ => x i = x j
  | .zero i, x, _ => x i = M.zero
  | .succ i j, x, _ => M.succ (x i) = x j
  | .add i j k, x, _ => M.add (x i) (x j) = x k
  | .mul i j k, x, _ => M.mul (x i) (x j) = x k
  | .mem i j, x, X => X j (x i)
  | .imp p q, x, X => holds M p x X → holds M q x X
  | .allNum i p, x, X => ∀ a : D, holds M p (Function.update x i a) X
  | .allSet i p, x, X => ∀ P : D → Prop, holds M p x (Function.update X i P)

def numeral (M : Arithmetic D) : ℕ → D
  | 0 => M.zero
  | n + 1 => M.succ (numeral M n)

def validInstance (p : Formula) (n : ℕ) : Prop :=
  ∀ (D : Type) (M : Arithmetic D), Peano M →
    holds M p (fun _ => numeral M n) (fun _ _ => False)

theorem main :
    ∀ (p : Formula) (n : ℕ),
      validInstance p n ↔ holds standard p (fun _ => n) (fun _ _ => False) := by
  sorry

end OMA.S_mo_422515
