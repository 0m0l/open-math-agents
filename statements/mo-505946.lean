import Mathlib.ModelTheory.Semantics

/-!
# Expressing first-order logic versus evaluating it internally

Source: Brian, MathOverflow 505946, "What is the minimal strength a logic
should have to be able to express, say, first order logic?"
https://mathoverflow.net/questions/505946/what-is-the-minimal-strength-a-logic-should-have-to-be-able-to-express-say-fir

We give two precise readings of bootstrap, distinguishing external
expressive power and an internal evaluator as in the virtual machine
analogy. We use the standard convention of nonempty first-order models.

Fix terms, atomic predicates including equality, and variable management
(adding an unused variable). Count logical operation symbols. A single
binary binding operation suffices: N(P,Q) says there is no value of the
last variable at which P and Q both hold. We exhibit a uniform compiler,
valid for every signature, every context, and all models. Expansion in the
other direction is built into the definition. Zero operations do not suffice
even for the constantly false predicate. Thus one is minimal for this basis.

For the internal reading the answer is negative. Even with an arbitrary
external coding of unary formulas by domain elements, no binary formula
of the same language uniformly evaluates all unary formulas of that
structure. This is a diagonal argument, with no effectiveness requirement.
It does not preclude defining satisfaction in a richer metalanguage.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_505946

open FirstOrder

inductive Program (L : Language.{0,0}) (α : Type) : ℕ → Type where
  | eqn {n} (s t : L.Term (α ⊕ Fin n)) : Program L α n
  | atom {n k} (r : L.Relations k) (t : Fin k → L.Term (α ⊕ Fin n)) : Program L α n
  | weaken {n} (p : Program L α n) : Program L α (n + 1)
  | gate {n} (p q : Program L α (n + 1)) : Program L α n

namespace Program

variable {L : Language.{0,0}} {α : Type}

def expand : {n : ℕ} → Program L α n → L.BoundedFormula α n
  | _, .eqn s t => .equal s t
  | _, .atom r t => .rel r t
  | n + 1, .weaken p => p.expand.liftAt 1 n
  | _, .gate p q => (p.expand ⊓ q.expand).not.all

def gateFree : {n : ℕ} → Program L α n → Prop
  | _, .eqn _ _ | _, .atom _ _ => True
  | _, .weaken p => p.gateFree
  | _, .gate _ _ => False

def nand {n : ℕ} (p q : Program L α n) : Program L α n :=
  .gate p.weaken q.weaken

def neg {n : ℕ} (p : Program L α n) := nand p p

def contradiction (L : Language.{0,0}) (α : Type) (n : ℕ) : Program L α n :=
  let x : L.Term (α ⊕ Fin (n+1)) := .var (.inr (Fin.last n))
  .gate (.eqn x x) (.eqn x x)

def compile : {n : ℕ} → L.BoundedFormula α n → Program L α n
  | n, .falsum => contradiction L α n
  | _, .equal s t => .eqn s t
  | _, .rel r t => .atom r t
  | _, .imp p q => nand (compile p) (compile q).neg
  | _, .all p => .gate (compile p).neg (compile p).neg

end Program

theorem main :
    ∀ L : Language.{0,0},
    (∀ {α : Type} {n : ℕ} (φ : L.BoundedFormula α n)
      (M : Type) [Nonempty M] [L.Structure M] (v : α → M) (xs : Fin n → M),
      (Program.compile φ).expand.Realize v xs ↔ φ.Realize v xs) ∧
    (∀ {α : Type} {n : ℕ} (p : Program L α n), p.gateFree →
      ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M) (v : α → M) (xs : Fin n → M),
        p.expand.Realize v xs) ∧
    (∀ (M : Type) [L.Structure M] (code : L.Formula Unit → M),
      ¬ ∃ U : L.Formula Bool, ∀ (φ : L.Formula Unit) (x : M),
        U.Realize (fun b => if b then code φ else x) ↔ φ.Realize (fun _ => x)) := by
  sorry

end OMA.S_mo_505946
