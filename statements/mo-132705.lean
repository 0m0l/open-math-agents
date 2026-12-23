import Mathlib

/-!
# Deciding monadic second-order satisfiability

Source: https://mathoverflow.net/questions/132705

All predicates range over arbitrary subsets of the domain. Individual variables
are represented by singleton predicates. With that representation, individual
equality is mutual inclusion, and applying a predicate to an individual is
inclusion of the individual's singleton in the predicate. The individual
existential quantifier enforces the singleton condition. Negation gives both
universal quantifiers. Free variables can be closed existentially, with the
individual quantifier for free individual variables.
-/

namespace OMA.S_mo_132705

/-- Formulas in a context of variables represented by unary predicates. -/
inductive Formula : ℕ → Type
  | incl {n : ℕ} : Fin n → Fin n → Formula n
  | neg {n : ℕ} : Formula n → Formula n
  | conj {n : ℕ} : Formula n → Formula n → Formula n
  | exElem {n : ℕ} : Formula (n + 1) → Formula n
  | exSet {n : ℕ} : Formula (n + 1) → Formula n

/-- The new variable is first in the extended context. -/
def extend {α : Type} {n : ℕ} (p : α → Bool)
    (v : Fin n → α → Bool) : Fin (n + 1) → α → Bool := Fin.cons p v

/-- An individual variable is interpreted by a predicate with exactly one member. -/
def Single {α : Type} (p : α → Bool) : Prop :=
  ∃ x, p x = true ∧ ∀ y, p y = true → y = x

/-- Full semantics, with Boolean-valued characteristic functions for subsets. -/
def Formula.Holds {α : Type} : {n : ℕ} → Formula n → (Fin n → α → Bool) → Prop
  | _, .incl i j, v => ∀ x, v i x = true → v j x = true
  | _, .neg f, v => ¬ f.Holds v
  | _, .conj f g, v => f.Holds v ∧ g.Holds v
  | _, .exElem f, v => ∃ p : α → Bool, Single p ∧ f.Holds (extend p v)
  | _, .exSet f, v => ∃ p : α → Bool, f.Holds (extend p v)

/-- A bound on the number of representatives needed for each unary type. -/
def Formula.bound : {n : ℕ} → Formula n → ℕ
  | _, .incl _ _ => 2
  | _, .neg f => f.bound
  | _, .conj f g => max f.bound g.bound
  | _, .exElem f => f.bound + f.bound
  | _, .exSet f => f.bound + f.bound

/-- Model checking by enumerating individuals and subsets of a finite domain. -/
def Formula.eval {m : ℕ} : {n : ℕ} → Formula n → (Fin n → Fin m → Bool) → Bool
  | _, .incl i j, v => decide (∀ x : Fin m, v i x = true → v j x = true)
  | _, .neg f, v => !(f.eval v)
  | _, .conj f g, v => f.eval v && g.eval v
  | _, .exElem f, v => decide (∃ p : Fin m → Bool,
      (∃ x : Fin m, p x = true ∧ ∀ y : Fin m, p y = true → y = x) ∧
        f.eval (extend p v) = true)
  | _, .exSet f, v => decide (∃ p : Fin m → Bool, f.eval (extend p v) = true)

def emptyValuation {α : Type} : Fin 0 → α → Bool :=
  fun i => Fin.elim0 i

/-- Search nonempty finite domains up to the bound for a sentence. -/
def Formula.satCheck (f : Formula 0) : Bool :=
  (List.range f.bound).any fun k => f.eval (m := k + 1) emptyValuation

/-- Relational monadic second-order syntax with separate individual and predicate contexts. -/
inductive Monadic : ℕ → ℕ → Type
  | equal {m n : ℕ} : Fin m → Fin m → Monadic m n
  | pred {m n : ℕ} : Fin n → Fin m → Monadic m n
  | neg {m n : ℕ} : Monadic m n → Monadic m n
  | conj {m n : ℕ} : Monadic m n → Monadic m n → Monadic m n
  | exElem {m n : ℕ} : Monadic (m + 1) n → Monadic m n
  | exPred {m n : ℕ} : Monadic m (n + 1) → Monadic m n

/-- Standard semantics over a domain, with second-order quantifiers ranging over all subsets. -/
def Monadic.Holds {α : Type} :
    {m n : ℕ} → Monadic m n → (Fin m → α) → (Fin n → α → Bool) → Prop
  | _, _, .equal i j, x, _ => x i = x j
  | _, _, .pred i j, x, p => p i (x j) = true
  | _, _, .neg f, x, p => ¬ f.Holds x p
  | _, _, .conj f g, x, p => f.Holds x p ∧ g.Holds x p
  | _, _, .exElem f, x, p => ∃ y : α, f.Holds (Fin.cons y x) p
  | _, _, .exPred f, x, p => ∃ q : α → Bool, f.Holds x (extend q p)

/-- Encode individuals as singleton predicates and retain the predicate variables. -/
def Monadic.encode {k : ℕ} :
    {m n : ℕ} → Monadic m n → (Fin m → Fin k) → (Fin n → Fin k) → Formula k
  | _, _, .equal i j, a, _ => .conj (.incl (a i) (a j)) (.incl (a j) (a i))
  | _, _, .pred i j, a, b => .incl (a j) (b i)
  | _, _, .neg f, a, b => .neg (f.encode a b)
  | _, _, .conj f g, a, b => .conj (f.encode a b) (g.encode a b)
  | _, _, .exElem f, a, b =>
      .exElem (f.encode (Fin.cons 0 (fun i => (a i).succ)) (fun i => (b i).succ))
  | _, _, .exPred f, a, b =>
      .exSet (f.encode (fun i => (a i).succ) (Fin.cons 0 (fun i => (b i).succ)))

def Monadic.closeElem {n : ℕ} : (m : ℕ) → Monadic m n → Monadic 0 n
  | 0, f => f
  | m + 1, f => Monadic.closeElem m (.exElem f)

def Monadic.closePred {m : ℕ} : (n : ℕ) → Monadic m n → Monadic m 0
  | 0, f => f
  | n + 1, f => Monadic.closePred n (.exPred f)

/-- Decide satisfiability of a formula with any number of free variables of either sort. -/
def Monadic.satCheck {m n : ℕ} (f : Monadic m n) : Bool :=
  let closed := Monadic.closePred n (Monadic.closeElem m f)
  (closed.encode (k := 0) Fin.elim0 Fin.elim0).satCheck

theorem main :
    ∀ {m n : ℕ} (f : Monadic m n),
      f.satCheck = true ↔
        ∃ (α : Type) (_ : Nonempty α) (x : Fin m → α) (p : Fin n → α → Bool),
          f.Holds x p := by
  sorry

end OMA.S_mo_132705
