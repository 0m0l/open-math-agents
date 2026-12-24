import Mathlib

/-! We use the syntactic version in the edit to MO 395590 for both
questions. Present a completion by its countable prime model, numbered
without any effectiveness assumption. In PA this is precisely the hull
of the empty set under least-witness functions. Finite satisfiability
represents a complete type over it by an ultrafilter on its domain. -/
namespace OMA.S_mo_395590
namespace Hull
open Filter
noncomputable section
open Classical

structure Arith where
  num : ℕ → ℕ
  succ : ℕ → ℕ
  add : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  lt : ℕ → ℕ → Prop
  pair : ℕ → ℕ → ℕ
  beta : ℕ → ℕ → ℕ

def least (A : Arith) (P : ℕ → Prop) : ℕ :=
  if h : ∃ x, P x ∧ ∀ y, A.lt y x → ¬ P y then h.choose else A.num 0

/- Effective PA syntax with definitional extensions. Zero denotes zero.
Positive codes are tagged binary nodes. Truth is equality to one.
NAND and existential quantification suffice for formulas. Existential
and least-witness bind at index zero. Missing variables denote zero.
Tags 8 and 9 weaken and apply a unary formula respectively. -/
inductive Tree
  | zero
  | node (tag : ℕ) (l r : Tree)

def node (t a b : ℕ) := Nat.pair t (Nat.pair a b) + 1

def parse : ℕ → Tree
  | 0 => .zero
  | n+1 => .node n.unpair.1 (parse n.unpair.2.unpair.1) (parse n.unpair.2.unpair.2)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

def bit (A : Arith) (p : Prop) := if p then A.num 1 else A.num 0

def run (A : Arith) : Tree → List ℕ → ℕ
  | .zero, _ => A.num 0
  | .node t l r, xs =>
    let a := run A l xs
    let b := run A r xs
    match t with
    | 0 => A.add a b
    | 1 => A.mul a b
    | 2 => bit A (a = b)
    | 3 => bit A (¬ (a = A.num 1 ∧ b = A.num 1))
    | 4 => bit A (∃ x, run A l (x :: xs) = A.num 1)
    | 5 => least A (fun x => run A l (x :: xs) = A.num 1)
    | 6 => A.pair a b
    | 7 => A.beta a b
    | 8 => run A l xs.tail
    | 9 => run A l [b]
    | 10 => bit A (¬ (a = A.num 1 ↔ b = A.num 1))
    | 11 => bit A (A.lt a b)
    | 12 => A.succ a
    | k+13 => if k % 2 = 0 then A.num (k / 2) else xs[k / 2]?.getD (A.num 0)

def val (A : Arith) (c : ℕ) := run A (parse c)
def sat (A : Arith) (c : ℕ) (xs : List ℕ) := val A c xs = A.num 1

/-- PA with full induction. Pairing and beta are specified by arithmetic
graphs, with redundant standard numeral equations for beta. -/
structure PA (A : Arith) : Prop where
  nums : Function.Injective A.num
  next : ∀ n, A.num (n+1) = A.succ (A.num n)
  nz : ∀ x, A.succ x ≠ A.num 0
  inj : Function.Injective A.succ
  add0 : ∀ x, A.add x (A.num 0) = x
  adds : ∀ x y, A.add x (A.succ y) = A.succ (A.add x y)
  mul0 : ∀ x, A.mul x (A.num 0) = A.num 0
  muls : ∀ x y, A.mul x (A.succ y) = A.add (A.mul x y) x
  order : ∀ x y, A.lt x y ↔ ∃ z, A.add x (A.succ z) = y
  induction : ∀ c xs, sat A c (A.num 0 :: xs) →
    (∀ x, sat A c (x :: xs) → sat A c (A.succ x :: xs)) → ∀ x, sat A c (x :: xs)
  pairing : ∀ x y, A.pair x y = if A.lt x y then A.add (A.mul y y) x
    else A.add (A.add (A.mul x x) x) y
  table : ∀ b i, ∃ x y q, A.pair x y = b ∧
    let d := A.succ (A.mul (A.succ i) y)
    A.lt (A.beta b i) d ∧ A.add (A.beta b i) (A.mul d q) = x
  beta_num : ∀ b i, A.beta (A.num b) (A.num i) = A.num (Nat.beta b i)

def PrimePA (A : Arith) := PA A ∧ ∀ x, ∃ c, val A c [] = x

def Defines (A : Arith) (U : Ultrafilter ℕ) :=
  ∀ (n c : ℕ), ∃ d, ∀ xs : List ℕ, xs.length = n →
    (sat A d xs ↔ ∀ᶠ x in (U : Filter ℕ), sat A c (xs ++ [x]))

abbrev Law := ℕ → (List ℕ → Prop) → Prop

/-- Eliminate the last variable first via the definition scheme. -/
def definablePower (U : Ultrafilter ℕ) : Law
  | 0, P => P []
  | n+1, P => definablePower U n (fun xs => ∀ᶠ x in (U : Filter ℕ), P (xs ++ [x]))

/-- In the coheir construction the newest realization is tested on
prime model elements first, so its quantifier is outermost. -/
def coheirPower (U : Ultrafilter ℕ) : Law
  | 0, P => P []
  | n+1, P => coheirPower U n (fun xs => ∀ᶠ x in (U : Filter ℕ), P (x :: xs))

def project (A : Arith) (n : ℕ) (f : ℕ → ℕ) (xs : List ℕ) :=
  List.ofFn fun i : Fin n => xs[f i.val]?.getD (A.num 0)

/-- Syntactic saturation of the Skolem hull on a dense sequence without
endpoints. A computable list presents the type (pad each formula with a
tautology carrying its index for a recursive set). The first variable is
the witness. Arbitrary hull parameters can be substituted by Skolem terms.
Increasing positions allow arbitrary gaps, equivalent to equal gaps by
padding with unused variables as in the edit. -/
def SaturatedHull (A : Arith) (D : Law) :=
  ∀ (n : ℕ) (s : ℕ → ℕ), Computable s →
    (∀ k : ℕ, D n fun xs => ∃ y, ∀ j < k, sat A (s j) (y :: xs)) →
    ∃ (m : ℕ) (f : ℕ → ℕ) (t : ℕ), StrictMono f ∧ (∀ i < n, f i < m) ∧
      ∀ j, D m fun xs => sat A (s j) (val A t xs :: project A n f xs)

def QuestionOne := ∃ A U, PrimePA A ∧ Defines A U ∧ SaturatedHull A (definablePower U)
def QuestionTwo := ∃ A U, PrimePA A ∧ SaturatedHull A (coheirPower U)
end
end Hull

theorem main : ¬ Hull.QuestionOne ∧ Hull.QuestionTwo := by sorry
end OMA.S_mo_395590
