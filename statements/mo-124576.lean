import Mathlib

/-!
https://mathoverflow.net/questions/124576 asks whether a model of ZF
believing ZF inconsistent can define the sets that are externally
finite. Cardinality here is the cardinality of the extension under
the model's own membership relation. We address the displayed
undefinability conjecture, with no countability restriction on the model.

The syntax below is first-order logic with equality and membership.
Universally closed instances of separation and replacement may have
arbitrary parameters. Variables are de Bruijn indices. Standard
finite Hilbert proofs are lists in reverse order. The proof predicate
uses an explicit pairing code for formulas and the usual list code
for the sequence of lines. We allow any numeralwise correct
arithmetization of this proof-checking predicate: at each standard
numeral it gives the correct verdict in every ZF model. The extra
sentence in the question asserts that this predicate accepts an
internal natural number. This is the consistency formulation of the
question, equivalently its satisfiability formulation by completeness
inside ZF.

The distinguished zero, successor and omega are the von Neumann
ones: omega is the least internal inductive set. A unary formula
is evaluated with its free variables identified with its single
argument. Carlos answered on MathOverflow by showing that the
standard cut would violate internal induction.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_124576

inductive Form where
  | bot | eqv (i j : ℕ) | mem (i j : ℕ) | imp (p q : Form) | all (p : Form)
deriving DecidableEq

def push {M : Type*} (a : M) (v : ℕ → M) : ℕ → M
  | 0 => a
  | n+1 => v n

def sat {M : Type*} (R : M → M → Prop) (v : ℕ → M) : Form → Prop
  | .bot => False
  | .eqv i j => v i = v j
  | .mem i j => R (v i) (v j)
  | .imp p q => sat R v p → sat R v q
  | .all p => ∀ a, sat R (push a v) p

def ren (f : ℕ → ℕ) : Form → Form
  | .bot => .bot
  | .eqv i j => .eqv (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .imp p q => .imp (ren f p) (ren f q)
  | .all p => .all (ren (push 0 (fun n => f n+1)) p)

def neg (p : Form) := Form.imp p .bot
def conj (p q : Form) := neg (.imp p (neg q))
def disj (p q : Form) := Form.imp (neg p) q
def equivF (p q : Form) := conj (.imp p q) (.imp q p)
def ex (p : Form) := neg (.all (neg p))
def instanceAt (i : ℕ) := ren (push i id)
def emptyF (i : ℕ) := Form.all (neg (.mem 0 (i+1)))
def succF (i j : ℕ) := Form.all (equivF (.mem 0 (j+1))
  (disj (.mem 0 (i+1)) (.eqv 0 (i+1))))

def fixed : List Form := [
  .all (.all (.imp (.all (equivF (.mem 0 2) (.mem 0 1))) (.eqv 1 0))),
  ex (emptyF 0),
  .all (.all (ex (.all (equivF (.mem 0 1) (disj (.eqv 0 3) (.eqv 0 2)))))),
  .all (ex (.all (equivF (.mem 0 1) (ex (conj (.mem 0 3) (.mem 1 0)))))),
  .all (ex (.all (equivF (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))))),
  ex (conj (ex (conj (.mem 0 1) (emptyF 0)))
    (.all (.imp (.mem 0 1) (ex (conj (.mem 0 2) (succF 1 0)))))),
  .all (.imp (ex (.mem 0 1)) (ex (conj (.mem 0 1)
    (.all (.imp (.mem 0 2) (neg (.mem 0 1)))))))]

def sepF (p : Form) := Form.all (ex (.all (equivF (.mem 0 1)
  (conj (.mem 0 2) (ren (push 0 (fun n => n+3)) p)))))

def relAt (p : Form) (y x k : ℕ) := ren (push y (push x (fun n => n+k))) p

def replF (p : Form) := Form.all (.imp
  (.all (.imp (.mem 0 1) (ex (conj (relAt p 0 1 3)
    (.all (.imp (relAt p 0 2 4) (.eqv 0 1)))))))
  (ex (.all (equivF (.mem 0 1) (ex (conj (.mem 0 3) (relAt p 1 0 4)))))))

def setAxiom (p : Form) := p ∈ fixed ∨ (∃ a, p = sepF a) ∨ ∃ a, p = replF a

def ZF {M : Type*} (R : M → M → Prop) := ∀ p, setAxiom p → ∀ v, sat R v p

structure Omega {M : Type*} (R : M → M → Prop) where
  z : M
  s : M → M
  ω : M
  empty_mem : ∀ x, ¬R x z
  succ_mem : ∀ x y, R x (s y) ↔ R x y ∨ x = y
  zero_nat : R z ω
  succ_nat : ∀ x, R x ω → R (s x) ω
  least : ∀ I, R z I → (∀ x, R x I → R (s x) I) → ∀ x, R x ω → R x I

def numeral {M : Type*} {R : M → M → Prop} (O : Omega R) (n : ℕ) := O.s^[n] O.z

inductive logical : Form → Prop where
  | k (p q) : logical (.imp p (.imp q p))
  | s (p q r) : logical (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | classicalD (p) : logical (.imp (neg (neg p)) p)
  | allImp (p q) : logical (.imp (.all (.imp p q)) (.imp (.all p) (.all q)))
  | gen (p) : logical (.imp p (.all (ren Nat.succ p)))
  | inst (p i) : logical (.imp (.all p) (instanceAt i p))
  | refl (i) : logical (.eqv i i)
  | subst (p i j) : logical (.imp (.eqv i j) (.imp (instanceAt i p) (instanceAt j p)))

def traceOK : List Form → Prop
  | [] => True
  | p::ps => traceOK ps ∧ (setAxiom p ∨ logical p ∨
      (∃ q ∈ ps, Form.imp q p ∈ ps) ∨ ∃ q ∈ ps, p = .all q)

def formCode : Form → ℕ
  | .bot => 0
  | .eqv i j => 1+Nat.pair 0 (Nat.pair i j)
  | .mem i j => 1+Nat.pair 1 (Nat.pair i j)
  | .imp p q => 1+Nat.pair 2 (Nat.pair (formCode p) (formCode q))
  | .all p => 1+Nat.pair 3 (formCode p)

def refutation (n : ℕ) := ∃ ps : List Form, traceOK (.bot::ps) ∧
  Encodable.encode ((Form.bot::ps).map formCode) = n

def represents (prf : Form) : Prop := ∀ (M : Type) (R : M → M → Prop),
  ZF R → ∀ (O : Omega R) (n : ℕ), sat R (fun _ => numeral O n) prf ↔ refutation n

theorem main : ∀ (prf : Form), represents prf → ∀ (M : Type) (R : M → M → Prop),
    ZF R → ∀ O : Omega R, (∃ n, R n O.ω ∧ sat R (fun _ => n) prf) →
    ¬∃ P : Form, ∀ x : M, sat R (fun _ => x) P ↔ {y | R y x}.Finite := by
  sorry

end OMA.S_mo_124576
