import Mathlib.Init

/-!
# Adjusted completeness for QK.2BF and QS4.2BF (MathOverflow 160482, question 2)

Use reduced logical matrices, with quantification interpreted by a family of unary
operations. This is algebraic semantics, not Kripke completeness. An interpretation
includes the values of open atoms, hence admissibility checks quantifier instances
with their actual variable dependencies. A matrix must distinguish different
elements by designation in some one-hole formula context.

The language is first-order relational without equality, with variables as terms.
An atom is indexed by a predicate number and a list of arguments (length fixes
arity). Inst is capture-free substitution of variable y for free x. The Boolean
flag adds T and 4 to the shared classical, first-order, K, .2 and Barcan axioms.
-/

namespace OMA.S_mo_160482

inductive F where
  | atom : Nat → List Nat → F
  | neg : F → F
  | arr : F → F → F
  | box : F → F
  | univ : Nat → F → F

open F

def dia (p : F) : F := neg (box (neg p))

def fresh (x : Nat) : F → Prop
  | atom _ l => x ∉ l
  | neg p | box p => fresh x p
  | arr p q => fresh x p ∧ fresh x q
  | univ z p => z = x ∨ fresh x p

inductive Inst (x y : Nat) : F → F → Prop where
  | atPred (k l) : Inst x y (atom k l)
      (atom k (l.map (fun z => if z = x then y else z)))
  | negation {p p'} : Inst x y p p' → Inst x y (neg p) (neg p')
  | implication {p p' q q'} : Inst x y p p' → Inst x y q q' →
      Inst x y (arr p q) (arr p' q')
  | modal {p p'} : Inst x y p p' → Inst x y (box p) (box p')
  | fixed {p} : fresh x p → Inst x y p p
  | binder {p p' z} : z ≠ x → z ≠ y → Inst x y p p' →
      Inst x y (univ z p) (univ z p')

inductive Ax (s4 : Bool) : F → Prop where
  | a (p q) : Ax s4 (arr p (arr q p))
  | b (p q r) : Ax s4 (arr (arr p (arr q r)) (arr (arr p q) (arr p r)))
  | c (p q) : Ax s4 (arr (arr (neg q) (neg p)) (arr p q))
  | inst (x y p q) : Inst x y p q → Ax s4 (arr (univ x p) q)
  | dist (x p q) : fresh x p → Ax s4 (arr (univ x (arr p q)) (arr p (univ x q)))
  | k (p q) : Ax s4 (arr (box (arr p q)) (arr (box p) (box q)))
  | dotTwo (p) : Ax s4 (arr (dia (box p)) (box (dia p)))
  | bf (x p) : Ax s4 (arr (univ x (box p)) (box (univ x p)))
  | t (p) : s4 = true → Ax s4 (arr (box p) p)
  | four (p) : s4 = true → Ax s4 (arr (box p) (box (box p)))

inductive Der (s4 : Bool) : F → Prop where
  | ax {p} : Ax s4 p → Der s4 p
  | mp {p q} : Der s4 (arr p q) → Der s4 p → Der s4 q
  | nec {p} : Der s4 p → Der s4 (box p)
  | gen (x) {p} : Der s4 p → Der s4 (univ x p)

structure MatrixModel where
  A : Type
  pred : Nat → List Nat → A
  N : A → A
  I : A → A → A
  B : A → A
  U : Nat → A → A
  D : A → Prop

def val (M : MatrixModel) : F → M.A
  | atom k l => M.pred k l
  | neg p => M.N (val M p)
  | arr p q => M.I (val M p) (val M q)
  | box p => M.B (val M p)
  | univ x p => M.U x (val M p)

inductive Frame where
  | n
  | b
  | u : Nat → Frame
  | left : F → Frame
  | right : F → Frame

def act (M : MatrixModel) (a : M.A) : Frame → M.A
  | .n => M.N a
  | .b => M.B a
  | .u x => M.U x a
  | .left q => M.I a (val M q)
  | .right p => M.I (val M p) a

def run (M : MatrixModel) : List Frame → M.A → M.A
  | [], a => a
  | f :: fs, a => run M fs (act M a f)

def reduced (M : MatrixModel) : Prop :=
  ∀ a b : M.A, (∀ c, M.D (run M c a) ↔ M.D (run M c b)) → a = b

def admissible (s4 : Bool) (M : MatrixModel) : Prop :=
  (∀ p, Ax s4 p → M.D (val M p)) ∧
  (∀ a b, M.D (M.I a b) → M.D a → M.D b) ∧
  (∀ a, M.D a → M.D (M.B a)) ∧
  (∀ x a, M.D a → M.D (M.U x a))

theorem main : ∀ (s4 : Bool) (p : F),
    Der s4 p ↔ ∀ M : MatrixModel, admissible s4 M → reduced M → M.D (val M p) := by
  sorry

end OMA.S_mo_160482
