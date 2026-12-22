import Mathlib

/-! # Independent/Easy fraction of sentences over PA
Source: https://mathoverflow.net/questions/288933

With the stated unit cost for variable names, neither sequence of finite
counting ratios exists, regardless of the two proof-theoretic predicates.
-/
namespace OMA.S_mo_288933
inductive Term
  | var : ℕ → Term
  | zero | one
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
inductive Formula
  | eq : Term → Term → Formula
  | lt : Term → Term → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  | all : ℕ → Formula → Formula
  | ex : ℕ → Formula → Formula

def Term.length : Term → ℕ
  | .var _ | .zero | .one => 1
  | .succ t => 1 + t.length
  | .add t u | .mul t u => 1 + t.length + u.length

def Formula.length : Formula → ℕ
  | .eq t u | .lt t u => 1 + t.length + u.length
  | .neg p => 1 + p.length
  | .conj p q | .disj p q | .imp p q | .iff p q => 1 + p.length + q.length
  | .all _ p | .ex _ p => 2 + p.length

def Term.free : Term → Finset ℕ
  | .var i => {i}
  | .zero | .one => ∅
  | .succ t => t.free
  | .add t u | .mul t u => t.free ∪ u.free

def Formula.free : Formula → Finset ℕ
  | .eq t u | .lt t u => t.free ∪ u.free
  | .neg p => p.free
  | .conj p q | .disj p q | .imp p q | .iff p q => p.free ∪ q.free
  | .all i p | .ex i p => p.free.erase i

def S (n : ℕ) : Set Formula := {p | p.free = ∅ ∧ p.length ≤ n}

/-- Exact finite count; unlike `Set.ncard` this does not assign a dummy
value to an infinite set. -/
def Counts (s : Set Formula) (k : ℕ) : Prop := Nonempty (s ≃ Fin k)

/-- Possible values of the first and second fractions, respectively. -/
def First (I : Set Formula) (n : ℕ) (x : ℝ) := ∃ a d : ℕ, Counts (S n ∩ I) a ∧ Counts (S n) d ∧ d ≠ 0 ∧ x = (a : ℝ) / d
def Second (I E : Set Formula) (n : ℕ) (x : ℝ) := ∃ a b d : ℕ, Counts (S n ∩ I) a ∧ Counts (S n ∩ E) b ∧ Counts (S n) d ∧ d ≠ 0 ∧ x = ((a : ℝ) + b) / d

/-- Neither proposed finite-count ratio has any value, even eventually.
This holds for every choice of the independent and easy classes. -/
theorem main : ∀ I E : Set Formula, ∀ n ≥ 5, (¬ ∃ x, First I n x) ∧ (¬ ∃ x, Second I E n x) := by sorry
end OMA.S_mo_288933
