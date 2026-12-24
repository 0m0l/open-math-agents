import Mathlib

namespace OMA.S_mo_234116
namespace Chaitin
open Nat.Partrec

-- First-order arithmetic, with de Bruijn variables. Free variables in axioms
-- are universally closed. Numerals abbreviate iterated successor.
inductive Term where
  | var (i : ℕ)
  | num (i : ℕ)
  | succ (t : Term)
  | add (s t : Term)
  | mul (s t : Term)

inductive Form where
  | eq (s t : Term)
  | neg (a : Form)
  | conj (a b : Form)
  | all (a : Form)

structure Arith where
  D : Type
  z : D
  s : D → D
  a : D → D → D
  b : D → D → D

def Q (A : Arith) : Prop :=
  (∀ x, A.s x ≠ A.z) ∧ Function.Injective A.s ∧
  (∀ x, x ≠ A.z → ∃ y, x = A.s y) ∧
  (∀ x, A.a x A.z = x) ∧ (∀ x y, A.a x (A.s y) = A.s (A.a x y)) ∧
  (∀ x, A.b x A.z = A.z) ∧ (∀ x y, A.b x (A.s y) = A.a (A.b x y) x)

def standard : Arith := ⟨ℕ, 0, Nat.succ, (· + ·), (· * ·)⟩

def val (A : Arith) (v : ℕ → A.D) : Term → A.D
  | .var i => v i
  | .num i => Nat.rec A.z (fun _ y => A.s y) i
  | .succ t => A.s (val A v t)
  | .add t u => A.a (val A v t) (val A v u)
  | .mul t u => A.b (val A v t) (val A v u)

def holds (A : Arith) (v : ℕ → A.D) : Form → Prop
  | .eq t u => val A v t = val A v u
  | .neg a => ¬ holds A v a
  | .conj a b => holds A v a ∧ holds A v b
  | .all a => ∀ x : A.D, holds A (Nat.casesOn · x v) a

def satisfies (A : Arith) (a : Form) := ∀ v, holds A v a

def Term.g : Term → ℕ
  | .var i => Nat.pair 0 i
  | .num i => Nat.pair 1 i
  | .succ t => Nat.pair 2 t.g
  | .add s t => Nat.pair 3 (Nat.pair s.g t.g)
  | .mul s t => Nat.pair 4 (Nat.pair s.g t.g)

def Form.g : Form → ℕ
  | .eq s t => Nat.pair 0 (Nat.pair s.g t.g)
  | .neg a => Nat.pair 1 a.g
  | .conj a b => Nat.pair 2 (Nat.pair a.g b.g)
  | .all a => Nat.pair 3 a.g

def Model (T : Set Form) (A : Arith) := Q A ∧ ∀ a ∈ T, satisfies A a
-- First-order consequence, equivalently derivability by completeness.
def Proves (T : Set Form) (a : Form) := ∀ A, Model T A → satisfies A a

-- An arithmetization of the universal computation relation, correct on
-- standard numbers and numeralwise verifiable for halting computations.
abbrev Graph := Code → ℕ → ℕ → Form
def Represents (R : Graph) :=
  (∀ i n x v, holds standard v (R i n x) ↔ x ∈ i.eval n) ∧
  (∀ i n x, x ∈ i.eval n → ∀ A, Q A → satisfies A (R i n x))

-- Programs are binary strings with an extra initial 1 as a sentinel.
-- Thus 1 is empty, and 0 is excluded.
def bits (p : ℕ) := p.size - 1
def tab (p : ℕ) := if p < 2 then 0 else if p < 4 then 1 else 2

structure Machine where
  cut : ℕ
  tailCode : Code

def run (U : Machine) (p : ℕ) : Part ℕ :=
  if p < 2^U.cut then Part.some (tab p) else U.tailCode.eval p

def Optimal (U : Machine) :=
  Partrec (run U) ∧ ∀ i : Code, ∃ b : ℕ, ∀ p : ℕ, 0 < p →
    ∃ q : ℕ, 0 < q ∧ bits q ≤ bits p + b ∧ run U q = i.eval p

-- Specialize the finite initial transition table before arithmetizing.
def emits (R : Graph) (U : Machine) (p x : ℕ) : Form :=
  if p < 2^U.cut then .eq (.num (tab p)) (.num x) else R U.tailCode p x

def excludeUpTo (R : Graph) (U : Machine) (x : ℕ) : ℕ → Form
  | 0 => .eq (.num 0) (.num 0)
  | n+1 => .conj (excludeUpTo R U x n) (.neg (emits R U (n+1) x))

-- Exactly K_U(x) ≥ m, by excluding programs 1 through 2^m - 1.
def lower (R : Graph) (U : Machine) (x m : ℕ) :=
  excludeUpTo R U x (2^m - 1)

def Kge (U : Machine) (x m : ℕ) :=
  ∀ p : ℕ, 0 < p → bits p < m → x ∉ run U p

def IsC (T : Set Form) (R : Graph) (U : Machine) (c : ℕ) :=
  IsLeast {m | ¬ ∃ x, Proves T (lower R U x m)} c

def IsD (l e d : ℕ) := IsLeast {m : ℕ | l + Nat.clog 2 m + e < m} d

-- One-bit description '0' of the given enumerator in a dedicated language
-- ('1' followed by an arbitrary code can be used for all other algorithms).
-- The interpreter includes the search instruction, with zero extra overhead.
def searchWord (m : ℕ) := if m = 1 then 2 else 4*(m-1)

def hit (E : ℕ → ℕ) (R : Graph) (U : Machine) (m t : ℕ) : Option ℕ :=
  if E t.unpair.1 = (lower R U t.unpair.2 m).g then some t.unpair.2 else none

-- Give priority to the candidate m for the finite table, then dovetail
-- theorem numbers and candidates, stopping at the first match.
def search (E : ℕ → ℕ) (R : Graph) (U : Machine) (m : ℕ) : Part ℕ :=
  if m ≤ U.cut then Part.some m else Nat.rfindOpt (hit E R U m)

def SearchImplementation (T : Set Form) (E : ℕ → ℕ) (R : Graph) (U : Machine) :=
  ∀ m : ℕ, 0 < m →
    0 < searchWord m ∧ bits (searchWord m) = 1 + Nat.clog 2 m + 0 ∧
    run U (searchWord m) = search E R U m ∧
    ((search E R U m).Dom ↔ ∃ x, Proves T (lower R U x m)) ∧
    ∀ x, x ∈ search E R U m → Proves T (lower R U x m)

end Chaitin

open Chaitin
-- Uniform in the consistent r.e. extension Q + T, its theorem enumerator,
-- and the effective arithmetization. The same choices work for both examples.
theorem main : ∀ (T : Set Form) (E : ℕ → ℕ) (R : Graph),
    (∃ A, Model T A) → Computable E →
    (∀ a, (∃ t, E t = a.g) ↔ Proves T a) →
    Represents R →
    Computable (fun z : Nat.Partrec.Code × ℕ × ℕ => (R z.1 z.2.1 z.2.2).g) →
    (∀ U x m, satisfies standard (lower R U x m) ↔ Kge U x m) ∧
    ∃ d c : ℕ, IsD 1 0 d ∧ c < d ∧
      ∃ U V : Machine, Optimal U ∧ Optimal V ∧
        SearchImplementation T E R U ∧ SearchImplementation T E R V ∧
        IsC T R U d ∧ IsC T R V c ∧ Kge U 3 3 ∧ ¬ Kge V 3 3 := by sorry

end OMA.S_mo_234116
