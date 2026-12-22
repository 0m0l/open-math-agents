import Mathlib

/-!
# Complexity of efficient geometric construction, MathOverflow 507462

https://mathoverflow.net/questions/507462. Submitted by @sturdy4days.

The source asks for any specification of how a constructible target is given. Here
it is given by a straight-line program over 1, addition, subtraction, multiplication,
division and nonnegative square root. The size of such a description can be far
smaller than that of a minimal polynomial. We give an explicit transformation of
PosSLP, positivity for the division-free integer programs, to the question with a
unary threshold k. It copies the input, adds one fixed block, k identical root
instructions, and one product. Both the number of gates and a concrete symbol
length are tracked. This is a linear-size syntactic reduction; the formal claim is
its correctness and the two exact sizes, with no machine-runtime predicate.

Geometry uses exactly the initial two points of the question and adds every point
of the chosen intersection, with strict set growth. Degenerate lines and coincident
curves do not count as finite intersection constructions. Empty intersections and
radius-zero circles cannot give a strict step. The cost gap is zero versus at least
k even though every target produced is constructible.
-/

namespace OMA.S_mo_507462

noncomputable section

abbrev P := ℝ × ℝ

def axis (x : ℝ) : P := (x, 0)

def normal (a b : P) : P := (b.2 - a.2, a.1 - b.1)

def dot (n x : P) : ℝ := n.1 * x.1 + n.2 * x.2

def sq (a x : P) : ℝ := (x.1 - a.1)^2 + (x.2 - a.2)^2

def line (a b : P) : Set P := {x | dot (normal a b) x = dot (normal a b) a}

def circle (a b : P) : Set P := {x | sq a x = sq a b}

inductive Draw (S : Set P) : Set P → Prop
  | ll {a b c d : P} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (hn : (normal a b).1 * (normal c d).2 ≠ (normal a b).2 * (normal c d).1) :
      Draw S (line a b ∩ line c d)
  | lc {a b c d : P} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (hn : a ≠ b) : Draw S (line a b ∩ circle c d)
  | cc {a b c d : P} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (hn : a ≠ c) : Draw S (circle a b ∩ circle c d)

inductive Build : ℕ → Set P → Prop
  | start : Build 0 {axis 0, axis 1}
  | step {m : ℕ} {S D : Set P} (h : Build m S) (r : Draw S D) (g : ¬ D ⊆ S) :
      Build (m + 1) (S ∪ D)

def Can (x : P) : Prop := ∃ (m : ℕ) (S : Set P), Build m S ∧ x ∈ S

def tower : ℕ → ℝ
  | 0 => 2
  | k+1 => Real.sqrt (tower k)

/-- Straight-line instructions, with backwards references (0 denotes the latest register).
The initial register is 1. -/
inductive Op
  | one
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

inductive Gate
  | plain (op : Op)
  | root (i : ℕ)
  | div (i j : ℕ)

structure State where
  read : ℕ → ℝ
  size : ℕ
  valid : Prop

def init : State := ⟨fun _ => 1, 1, True⟩

def push (s : State) (v : ℝ) (h : Prop) : State :=
  ⟨fun i => Nat.casesOn i v s.read, s.size + 1, s.valid ∧ h⟩

def step (s : State) : Gate → State
  | .plain .one => push s 1 True
  | .plain (.add i j) => push s (s.read i + s.read j) (i < s.size ∧ j < s.size)
  | .plain (.sub i j) => push s (s.read i - s.read j) (i < s.size ∧ j < s.size)
  | .plain (.mul i j) => push s (s.read i * s.read j) (i < s.size ∧ j < s.size)
  | .root i => push s (Real.sqrt (s.read i)) (i < s.size ∧ 0 ≤ s.read i)
  | .div i j => push s (s.read i / s.read j) (i < s.size ∧ j < s.size ∧ s.read j ≠ 0)

def run (p : List Gate) : State := p.foldl step init

def source (p : List Op) : State := run (p.map Gate.plain)

/-- One symbol per opcode, each operand i in unary with a terminator. -/
def weight : Gate → ℕ
  | .plain .one => 1
  | .root i => i + 2
  | .plain (.add i j) | .plain (.sub i j) | .plain (.mul i j) | .div i j => i + j + 3

def tokens (p : List Gate) : ℕ := (p.map weight).sum

/-- Compute the opposite sign bit and 2. Only the final product in the whole
translation needs a variable address. -/
def block : List Gate :=
  [.plain .one, .plain (.add 1 1), .plain (.sub 1 0), .plain (.mul 0 0),
   .root 0, .div 2 0, .plain (.add 0 5), .plain (.add 6 6),
   .div 1 0, .plain (.add 8 8)]

def compile (p : List Op) (k : ℕ) : List Gate :=
  p.map Gate.plain ++ block ++ List.replicate k (.root 0) ++ [.plain (.mul 0 (k+1))]

def cost (x : ℝ) (m : ℕ) : Prop :=
  ∃ S, Build m S ∧ axis x ∈ S

def shorter (x : ℝ) (k : ℕ) : Prop :=
  ∃ m < k, cost x m

theorem main :
    (∀ (p : List Op) (k : ℕ),
      (compile p k).length = p.length + k + 11 ∧
      tokens (compile p k) = tokens (p.map Gate.plain) + 3*k + 70) ∧
    (∀ (p : List Op) (k : ℕ), (source p).valid → 0 < k →
      let q := run (compile p k)
      q.valid ∧ Can (axis (q.read 0)) ∧
      (shorter (q.read 0) k ↔ 0 < (source p).read 0) ∧
      (0 < (source p).read 0 → q.read 0 = 0 ∧ cost (q.read 0) 0) ∧
      ((source p).read 0 ≤ 0 → q.read 0 = tower k ∧ ∀ m, cost (q.read 0) m → k ≤ m)) ∧
    ∀ k : ℕ, Can (axis (tower k)) ∧ ∀ m, cost (tower k) m → k ≤ m := by
  sorry

end

end OMA.S_mo_507462
