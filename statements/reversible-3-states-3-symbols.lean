import Mathlib.Computability.RE

/-!
# Can a reversible machine with 3 states and 3 symbols be a computer?

Source: https://arxiv.org/abs/2611.00153
Problem: https://lefttosolve.com/cs/p/reversible-3-states-3-symbols
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_reversible_3_states_3_symbols

/-- quintuple: state, symbol read, symbol written, move (-1, 0, 1), next state -/
structure Quint where (p s t : Nat) (d : Int) (q : Nat)
structure ID where (st : Nat) (pos : Int) (tape : Int → Nat)
def Deterministic (T : List Quint) : Prop := ∀ r ∈ T, ∀ r' ∈ T, r.p = r'.p → r.s = r'.s → r = r'
def Reversible (T : List Quint) : Prop := ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → r.q = r'.q → r.d = r'.d ∧ r.t ≠ r'.t
def Size (T : List Quint) (m n : Nat) : Prop := ∀ r ∈ T, r.p < m ∧ r.q < m ∧ r.s < n ∧ r.t < n ∧ (r.d = -1 ∨ r.d = 0 ∨ r.d = 1)
def StepR (T : List Quint) (a b : ID) : Prop := ∃ r ∈ T, r.p = a.st ∧ r.s = a.tape a.pos ∧
  b = ⟨r.q, a.pos + r.d, fun i => if i = a.pos then r.t else a.tape i⟩
inductive Halts (T : List Quint) : ID → Prop
  | now (a : ID) : (∀ b, ¬ StepR T a b) → Halts T a
  | later (a b : ID) : StepR T a b → Halts T b → Halts T a
/-- The input lists start at the head and at the cell immediately to its left.
    They continue outwards. All omitted symbols are zero. -/
abbrev Input := Nat × List Nat × List Nat

def valid (m k : Nat) (c : Input) : Prop :=
  c.1 < m ∧ ∀ x ∈ c.2.1 ++ c.2.2, x < k

def start (c : Input) : ID :=
  ⟨c.1, 0, fun i => if 0 ≤ i then c.2.1.getD i.toNat 0 else c.2.2.getD (-i - 1).toNat 0⟩

theorem main : ∃ T : List Quint, Deterministic T ∧ Reversible T ∧ Size T 3 3 ∧
    ¬ ComputablePred (fun c : Input => valid 3 3 c ∧ Halts T (start c)) := by
  sorry

end OMA.S_reversible_3_states_3_symbols
