import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# NP outside BQP

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @592pmp4wyd-dot

Is NP not contained in BQP?  The definitions below mirror the TCS500 Atlas
formalization of this problem (`Atlas500.B.tcs0037`, declared as
`∃ L, InNP L ∧ ¬ lengthBQP L`):

* A language is a predicate on bit strings.  It is in NP when a deterministic
  polynomial-time verifier language accepts the framed pair of the input and
  a certificate of polynomially bounded length.  Polynomial time is by a
  concrete finite multitape Turing machine: finitely many states, work
  symbols and work tapes, a finite transition table, the input on the first
  tape, all other cells blank, halting within `B * (t + 1) ^ k` steps on
  inputs of length `t`, where the deterministic run reads an all-`false`
  coin sequence.

* A quantum circuit is a number of wires, a list of gates from the universal
  set {H, T, CNOT}, and a designated output wire.  A state is an amplitude
  function `(Fin q → Bool) → ℂ`; each gate acts on amplitudes in the usual
  way (Hadamard mixes the two amplitudes differing in that qubit with a
  sign, T multiplies by `exp (iπ/4)` where the qubit is set, CNOT permutes
  amplitudes by flipping the target where the control is set).  The
  acceptance probability is the total squared-amplitude mass on basis
  states whose output qubit is set.

* BQP is the length-uniform version: a single classical polynomial-time
  generator, fed the input length `n` in unary, prints the code of the
  circuit for length `n`.  The circuit has at least `n + 1` wires and
  polynomially many wires and gates in `n`; the input bits initialize the
  first `n` wires in the computational basis state and every other wire
  starts in `|0⟩`.  Inputs in the language are accepted with probability
  at least `2 / 3` and inputs outside it with probability at most `1 / 3`.

The main theorem says some language in NP is not in BQP in this sense; its
negation says NP is contained in BQP.
-/

namespace OMA.S_tcs500_0037_np_outside_bqp

noncomputable section

abbrev Word := List Bool
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Language := Word → Prop

/-- Binary digits of `n + 1`, most significant first (so `0` encodes as `[true]`). -/
def natBits (n : ℕ) : Word :=
  ((List.range ((n + 1).log2 + 1)).reverse.map (n + 1).testBit)

/-- Self-delimiting framing: unary length, a `false` separator, then the bits. -/
def frame (x : Word) : Word := List.replicate x.length true ++ [false] ++ x

def encNat (n : ℕ) : Word := frame (natBits n)

def tuple (xs : List Word) : Word := xs.flatMap frame

def unary (n : ℕ) : Word := List.replicate n true

def polyBound (B k t : ℕ) : ℕ := B * (t + 1) ^ k

inductive Move | left | stay | right

inductive Action (state cell tapes : Type) where
  | halt
  | step (next : state) (write : tapes → cell) (move : tapes → Move)
      (out : Option Bool)

/-- A finite, time-invariant transition table.  Each step may read one
independent fair coin and append at most one output bit; deterministic
computations use the all-`false` coin sequence. -/
structure TM where
  states : ℕ
  symbols : ℕ
  tapes : ℕ
  table : Fin (states + 1) → (Fin (tapes + 1) → Fin (symbols + 3)) → Bool →
    Action (Fin (states + 1)) (Fin (symbols + 3)) (Fin (tapes + 1))

structure Config (M : TM) where
  q : Fin (M.states + 1)
  head : Fin (M.tapes + 1) → ℤ
  cells : Fin (M.tapes + 1) → ℤ → Fin (M.symbols + 3)
  revOutput : Word

/-- The input sits on tape `0` at nonnegative positions (`false ↦ 1`,
`true ↦ 2`); every other cell is blank (`0`) and all heads start at `0`. -/
def initial (M : TM) (w : Word) : Config M :=
  ⟨0, fun _ => 0, fun i pos => if i = 0 ∧ pos ≥ 0 then
    match w[pos.toNat]? with | none => 0 | some false => 1 | some true => 2
    else 0, []⟩

def sim (M : TM) : ℕ → (ℕ → Bool) → Config M → Option Word
  | 0, _, _ => none
  | t + 1, r, s => match M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | .halt => some s.revOutput.reverse
    | .step next wr mv out => sim M t (fun j => r (j + 1)) {
        q := next
        head := fun i => match mv i with
          | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1
        cells := fun i j => if j = s.head i then wr i else s.cells i j
        revOutput := out.toList ++ s.revOutput }

def det (M : TM) (w : Word) (t : ℕ) :=
  sim M t (fun _ => false) (initial M w)

/-- `f` is computable in deterministic polynomial time. -/
def FP (f : Word → Word) : Prop :=
  ∃ M : TM, ∃ B k : ℕ, ∀ w, det M w (polyBound B k w.length) = some (f w)

/-- `f` is computable in deterministic polynomial time from the encoding
`E x` of its input to the encoding `O (f x)` of its output. -/
def efficient {α β : Type} (E : α → Word) (O : β → Word) (f : α → β) : Prop :=
  ∃ F, FP F ∧ ∀ x, F (E x) = O (f x)

def InP (L : Language) : Prop := ∃ M : TM, ∃ B k : ℕ, ∀ w,
  ∃ b : Bool, det M w (polyBound B k w.length) = some [b] ∧ (b = true ↔ L w)

def InNP (L : Language) : Prop := ∃ (V : Language) (B k : ℕ), InP V ∧ ∀ w,
  L w ↔ ∃ cert : Word, cert.length ≤ polyBound B k w.length ∧ V (tuple [w, cert])

/-- Quantum gates from the universal set {H, T, CNOT}, addressed by wire. -/
inductive QGate | h (i : ℕ) | t (i : ℕ) | cx (i j : ℕ)

def QGate.code : QGate → Word
  | .h i => [false, false] ++ encNat i
  | .t i => [false, true] ++ encNat i
  | .cx i j => [true] ++ encNat i ++ encNat j

def QGate.valid (m : ℕ) : QGate → Prop
  | .h i => i < m
  | .t i => i < m
  | .cx i j => i < m ∧ j < m ∧ i ≠ j

/-- A quantum state on `n` qubits, as amplitudes over computational basis states. -/
abbrev QState (n : ℕ) := Cube n → ℂ

def atBit {n : ℕ} (x : Cube n) (i : ℕ) : Bool :=
  if h : i < n then x ⟨i, h⟩ else false

def setBit {n : ℕ} (x : Cube n) (i : ℕ) (b : Bool) : Cube n :=
  fun j => if j.val = i then b else x j

/-- The amplitude transformation of one gate. -/
def qgate {n : ℕ} (v : QState n) (g : QGate) (x : Cube n) : ℂ := match g with
  | .h i => (v (setBit x i false) +
      (if atBit x i then -1 else 1) * v (setBit x i true)) / (Real.sqrt 2 : ℝ)
  | .t i => if atBit x i then Complex.exp ((Real.pi : ℂ) * Complex.I / 4) * v x
      else v x
  | .cx i j => if atBit x i then v (setBit x j (!(atBit x j))) else v x

structure QC where
  wires : ℕ
  gates : List QGate
  out : ℕ

def QC.valid (c : QC) : Prop :=
  c.out < c.wires ∧ ∀ g ∈ c.gates, g.valid c.wires

def QC.code (c : QC) : Word :=
  encNat c.wires ++ encNat c.out ++ encNat c.gates.length ++
    c.gates.flatMap QGate.code

/-- Acceptance probability of a circuit started in the product state
`a ⊗ b` on its first `p + q` wires, all remaining wires in `|0⟩`:
the squared-amplitude mass with the output qubit set after all gates. -/
def qcAccept (c : QC) {p q : ℕ} (a : QState p) (b : QState q) : ℝ :=
  let start : QState c.wires := fun x =>
    if ∀ j : Fin c.wires, p + q ≤ j.val → x j = false then
      a (fun i => atBit x i.val) * b (fun i => atBit x (p + i.val)) else 0
  let v := c.gates.foldl qgate start
  ∑ x, if atBit x c.out then Complex.normSq (v x) else 0

def basis {n : ℕ} (w : Cube n) (x : Cube n) : ℂ := if x = w then 1 else 0

def vzero : QState 0 := fun _ => 1

/-- BQP, length-uniform form: a single generator seeing only the input
length in unary prints the circuit; the data bits themselves initialize
its first `n` wires in the computational basis. -/
def lengthBQP (L : Language) : Prop :=
  ∃ (F : ℕ → QC) (B k : ℕ), efficient unary QC.code F ∧ ∀ n, let c := F n
    c.valid ∧ n + 1 ≤ c.wires ∧ c.wires ≤ polyBound B k n ∧
    c.gates.length ≤ polyBound B k n ∧
    ∀ x : Cube n, (L (List.ofFn x) → 2 / 3 ≤ qcAccept c (basis x) vzero) ∧
      (¬ L (List.ofFn x) → qcAccept c (basis x) vzero ≤ 1 / 3)

theorem main : ∃ L : Language, InNP L ∧ ¬ lengthBQP L := by
  sorry

end

end OMA.S_tcs500_0037_np_outside_bqp
