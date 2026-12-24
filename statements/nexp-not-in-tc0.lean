import Mathlib.Data.List.Basic

/-!
# Is NEXP outside nonuniform TC0?

Source: https://doi.org/10.1137/20M1321231
Credit: @592pmp4wyd-dot

Is there a language in NEXP that has no polynomial-size constant-depth
circuit family over AND, OR, NOT and MAJORITY gates?

The definitions below mirror the TCS500 Atlas formalization of this problem
(TCS7161, `ExpClass false` versus `thresholdClass true`):

* A language is a predicate on bit strings. It is in NEXP when a concrete
  nondeterministic multitape Turing machine decides it: finitely many states,
  work symbols and work tapes, a read-only input tape with endmarkers, blank
  work tapes, and a transition table that at each step offers either one move
  or a choice of two moves. Every sequence of choices must halt within
  `(c + 1) * 2 ^ ((n + 1) ^ (d + 1))` steps on inputs of length `n`, and the
  input is in the language exactly when some sequence of choices accepts.
  This is the usual `NTIME(2 ^ (n ^ O(1)))`.

* A circuit for inputs of length `n` is a list of gates. The values available
  before any gate runs are the `n` input bits followed by the constants
  `false` and `true` (indices `n` and `n + 1`); each gate applies AND, OR or
  MAJORITY to a nonempty list of earlier values (unbounded fan-in), or NOT to
  exactly one earlier value, and appends its output. MAJORITY outputs `true`
  exactly when at least half of its inputs are `true` (ties go to `true`).
  One designated value is the output. The size of a circuit is its number of
  gates plus its total number of wires, and its depth is the depth of the
  output value, where inputs and constants have depth `0` and a gate has
  depth one more than the maximum depth of its inputs.

* A language is in nonuniform TC0 when there are constants `c`, `k`, `d` such
  that for every input length `n` some circuit as above, of size at most
  `(c + 1) * (n + 1) ^ (k + 1)` and depth at most `d`, agrees with the
  language on all inputs of length `n`. The circuit for each `n` is arbitrary:
  no uniformity condition is imposed.
-/

namespace OMA.S_nexp_not_in_tc0

/-- Bit strings. -/
abbrev Bits := List Bool

/-- A language: a predicate on bit strings. -/
abbrev Lang := Bits → Prop

/-- How a tape head moves in one step. -/
inductive Motion where
  | left
  | stay
  | right
deriving DecidableEq

/-- The new head position after a move. -/
def Motion.shift (p : Int) : Motion → Int
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- What the input head sees: an endmarker, or one input bit. -/
inductive InSym where
  | left
  | right
  | bit (b : Bool)

/-- One operation of a machine: halt with an answer, or take a step to a new
state, moving the input head, writing one symbol on each work tape and moving
each work head. -/
inductive Operation (Q S I : Type) where
  | halt (answer : Bool)
  | step (state : Q) (input : Motion) (write : I → S) (move : I → Motion)

/-- A transition offers either one operation, or a nondeterministic choice
between two operations. -/
inductive Branch (A : Type) where
  | one (a : A)
  | two (a b : A)

/-- A nondeterministic multitape Turing machine with finitely many states,
work symbols and work tapes. Symbol `0` is the blank. -/
structure TM where
  states : Nat
  symbols : Nat
  tapes : Nat
  table : Fin (states + 1) → InSym → (Fin tapes → Fin (symbols + 1)) →
    Branch (Operation (Fin (states + 1)) (Fin (symbols + 1)) (Fin tapes))

/-- A configuration: current state, input head position, work head positions,
work tape contents, and how many nondeterministic choices have been consumed. -/
structure Config (M : TM) where
  q : Fin (M.states + 1)
  p : Int
  head : Fin M.tapes → Int
  tape : Fin M.tapes → Int → Fin (M.symbols + 1)
  used : Nat

/-- The initial configuration: state `0`, all heads at position `0`, all work
tapes blank. -/
def initial (M : TM) : Config M :=
  ⟨0, 0, fun _ => 0, fun _ _ => 0, 0⟩

/-- The input symbol at position `p`: the left endmarker at position `0` (and
below), the right endmarker past the end of the input, and otherwise the
input bit at that position. -/
def symbolAt (x : Bits) (p : Int) : InSym :=
  if p ≤ 0 then .left
  else match x[p.toNat - 1]? with
    | none => .right
    | some b => .bit b

/-- Run the machine on input `x` for at most `fuel` steps, resolving each
binary choice by the next bit of `choices`. Returns the halting answer, or
`none` if the fuel runs out first. -/
def TM.exec (M : TM) (x : Bits) (choices : Nat → Bool) :
    Nat → Config M → Option Bool
  | 0, _ => none
  | fuel + 1, s =>
    let selection := M.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i))
    let (op, used) := match selection with
      | .one op => (op, s.used)
      | .two a b =>
        let pick := choices s.used
        (if pick then b else a, s.used + 1)
    match op with
    | .halt yes => some yes
    | .step q idir write move =>
      let head' : Fin M.tapes → Int := fun i => Motion.shift (s.head i) (move i)
      M.exec x choices fuel
        { s with
          q := q
          p := max 0 (min ((x.length + 1 : Nat) : Int) (Motion.shift s.p idir))
          head := head'
          tape := fun i j => if j = s.head i then write i else s.tape i j
          used := used }

/-- A language is in NEXP when some nondeterministic machine as above decides
it with every choice sequence halting within `(c + 1) * 2 ^ ((n + 1) ^ (d + 1))`
steps on inputs of length `n`, accepting exactly the strings in the language. -/
def InNEXP (L : Lang) : Prop :=
  ∃ (M : TM) (c d : Nat), ∀ x : Bits,
    (∀ choices : Nat → Bool, ∃ t : Nat,
      t ≤ (c + 1) * 2 ^ ((x.length + 1) ^ (d + 1)) ∧
      ∃ yes : Bool, M.exec x choices t (initial M) = some yes) ∧
    (L x ↔ ∃ (choices : Nat → Bool) (t : Nat),
      M.exec x choices t (initial M) = some true)

/-- The gate kinds allowed in a TC0 circuit. -/
inductive Kind where
  | and
  | or
  | neg
  | majority
deriving DecidableEq

/-- One gate: its kind, and the indices of the earlier values it reads. -/
structure Gate where
  kind : Kind
  wires : List Nat

/-- A circuit: a list of gates, and the index of the output value. -/
structure Circuit where
  gates : List Gate
  out : Nat

/-- NOT reads exactly one earlier value; AND, OR and MAJORITY read a nonempty
list of earlier values (unbounded fan-in). -/
def Gate.legal (g : Gate) : Prop :=
  match g.kind with
  | .neg => g.wires.length = 1
  | _ => g.wires ≠ []

/-- A circuit is valid for input length `n` when every gate is legal, every
wire reads an input, a constant or an earlier gate (gate `i` may read indices
below `n + 2 + i`), and the output index is among the available values. -/
def Circuit.valid (C : Circuit) (n : Nat) : Prop :=
  (∀ (i : Nat) (h : i < C.gates.length), let g := C.gates[i]'h
    g.legal ∧ ∀ j ∈ g.wires, j < n + 2 + i) ∧
  C.out < n + 2 + C.gates.length

/-- Evaluate a gate kind on its input values. MAJORITY is `true` exactly when
at least half of the inputs are `true`, so ties go to `true`. -/
def Kind.eval : Kind → Bits → Bool
  | .and, v => v.all id
  | .or, v => v.any id
  | .neg, v => !v[0]?.getD false
  | .majority, v => decide (v.length ≤ 2 * v.count true)

/-- All values in a circuit on input `x`: the input bits, the constants
`false` and `true`, then each gate's output in order. -/
def Circuit.values (C : Circuit) (x : Bits) : Bits :=
  C.gates.foldl
    (fun prev g => prev ++ [g.kind.eval (g.wires.map fun i => prev.getD i false)])
    (x ++ [false, true])

/-- The output of a circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : Bits) : Bool :=
  (C.values x).getD C.out false

/-- The depths of all values in a circuit for input length `n`: inputs and
constants have depth `0`, and each gate has depth one more than the maximum
depth of the values it reads. -/
def Circuit.depths (C : Circuit) (n : Nat) : List Nat :=
  C.gates.foldl
    (fun prev g =>
      prev ++ [1 + (g.wires.map fun i => prev.getD i 0).foldl max 0])
    (List.replicate (n + 2) 0)

/-- The depth of a circuit: the depth of its output value. -/
def Circuit.depth (C : Circuit) (n : Nat) : Nat :=
  (C.depths n).getD C.out 0

/-- The size of a circuit: its number of gates plus its total number of
wires. -/
def Circuit.size (C : Circuit) : Nat :=
  C.gates.length + (C.gates.map fun g => g.wires.length).sum

/-- A language is in nonuniform TC0 when there are constants `c`, `k`, `d`
such that every input length `n` has a valid circuit of size at most
`(c + 1) * (n + 1) ^ (k + 1)` and depth at most `d` agreeing with the
language on all inputs of length `n`. -/
def InTC0 (L : Lang) : Prop :=
  ∃ c k d : Nat, ∀ n : Nat, ∃ C : Circuit,
    C.valid n ∧
    C.size ≤ (c + 1) * (n + 1) ^ (k + 1) ∧
    C.depth n ≤ d ∧
    ∀ x : Bits, x.length = n → (C.eval x = true ↔ L x)

theorem main : ∃ L : Lang, InNEXP L ∧ ¬ InTC0 L := by
  sorry

end OMA.S_nexp_not_in_tc0
