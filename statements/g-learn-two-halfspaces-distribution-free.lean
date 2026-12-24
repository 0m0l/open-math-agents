import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order

/-!
# Distribution-free improper learning of two unrestricted halfspaces

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @592pmp4wyd-dot

Is the intersection of two halfspaces PAC learnable (improperly,
distribution-free) in polynomial time?

The model mirrors the TCS500 Atlas formalization of this problem
(`tcs7293`): a single randomized learner, computed in polynomial time by a
concrete finite multitape Turing machine from its input and a fixed
polynomial number of fair coins, must work for every `n ≥ 1`, every
description bound `B`, every rational `0 < ε < 1/2`, every distribution
`D` on the Boolean cube `{0,1}^n`, and every target `f` that is the
intersection of two integer-weight halfspaces
`a ≤ ∑ i, w i * x i` and `b ≤ ∑ i, v i * x i` whose total description
length (self-delimiting binary encodings of both weight vectors and both
thresholds) is at most `B`. The learner receives the parameters
`(1^n, 1^B, ε)` together with
`m = C * (n + B + ⌈1/ε⌉ + |enc ε| + 1) ^ a` labelled examples drawn
independently from `D` (supplying them up front simulates an example
oracle: unused examples may be ignored), and must always output the code
of a valid Boolean circuit on `n` inputs with one output — improper
learning, since the hypothesis need not be an intersection of halfspaces,
but it is polynomial-time evaluable. With probability at least `2/3` over
the samples and the learner's coins, the output circuit must have
`D`-error at most `ε` against `f`.
-/

namespace OMA.S_g_learn_two_halfspaces_distribution_free

open scoped BigOperators

/-- A binary word. -/
abbrev Word := List Bool

/-- The Boolean cube `{0,1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Binary digits of `n + 1`, most significant first (so `0` has a nonempty
encoding). -/
def natBits (n : ℕ) : Word :=
  (List.range ((n + 1).log2 + 1)).reverse.map (n + 1).testBit

/-- Self-delimiting framing of a word: its length in unary, a `false`
separator, then the word itself. -/
def frame (x : Word) : Word := List.replicate x.length true ++ [false] ++ x

/-- Self-delimiting encoding of a natural number. -/
def encNat (n : ℕ) : Word := frame (natBits n)

/-- Self-delimiting signed encoding of an integer: a sign bit, then the
encoding of its absolute value. -/
def encInt (z : ℤ) : Word := decide (z < 0) :: encNat z.natAbs

/-- Encoding of a rational: its numerator and denominator. -/
def encRat (r : ℚ) : Word := encInt r.num ++ encNat r.den

/-- Tuple encoding by framing each component. -/
def tuple (xs : List Word) : Word := xs.flatMap frame

/-- Encoding of a finite vector by concatenating the encodings of its
entries. -/
def vector {n : ℕ} {α : Type} (enc : α → Word) (x : Fin n → α) : Word :=
  (List.ofFn x).flatMap enc

/-- Unary encoding of a natural number. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Polynomial bound `B * (t + 1) ^ k`. -/
def polyBound (B k t : ℕ) : ℕ := B * (t + 1) ^ k

/-- Head moves of a Turing machine. -/
inductive Move
  | left
  | stay
  | right

/-- One step of a Turing machine: halt, or move to a next state writing one
symbol per tape, moving each head by at most one cell, and optionally
appending one output bit. -/
inductive Action (state cell tapes : Type) where
  | halt
  | step (next : state) (write : tapes → cell) (move : tapes → Move)
      (out : Option Bool)

/-- A finite multitape Turing machine. It has `states + 1` states,
`symbols + 3` tape symbols (blank, `false`, `true`, and `symbols` extra
work symbols) and `tapes + 1` tapes. The transition table is a fixed finite
function of the state, the symbols under the heads, and one fair coin bit
per step; deterministic computations use the all-`false` coin sequence. -/
structure TM where
  states : ℕ
  symbols : ℕ
  tapes : ℕ
  table : Fin (states + 1) → (Fin (tapes + 1) → Fin (symbols + 3)) → Bool →
    Action (Fin (states + 1)) (Fin (symbols + 3)) (Fin (tapes + 1))

/-- A configuration of a machine `M`. -/
structure Config (M : TM) where
  q : Fin (M.states + 1)
  head : Fin (M.tapes + 1) → ℤ
  cells : Fin (M.tapes + 1) → ℤ → Fin (M.symbols + 3)
  revOutput : Word

/-- The initial configuration on input `w`: state `0`, all heads at cell `0`,
the input written on tape `0` starting at cell `0` (`false ↦ 1`,
`true ↦ 2`, blank `0` elsewhere), empty output. -/
def initial (M : TM) (w : Word) : Config M :=
  ⟨0, fun _ => 0, fun i pos => if i = 0 ∧ pos ≥ 0 then
    match w[pos.toNat]? with
    | none => 0
    | some false => 1
    | some true => 2
    else 0, []⟩

/-- Run `M` for at most `t` steps with coin sequence `r`; `some` output word
if it halts within the fuel, `none` otherwise. -/
def sim (M : TM) : ℕ → (ℕ → Bool) → Config M → Option Word
  | 0, _, _ => none
  | t + 1, r, s => match M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | .halt => some s.revOutput.reverse
    | .step next wr mv out => sim M t (fun j => r (j + 1)) {
        q := next
        head := fun i => match mv i with
          | .left => s.head i - 1
          | .stay => s.head i
          | .right => s.head i + 1
        cells := fun i j => if j = s.head i then wr i else s.cells i j
        revOutput := out.toList ++ s.revOutput }

/-- Deterministic run: all coin bits are `false`. -/
def det (M : TM) (w : Word) (t : ℕ) : Option Word :=
  sim M t (fun _ => false) (initial M w)

/-- `f` is computable in deterministic polynomial time: some machine halts
with output `f w` within `B * (|w| + 1) ^ k` steps on every input `w`. -/
def FP (f : Word → Word) : Prop :=
  ∃ M : TM, ∃ B k : ℕ, ∀ w, det M w (polyBound B k w.length) = some (f w)

/-- A Boolean circuit gate: a constant, or NOT / AND / OR of earlier values
(inputs first, then earlier gate outputs, by index). -/
inductive Gate where
  | constB (b : Bool)
  | notB (a : ℕ)
  | andB (a b : ℕ)
  | orB (a b : ℕ)
  deriving DecidableEq

/-- The indices a gate reads. -/
def Gate.refs : Gate → List ℕ
  | .constB _ => []
  | .notB i => [i]
  | .andB i j => [i, j]
  | .orB i j => [i, j]

/-- The tag of a gate in the circuit encoding. -/
def Gate.tag : Gate → ℕ
  | .constB false => 0
  | .constB true => 1
  | .notB _ => 2
  | .andB _ _ => 3
  | .orB _ _ => 4

/-- Evaluate a gate on the list of values computed so far. -/
def Gate.eval (env : List Bool) : Gate → Bool
  | .constB b => b
  | .notB i => !(env[i]?.getD false)
  | .andB i j => env[i]?.getD false && env[j]?.getD false
  | .orB i j => env[i]?.getD false || env[j]?.getD false

/-- A Boolean circuit: `inputs` input bits, a list of gates, and designated
output indices. -/
structure BC where
  inputs : ℕ
  gates : List Gate
  outputs : List ℕ

/-- A circuit is valid when every gate reads only inputs and earlier gate
outputs, and every output index refers to an input or a gate output. -/
def BC.valid (c : BC) : Prop :=
  (∀ i : Fin c.gates.length, ∀ a ∈ c.gates[i].refs, a < c.inputs + i) ∧
    ∀ j ∈ c.outputs, j < c.inputs + c.gates.length

/-- Run a circuit on an input word, producing its output bits. -/
def BC.run (c : BC) (input : Word) : Word :=
  let ws := c.gates.foldl (fun env g => env ++ [g.eval env]) input
  c.outputs.map (fun j => ws[j]?.getD false)

/-- The explicit encoding of a circuit. -/
def BC.code (c : BC) : Word :=
  encNat c.inputs ++ encNat c.gates.length ++
    c.gates.flatMap (fun g => encNat g.tag ++ g.refs.flatMap encNat) ++
    encNat c.outputs.length ++ c.outputs.flatMap encNat

/-- Average of `f` over the uniform distribution on `{0,1}^n`. -/
noncomputable def avg (n : ℕ) (f : Cube n → ℝ) : ℝ := (∑ x, f x) / (2 : ℝ) ^ n

/-- Indicator of a proposition, as a real number. -/
noncomputable def indicator (P : Prop) : ℝ := by
  classical exact if P then 1 else 0

/-- A sampler: on input `x` and a coin string of the prescribed length
`polyBound B k |x|`, it produces an output word. -/
structure Sampler where
  B : ℕ
  k : ℕ
  sample : Word → Word → Word

/-- The number of fair coins the sampler uses on input `x`. -/
def randLen (s : Sampler) (x : Word) : ℕ := polyBound s.B s.k x.length

/-- Expected value of `F` applied to the sampler's output on input `x`,
averaged over its uniform coin string. -/
noncomputable def mean (s : Sampler) (x : Word) (F : Word → ℝ) : ℝ :=
  avg (randLen s x) (fun r => F (s.sample x (List.ofFn r)))

/-- The sampler is polynomial-time: some `FP` function computes its output
from the tuple of its input and its coin string, for every coin string of
the prescribed length. -/
def fastSampler (s : Sampler) : Prop :=
  ∃ F : Word → Word, FP F ∧ ∀ x r, r.length = randLen s x →
    F (tuple [x, r]) = s.sample x r

/-- `D` is a probability distribution on a finite type. -/
def distribution {α : Type} [Fintype α] (D : α → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ ∑ x, D x = 1

/-- `f` is the intersection of two integer-weight halfspaces on `{0,1}^n`
whose total description length is at most `B`. Equality is positive:
`f x = true` exactly when both thresholds are met. -/
def twoHalfspaces (n B : ℕ) (f : Cube n → Bool) : Prop :=
  ∃ (w v : Fin n → ℤ) (a b : ℤ),
    (vector encInt w ++ vector encInt v ++ encInt a ++ encInt b).length ≤ B ∧
      ∀ x, f x = true ↔
        a ≤ ∑ i, (if x i then w i else 0) ∧ b ≤ ∑ i, (if x i then v i else 0)

/-- The prediction of a one-output circuit on `x` (defaulting to `false` if
it produces no output). -/
def prediction (c : BC) {n : ℕ} (x : Cube n) : Bool :=
  (c.run (List.ofFn x)).head?.getD false

/-- The learner's input: the parameters, framed, together with the labelled
examples `xᵢ` each followed by its label `f xᵢ`, concatenated. -/
def trainingInput {n m : ℕ} (params : Word) (f : Cube n → Bool)
    (xs : Fin m → Cube n) : Word :=
  tuple [params,
    (List.ofFn (fun i => (List.ofFn (xs i)) ++ [f (xs i)])).flatten]

/-- On this input, whatever its coins, the learner outputs the code of a
valid circuit with `n` inputs and exactly one output. -/
def outputsCircuit (learner : Sampler) (n : ℕ) (input : Word) : Prop :=
  ∀ coins : Cube (randLen learner input), ∃ h : BC, h.valid ∧ h.inputs = n ∧
    h.outputs.length = 1 ∧ h.code = learner.sample input (List.ofFn coins)

/-- The success probability of the learner: over `samples` independent
examples from `D` and its own coins, the probability that it outputs a
valid one-output circuit on `n` inputs whose `D`-error against `f` is at
most `err`. -/
noncomputable def fit (learner : Sampler) (params : Word) {n : ℕ}
    (f : Cube n → Bool) (D : Cube n → ℝ) (samples : ℕ) (err : ℝ) : ℝ :=
  ∑ xs : Fin samples → Cube n, (∏ i, D (xs i)) *
    mean learner (trainingInput params f xs) (fun output =>
      indicator (∃ h : BC, h.valid ∧ h.inputs = n ∧ h.outputs.length = 1 ∧
        h.code = output ∧
        ∑ x, D x * indicator (prediction h x ≠ f x) ≤ err))

/-- Is the intersection of two halfspaces PAC learnable (improperly,
distribution-free) in polynomial time? -/
theorem main : ∃ (learner : Sampler) (C a : ℕ), fastSampler learner ∧
    ∀ (n B : ℕ) (ε : ℚ), 1 ≤ n → 0 < ε → ε < 1 / 2 →
      ∀ (f : Cube n → Bool) (D : Cube n → ℝ),
        twoHalfspaces n B f → distribution D →
        let params := tuple [unary n, unary B, encRat ε]
        let m := polyBound C a (n + B + ⌈ε⁻¹⌉₊ + (encRat ε).length)
        (∀ xs : Fin m → Cube n,
          outputsCircuit learner n (trainingInput params f xs)) ∧
        fit learner params f D m (ε : ℝ) ≥ 2 / 3 := by
  sorry

end OMA.S_g_learn_two_halfspaces_distribution_free
