import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# One-way functions from $\mathrm{P} \ne \mathrm{NP}$

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @592pmp4wyd-dot

Does $\mathrm{P} \ne \mathrm{NP}$ imply that one-way functions exist?

The model mirrors the TCS500 Atlas formalization of this problem
(`tcs0022`, with `oneWay true false`): a concrete finite multitape Turing
machine model, polynomial time bounds of the form `B * (t + 1) ^ k`, the
frame tuple encoding, and a randomized polynomial-time inverter (a sampler
using a fixed polynomial number of fair coins, computed in polynomial time
from its input and coin string). The inverter is given the tuple
`(1^n, f x, ε)` (no advice: the uniform case) for a uniformly random
`x ∈ {0,1}^n`, and succeeds when it outputs some `z` of length exactly `n`
with `f z = f x`; the success probability, averaged over `x` and the
inverter's coins, must be negligible in `n`. The hypothesis is that some
language is in NP but not in P, with NP given by a polynomial-time verifier
and polynomially bounded certificates under the same tuple encoding.
-/

namespace OMA.S_tcs500_0022_one_way_functions_from_p_ne_np

open scoped BigOperators

/-- A binary word. -/
abbrev Word := List Bool

/-- The Boolean cube `{0,1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Self-delimiting framing of a word: its length in unary, a `false`
separator, then the word itself. -/
def frame (x : Word) : Word := List.replicate x.length true ++ [false] ++ x

/-- Tuple encoding by framing each component. -/
def tuple (xs : List Word) : Word := xs.flatMap frame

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

/-- A language is a predicate on words. -/
abbrev Language := Word → Prop

/-- `L` is in P: some machine outputs the single bit `true` exactly on the
words in `L`, within a polynomial number of steps. -/
def InP (L : Language) : Prop :=
  ∃ M : TM, ∃ B k : ℕ, ∀ w,
    ∃ b : Bool, det M w (polyBound B k w.length) = some [b] ∧ (b = true ↔ L w)

/-- `L` is in NP: there is a polynomial-time verifier language `V` such that
`w ∈ L` iff some certificate of length at most `B * (|w| + 1) ^ k` makes
the tuple `(w, cert)` belong to `V`. -/
def InNP (L : Language) : Prop :=
  ∃ (V : Language) (B k : ℕ), InP V ∧ ∀ w,
    L w ↔ ∃ cert : Word, cert.length ≤ polyBound B k w.length ∧
      V (tuple [w, cert])

/-- `p` is negligible: eventually below `1 / n ^ d` for every `d ≥ 1`. -/
def negligible (p : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ≥ 1 → ∃ N : ℕ, ∀ n ≥ N, p n ≤ 1 / (n : ℝ) ^ d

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

/-- `f` is a (uniform, length-requiring) one-way function: `f` is in `FP`,
and for every polynomial-time randomized inverter `I`, the probability —
over uniform `x ∈ {0,1}^n` and `I`'s coins, with `I` given the tuple
`(1^n, f x, ε)` and no advice — that `I` outputs a word `z` of length
exactly `n` with `f z = f x` is negligible in `n`. -/
def OneWay (f : Word → Word) : Prop :=
  FP f ∧ ∀ I : Sampler, fastSampler I →
    negligible (fun n => avg n (fun x =>
      let v := f (List.ofFn x)
      mean I (tuple [unary n, v, []]) (fun z =>
        indicator (z.length = n ∧ f z = v))))

/-- Does $\mathrm{P} \ne \mathrm{NP}$ imply that one-way functions exist? -/
theorem main : (∃ L : Language, InNP L ∧ ¬ InP L) → ∃ f : Word → Word, OneWay f := by
  sorry

end OMA.S_tcs500_0022_one_way_functions_from_p_ne_np
