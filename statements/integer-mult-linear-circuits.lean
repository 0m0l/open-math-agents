import Mathlib

/-!
# Linear-size Boolean circuits for integer multiplication?

Source: D. Harvey and J. van der Hoeven, Integer multiplication in time O(n log n), Ann. of Math.
193 (2021) (circuits of size `O(n log n)`); no superlinear lower bound is known.
Problem: https://lefttosolve.com/cs/p/integer-mult-linear-circuits
Credit: @nlhoahiep

Is there a constant `C` such that for all large `n` some circuit of AND, OR, NOT gates with at
most `C · n` gates multiplies two `n`-bit integers?

Conventions:
* Circuits are over the De Morgan basis: fan-in-2 AND and OR gates and fan-in-1 NOT gates; the
  constants `0` and `1` are available for free; the size is the number of gates. A circuit on
  `N` inputs is a list of gates; wire `i < N` is input `i`, wire `N` is the constant `false`, wire
  `N + 1` the constant `true`, and wire `N + 2 + k` is the output of gate `k`, whose own wires must
  be smaller than `N + 2 + k`. A list of wires is the output.
* Multiplication of `n`-bit integers: the `2n` inputs are the bits of `a` then the bits of `b`,
  least significant first; the `2n` outputs are the bits of `a · b`, least significant first.
* `main` states that such a constant exists. Its negation (a superlinear lower bound) answers the
  question too.
-/

namespace OMA.S_integer_mult_linear_circuits

/-- A gate of a De Morgan circuit, with the indices of the wires it reads. -/
inductive Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and i j => [i, j]
  | .or i j => [i, j]
  | .not i => [i]

/-- A circuit: its gates in order and its output wires. -/
structure Circuit where
  gates : List Gate
  outs : List ℕ

/-- On `n` inputs, every gate reads only earlier wires and the outputs are wires. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ k : Fin C.gates.length, ∀ w ∈ C.gates[k].wires, w < n + 2 + k.val) ∧
    ∀ o ∈ C.outs, o < n + 2 + C.gates.length

/-- The values of all wires on input `x` (inputs, the constants `false` and `true`, gates). -/
def Circuit.wireValues (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])

/-- The outputs of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : List Bool :=
  C.outs.map fun o => (C.wireValues x).getD o false

/-- The `n` bits of `a`, least significant first. -/
def bitsOf (n a : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => a.testBit i

/-- The circuit multiplies `n`-bit integers. -/
def Multiplies (C : Circuit) (n : ℕ) : Prop :=
  ∀ a b : ℕ, a < 2 ^ n → b < 2 ^ n → C.eval (bitsOf n a ++ bitsOf n b) = bitsOf (2 * n) (a * b)

/-- For some constant `C` and all large `n`, a De Morgan circuit with at most `C · n` gates
multiplies `n`-bit integers. (A proof of the negation answers the question too.) -/
theorem main : ∃ C N₀ : ℕ, ∀ n ≥ N₀, ∃ K : Circuit, K.Valid (2 * n) ∧ K.gates.length ≤ C * n ∧
    Multiplies K n := by
  sorry

end OMA.S_integer_mult_linear_circuits
