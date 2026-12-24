import Mathlib

/-!
# Is the Minimum Circuit Size Problem NP-complete?

Source: Kabanets and Cai, Circuit minimization problem, STOC 2000; Hirahara and Ilango,
FOCS 2025, https://doi.org/10.1109/focs63196.2025.00087 (conditional NP-hardness).
Reference: TCS500 (TCS-4786),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Circuits.lean#L74
Problem: https://lefttosolve.com/cs/p/mcsp-np-complete
Credit: @nlhoahiep

MCSP: given the full truth table `T` of a Boolean function on `n` variables (a bit string of
length `2 ^ n`) and a number `s`, decide whether some Boolean circuit with at most `s` gates
computes it. MCSP is in NP. Open question: is it NP-complete under deterministic
polynomial-time many-one (Karp) reductions, i.e. is there a polynomial-time map `g` with
`x ∈ SAT ↔ g x ∈ MCSP` for every bit string `x`?

Conventions:
* Circuits are over the De Morgan basis: fan-in-2 AND and OR gates and fan-in-1 NOT gates; the
  constants `0` and `1` are available for free; the size is the number of gates. A circuit on
  `n` inputs is a list of gates; wire `i < n` is input `x_i`, wire `n` is the constant `false`,
  wire `n + 1` the constant `true`, and wire `n + 2 + k` is the output of gate `k`, whose own
  wires must be smaller than `n + 2 + k`. One wire is the output.
* The truth table `T` lists the values on the inputs `a = 0, 1, …, 2 ^ n - 1`, where input `a`
  sets `x_i` to bit `i` of `a` (`Nat.testBit a i`).
* An MCSP instance `(T, s)` is encoded as `T` with every bit doubled (`b ↦ [true, b]`), then
  `[false, false]`, then `s` in binary (`Nat.bits s`, least significant bit first).
* A CNF formula is a list of clauses, a clause a list of literals `(i, b)` (the variable `x_i`
  if `b = true`, its negation if `b = false`). It is encoded with the two-bit symbols
  `[true, d]` (digit `d`), `[false, false]` (end of literal) and `[false, true]` (end of
  clause): a literal `(i, b)` is the digit `b`, the digits of `Nat.bits i`, then end of literal;
  a clause is its literals, then end of clause; a formula is its clauses in order.
* Bit strings that encode no instance are no-instances of SAT and of MCSP.
* Polynomial-time maps are Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool`, with
  finite stack alphabets.
* `main` states that SAT reduces to MCSP by a polynomial-time many-one reduction; since MCSP is in
  NP, this is NP-completeness. Its negation answers the question too.
-/

namespace OMA.S_mcsp_np_complete

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-! ### SAT -/

/-- A literal `(i, b)`: the variable `x_i` if `b = true`, its negation if `b = false`. -/
abbrev Literal := ℕ × Bool

/-- A CNF formula: a list of clauses, each a list of literals. -/
abbrev CNF := List (List Literal)

/-- The assignment `a` satisfies the formula: every clause has a true literal. -/
def CNF.Satisfies (φ : CNF) (a : ℕ → Bool) : Prop :=
  ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- Encoding of a literal. -/
def encodeLiteral (l : Literal) : List Bool :=
  digit l.2 ++ (Nat.bits l.1).flatMap digit ++ [false, false]

/-- Encoding of a clause. -/
def encodeClause (c : List Literal) : List Bool :=
  c.flatMap encodeLiteral ++ [false, true]

/-- Encoding of a CNF formula. -/
def encodeCNF (φ : CNF) : List Bool :=
  φ.flatMap encodeClause

/-- The SAT language: encodings of satisfiable CNF formulas. -/
def SAT (x : List Bool) : Prop :=
  ∃ φ : CNF, x = encodeCNF φ ∧ ∃ a : ℕ → Bool, φ.Satisfies a

/-! ### MCSP -/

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

/-- A circuit: its gates in order and its output wire. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- On `n` inputs, every gate reads only earlier wires and the output is a wire. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ k : Fin C.gates.length, ∀ w ∈ C.gates[k].wires, w < n + 2 + k.val) ∧
    C.out < n + 2 + C.gates.length

/-- The values of all wires on input `x` (inputs, the constants `false` and `true`, gates). -/
def Circuit.wireValues (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])

/-- The output of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wireValues x).getD C.out false

/-- Input number `a` on `n` variables: `x_i` is bit `i` of `a`. -/
def inputOf (n a : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => a.testBit i

/-- The circuit computes the truth table `T` on `n` variables. -/
def Circuit.Computes (C : Circuit) (n : ℕ) (T : List Bool) : Prop :=
  ∀ a : Fin (2 ^ n), C.eval (inputOf n a) = T.getD a false

/-- Encoding of an MCSP instance `(T, s)`. -/
def encodeMCSP (T : List Bool) (s : ℕ) : List Bool :=
  T.flatMap (fun b => [true, b]) ++ [false, false] ++ Nat.bits s

/-- The MCSP language: a truth table of length `2 ^ n` and a size `s` such that some valid
circuit with at most `s` gates computes it. -/
def MCSP (x : List Bool) : Prop :=
  ∃ (n : ℕ) (T : List Bool) (s : ℕ), T.length = 2 ^ n ∧ x = encodeMCSP T s ∧
    ∃ C : Circuit, C.Valid n ∧ C.gates.length ≤ s ∧ C.Computes n T

/-- SAT has a deterministic polynomial-time many-one reduction to MCSP, i.e. MCSP is
NP-complete. (A proof of the negation answers the question too.) -/
theorem main : ∃ g : List Bool → List Bool, PolyTimeFun g ∧ ∀ x, SAT x ↔ MCSP (g x) := by
  sorry

end OMA.S_mcsp_np_complete
