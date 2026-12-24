import Mathlib

/-!
# Is MAJORITY outside ACC0?

Source: https://arxiv.org/abs/2609.34029
Reference: TCS500 (TCS-1056), https://vaclavrozhon.github.io/TCS500/
Credit: @sbkoth

Open problem: for every modulus `m ≥ 2`, depth bound `d`, and polynomial size bound `p`,
does there exist arbitrarily large `n` such that no depth-`d`, size-`p(n)` unbounded-fan-in
circuit of `AND`, `OR`, `NOT`, and `MOD_m` gates computes `MAJORITY` on `n` bits?

Conventions:
* An `ACCCircuit n` is a straight-line DAG represented as a list of gates `ACCGate n`,
  supporting arbitrary sharing of subcircuits. Gate references index into preceding gates
  (out-of-range references evaluate to `false`).
* `MOD_m` outputs `true` iff the number of `true` inputs is divisible by `m`. (With
  `const`, `not`, and repeated wires, this recognizes arbitrary modular residues up to
  constant depth overhead, so it defines the same class `ACC⁰[m]`.)
* `circuitSize` counts gates plus total input wires so that repeated wires into `MOD_m`
  gates are properly charged.
* `circuitDepth` assigns depth `0` to constants and inputs, and `1 + max child depth` to
  compound gates.
* `majority` returns `true` iff at least half of the `n` input bits are `true`
  (`n ≤ 2 * #{i | x i = true}`).
* `main` includes `∀ N : ℕ, ∃ n ≥ N, ...` to express the asymptotic separation (preventing
  trivialization at `n = 0` when `p.eval 0 = 0`). A proof of either `main` or its negation
  resolves the problem.
-/

namespace OMA.S_majority_not_in_acc0

/-- A gate in an unbounded-fan-in `ACC⁰[m]` circuit on `n` input bits. -/
inductive ACCGate (n : ℕ) : Type
  | const (val : Bool) : ACCGate n
  | input (i : Fin n) : ACCGate n
  | not (g : ℕ) : ACCGate n
  | and (gs : List ℕ) : ACCGate n
  | or (gs : List ℕ) : ACCGate n
  | mod (gs : List ℕ) : ACCGate n

/-- A straight-line DAG circuit over `{AND, OR, NOT, MOD_m}` on `n` Boolean inputs. -/
abbrev ACCCircuit (n : ℕ) : Type := List (ACCGate n)

/-- Number of input wires entering a gate. -/
def gateFanIn {n : ℕ} : ACCGate n → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not _ => 1
  | .and gs => gs.length
  | .or gs => gs.length
  | .mod gs => gs.length

/-- Circuit size: number of gates plus total wire count. -/
def circuitSize {n : ℕ} (C : ACCCircuit n) : ℕ :=
  C.length + (C.map gateFanIn).sum

/-- Depth of a single gate given the depths of preceding gates. -/
def gateDepth {n : ℕ} (depths : List ℕ) : ACCGate n → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not g => depths.getD g 0 + 1
  | .and gs => gs.foldl (fun acc g => max acc (depths.getD g 0)) 0 + 1
  | .or gs => gs.foldl (fun acc g => max acc (depths.getD g 0)) 0 + 1
  | .mod gs => gs.foldl (fun acc g => max acc (depths.getD g 0)) 0 + 1

/-- Compute depths of all gates in left-to-right order. -/
def circuitDepthsAux {n : ℕ} : List (ACCGate n) → List ℕ → List ℕ
  | [], acc => acc
  | g :: rest, acc => circuitDepthsAux rest (acc ++ [gateDepth acc g])

/-- Depth of the circuit (depth of its output/last gate, or `0` if empty). -/
def circuitDepth {n : ℕ} (C : ACCCircuit n) : ℕ :=
  (circuitDepthsAux C []).getLastD 0

/-- Evaluate a single gate for modulus `m` on input `x` given preceding gate values. -/
def evalGate {n : ℕ} (m : ℕ) (x : Fin n → Bool) (prev : List Bool) : ACCGate n → Bool
  | .const v => v
  | .input i => x i
  | .not g => !(prev.getD g false)
  | .and gs => gs.all (fun g => prev.getD g false)
  | .or gs => gs.any (fun g => prev.getD g false)
  | .mod gs => (gs.countP (fun g => prev.getD g false)) % m == 0

/-- Evaluate all gates in left-to-right order. -/
def evalCircuitAux {n : ℕ} (m : ℕ) (x : Fin n → Bool) :
    List (ACCGate n) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalCircuitAux m x rest (acc ++ [evalGate m x acc g])

/-- Output of `ACC⁰[m]` circuit `C` on input `x` (the last gate's value, or `false` if
empty). -/
def evalCircuit {n : ℕ} (m : ℕ) (C : ACCCircuit n) (x : Fin n → Bool) : Bool :=
  (evalCircuitAux m x C []).getLastD false

/-- The `MAJORITY` Boolean function on `n` bits: `true` iff at least half are `true`. -/
def majority {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (n ≤ 2 * (Finset.univ.filter (fun i : Fin n => x i = true)).card)

/-- For every modulus `m ≥ 2`, depth `d`, polynomial size bound `p`, and threshold `N`,
does there exist `n ≥ N` such that no depth-`≤ d`, size-`≤ p(n)` unbounded-fan-in
`ACC⁰[m]` circuit computes `MAJORITY` on `n` bits? (A proof of either this statement or its
negation resolves the problem.) -/
theorem main :
    ∀ m : ℕ, 2 ≤ m →
      ∀ (d : ℕ) (p : Polynomial ℕ) (N : ℕ),
        ∃ n : ℕ, N ≤ n ∧
          ∀ C : ACCCircuit n,
            circuitDepth C ≤ d →
            circuitSize C ≤ p.eval n →
            ∃ x : Fin n → Bool, evalCircuit m C x ≠ majority x := by
  sorry

end OMA.S_majority_not_in_acc0
