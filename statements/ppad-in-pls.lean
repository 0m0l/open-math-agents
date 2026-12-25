import Mathlib

/-!
# Does PPAD reduce to PLS?

Source: https://arxiv.org/abs/2011.01929
Credit: @nlhoahiep

Question, as the problem states it: "Does every total search problem in PPAD (end-of-line) reduce in
polynomial time to a problem in PLS (local search)?"

Conventions:
* A search problem is a relation `R x y` between bit strings; it is total when every `x` has a
  solution, and polynomially balanced with a polynomial-time checkable relation, as usual for TFNP.
* `END-OF-LINE` is the canonical `PPAD` problem: an instance is a pair of circuits `S, P` on `n`
  bits (successor and predecessor) with `S(0ⁿ) ≠ 0ⁿ` and `P(S(0ⁿ)) = 0ⁿ`; a solution is a vertex
  `v ≠ 0ⁿ` with `P(S(v)) ≠ v` or `S(P(v)) ≠ v`, or `v = 0ⁿ` with `P(S(0ⁿ)) ≠ 0ⁿ`. Circuits are
  fan-in-2 lists of gates over the 16 binary operations, with `n` outputs (`Circuit`, `run`).
* `LOCAL-SEARCH` is the canonical `PLS` problem: an instance is a circuit `N` on `n` bits
  (neighbourhood) and a circuit `C` with one output block read as a natural number (cost); a
  solution is a `v` whose neighbour does not improve the cost: `cost (N v) ≤ cost v`.
* `A` reduces to `B` in polynomial time (a many-one TFNP reduction) when polynomial-time functions
  `f` (instances) and `h` (solutions back) satisfy: every solution `y` of `f x` in `B` makes
  `h (x ++ y)` a solution of `x` in `A`. `main` asks this for `END-OF-LINE` as `A`, with `B` the
  search problem of a `PLS` instance built by `f`: here the reduction target is `LOCAL-SEARCH`
  itself, which is `PLS`-complete, so "reduces to a problem in PLS" is "reduces to
  `LOCAL-SEARCH`".
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on bit strings, with every stack
  alphabet of the machine finite. Instances are encoded as bit strings by `encodeEOL` and
  `encodeLS`, which write the two circuits with indices in binary of a fixed width.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_ppad_in_pls

open Turing

/-- The `o`-th binary Boolean operation, `o` read as a truth table. -/
def applyOp (o : Fin 16) (x y : Bool) : Bool := (o : ℕ).testBit (2 * x.toNat + y.toNat)

/-- A fan-in-2 circuit: the gates and the output value indices. -/
structure Circuit where
  /-- the number of inputs -/
  n : ℕ
  /-- the gates: an operation and two earlier value indices -/
  gates : List (Fin 16 × ℕ × ℕ)
  /-- the value index of each output bit -/
  outs : List ℕ

/-- The value of index `j` on the input `x`. -/
def val (C : Circuit) (x : List Bool) : ℕ → Bool
  | j =>
    if j < C.n then x.getD j false
    else
      match C.gates[j - C.n]? with
      | none => false
      | some (o, a, b) =>
        if h : a < j ∧ b < j then applyOp o (val C x a) (val C x b) else false
  decreasing_by all_goals omega

/-- The circuit's output on `x`. -/
def run (C : Circuit) (x : List Bool) : List Bool := C.outs.map (val C x)

/-- The output read as a natural number, least significant bit first. -/
def cost (C : Circuit) (x : List Bool) : ℕ :=
  ((run C x).zipIdx.filter fun p => p.1).foldl (fun s p => s + 2 ^ p.2) 0

/-- `v` is a solution of the END-OF-LINE instance `(S, P)` on `n` bits. -/
def IsEOLSolution (n : ℕ) (S P : Circuit) (v : List Bool) : Prop :=
  v.length = n ∧
    ((v ≠ List.replicate n false ∧ (run P (run S v) ≠ v ∨ run S (run P v) ≠ v)) ∨
      (v = List.replicate n false ∧ run P (run S v) ≠ v))

/-- The END-OF-LINE instance is well formed: the start vertex has a successor and no predecessor. -/
def IsEOLInstance (n : ℕ) (S P : Circuit) : Prop :=
  S.n = n ∧ P.n = n ∧ S.outs.length = n ∧ P.outs.length = n ∧
    run S (List.replicate n false) ≠ List.replicate n false ∧
    run P (run S (List.replicate n false)) = List.replicate n false

/-- `v` is a solution of the LOCAL-SEARCH instance `(N, C)` on `n` bits: no improving neighbour. -/
def IsLSSolution (n : ℕ) (N C : Circuit) (v : List Bool) : Prop :=
  v.length = n ∧ cost C (run N v) ≤ cost C v

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- The bit encoding of a circuit, with indices in `w` bits. -/
def encodeCircuit (w : ℕ) (C : Circuit) : List Bool :=
  List.replicate C.n true ++ [false] ++ List.replicate C.gates.length true ++ [false] ++
    (C.gates.map fun g => bitsOfNat 4 (g.1 : ℕ) ++ bitsOfNat w g.2.1 ++ bitsOfNat w g.2.2).flatten ++
    List.replicate C.outs.length true ++ [false] ++ (C.outs.map (bitsOfNat w)).flatten

/-- The width used to encode a pair of circuits. -/
def width (C D : Circuit) : ℕ := C.n + D.n + C.gates.length + D.gates.length + 1

/-- The bit encoding of a pair of circuits. -/
def encodePair (C D : Circuit) : List Bool :=
  encodeCircuit (width C D) C ++ [false, false] ++ encodeCircuit (width C D) D

/-- `f` is computed by a Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- END-OF-LINE reduces in polynomial time to LOCAL-SEARCH. -/
theorem main : ∃ (f h : List Bool → List Bool), PolyTime f ∧ PolyTime h ∧
    ∀ (n : ℕ) (S P : Circuit), IsEOLInstance n S P →
      ∃ (m : ℕ) (N C : Circuit), f (encodePair S P) = encodePair N C ∧
        N.n = m ∧ C.n = m ∧ N.outs.length = m ∧
        ∀ v : List Bool, IsLSSolution m N C v →
          IsEOLSolution n S P (h (encodePair S P ++ [true, true] ++ v)) := by
  sorry

end OMA.S_ppad_in_pls
