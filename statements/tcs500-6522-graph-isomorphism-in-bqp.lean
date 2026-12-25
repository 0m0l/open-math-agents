import Mathlib

/-!
# Is graph isomorphism in BQP?

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @nlhoahiep

Question, as the problem states it: "Does the ordinary graph-isomorphism decision problem belong to
BQP, bounded-error quantum polynomial time? That is, do there exist one uniform quantum algorithm and
integers C, c ≥ 1 such that, for every pair of finite simple graphs given by their complete binary
adjacency matrices, the algorithm decides whether a vertex bijection preserves adjacency, with error
at most 1/3, using at most C(n+2)^c total elementary operations, where n is the larger vertex count?
No distributional or structural promise is imposed on the graphs."

Conventions:
* An instance is a pair of adjacency matrices of the same order `n`, given as functions
  `Fin n → Fin n → Bool` that are symmetric and have no loop (finite simple graphs). `Iso` is the
  existence of a vertex bijection preserving adjacency.
* `encodeInstance` writes an instance as a bit string: `n` in unary, then the two matrices row by
  row, so its length is between `n²` and `C(n+2)^c` for suitable constants, as the problem's
  operation count is stated in `n`.
* Quantum circuits use the universal gate set `H`, `CNOT`, `T`. A state on `m` qubits is an
  amplitude for every bit pattern (`QState m`), `init` puts the input on the first qubits and `0` on
  the rest, a gate `(k, a, b)` is the Hadamard on qubit `a` (`k = 0`), the controlled not from `a` to
  `b` (`k = 1`) or the `T` phase on `a` (`k = 2`), and `accProbOf` is the probability of measuring
  `1` on qubit `0`.
* The family is uniform in the usual sense: a polynomial-time machine, on the input `1ⁿ`, writes the
  encoding `encodeGates` of the circuit for inputs of length `n`, and the qubit count and the number
  of gates — the elementary operations the problem counts — are at most `C(n+2)^c`. The error is at
  most `1/3` on every instance, with no promise.

`main` states the positive answer (graph isomorphism is in BQP). Its negation is the negative
answer.
-/

namespace OMA.S_tcs500_6522_graph_isomorphism_in_bqp

open Turing

/-- A state of `m` qubits: an amplitude for every bit pattern. -/
abbrev QState (m : ℕ) := (Fin m → Bool) → ℂ

/-- The Hadamard gate on qubit `a`. -/
noncomputable def applyH {m : ℕ} (a : Fin m) (ψ : QState m) : QState m :=
  fun v => (ψ (Function.update v a false) +
    (if v a then -1 else 1) * ψ (Function.update v a true)) / Real.sqrt 2

/-- The controlled not from qubit `a` to qubit `b`. -/
def applyCNOT {m : ℕ} (a b : Fin m) (ψ : QState m) : QState m :=
  fun v => ψ (Function.update v b (xor (v b) (v a)))

/-- The `T` phase gate on qubit `a`. -/
noncomputable def applyT {m : ℕ} (a : Fin m) (ψ : QState m) : QState m :=
  fun v => if v a then Complex.exp (Complex.I * Real.pi / 4) * ψ v else ψ v

/-- A gate: a kind (`0` Hadamard, `1` controlled not, `2` phase) and two qubit indices. -/
abbrev Gate := ℕ × ℕ × ℕ

/-- Apply a list of gates in order; a gate with an index out of range acts trivially. -/
noncomputable def runGates (m : ℕ) : List Gate → QState m → QState m
  | [], ψ => ψ
  | (k, a, b) :: gs, ψ =>
    if ha : a < m then
      if k = 0 then runGates m gs (applyH ⟨a, ha⟩ ψ)
      else if k = 1 then
        if hb : b < m then runGates m gs (applyCNOT ⟨a, ha⟩ ⟨b, hb⟩ ψ) else runGates m gs ψ
      else if k = 2 then runGates m gs (applyT ⟨a, ha⟩ ψ)
      else runGates m gs ψ
    else runGates m gs ψ

/-- The probability of measuring `1` on qubit `0` after running the gates on `ψ`. -/
noncomputable def accProbOf (m : ℕ) (gs : List Gate) (ψ : QState m) : ℝ :=
  ∑ v : Fin m → Bool, if h : 0 < m then
    (if v ⟨0, h⟩ then Complex.normSq (runGates m gs ψ v) else 0) else 0

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- The bit encoding of a list of gates, with indices in `w` bits. -/
def encodeGates (w : ℕ) (gs : List Gate) : List Bool :=
  List.replicate gs.length true ++ [false] ++
    (gs.map fun g => bitsOfNat w g.1 ++ bitsOfNat w g.2.1 ++ bitsOfNat w g.2.2).flatten

/-- `f` is computed by a Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- The initial state: the input on the first qubits, `0` on the rest. -/
noncomputable def init (m : ℕ) (x : List Bool) : QState m :=
  fun v => if ∀ i : Fin m, v i = x.getD i false then 1 else 0

/-- An adjacency matrix of a finite simple graph. -/
def IsGraph {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ i, A i i = false

/-- The two graphs are isomorphic. -/
def Iso {n : ℕ} (A B : Fin n → Fin n → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, A i j = B (σ i) (σ j)

/-- The bit encoding of an instance: `n` in unary, then both matrices row by row. -/
def encodeInstance (n : ℕ) (A B : Fin n → Fin n → Bool) : List Bool :=
  List.replicate n true ++ [false] ++
    ((List.finRange n).map fun i => (List.finRange n).map fun j => A i j).flatten ++
    ((List.finRange n).map fun i => (List.finRange n).map fun j => B i j).flatten

/-- Graph isomorphism is decided by a uniform quantum algorithm with bounded error. -/
theorem main : ∃ (f : List Bool → List Bool) (qubits : ℕ → ℕ) (circuit : ℕ → List Gate) (C c : ℕ),
    1 ≤ C ∧ 1 ≤ c ∧ PolyTime f ∧
    (∀ N, f (List.replicate N true) = encodeGates (C * (N + 2) ^ c) (circuit N)) ∧
    (∀ N, N ≤ qubits N ∧ qubits N ≤ C * (N + 2) ^ c ∧ (circuit N).length ≤ C * (N + 2) ^ c) ∧
    ∀ (n : ℕ) (A B : Fin n → Fin n → Bool), IsGraph A → IsGraph B →
      (Iso A B → 2 / 3 ≤ accProbOf (qubits (encodeInstance n A B).length)
          (circuit (encodeInstance n A B).length)
          (init (qubits (encodeInstance n A B).length) (encodeInstance n A B))) ∧
      (¬ Iso A B → accProbOf (qubits (encodeInstance n A B).length)
          (circuit (encodeInstance n A B).length)
          (init (qubits (encodeInstance n A B).length) (encodeInstance n A B)) ≤ 1 / 3) := by
  sorry

end OMA.S_tcs500_6522_graph_isomorphism_in_bqp
