import Mathlib

/-!
# QMA versus QCMA

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @nlhoahiep

Question, as the problem states it: "Is QMA equal to QCMA (unrelativized promise classes)?" The
problem refers to "the exact model and quantifiers of the TCS500 entry and its Lean declaration",
which the entry does not supply, so the standard models are written out here.

Conventions:
* A promise problem is a pair of disjoint sets of bit strings, the yes-instances and the
  no-instances.
* Quantum circuits use the universal gate set `H`, `CNOT`, `T`. A state on `m` qubits is an
  amplitude for every bit pattern (`QState m`), a gate `(k, a, b)` is the Hadamard on qubit `a`
  (`k = 0`), the controlled not from `a` to `b` (`k = 1`) or the `T` phase on `a` (`k = 2`),
  `runGates` applies a list of gates in order and `accProbOf` is the probability of measuring `1`
  on qubit `0`.
* The first `k` qubits are the witness register, the next `|x|` hold the input and the rest start at
  `0`: `IsQuantumInput` describes a quantum witness (any normalized state whose other registers are
  in that basis state, which is exactly a witness state tensored with `|x, 0⟩`), and `classicalInput`
  the basis state of a classical witness `w`.
* In both classes the circuit family is uniform in the usual sense: a polynomial-time machine, on
  the input `1ⁿ`, writes the encoding `encodeGates` of the circuit for length `n`, and the qubit
  count, the witness length and the size are polynomially bounded. A yes-instance has a witness with
  acceptance probability at least `2/3`, and for a no-instance every witness gives at most `1/3`.

`main` states the positive answer (`QMA = QCMA`). Its negation is the negative answer.
-/

namespace OMA.S_tcs500_6448_qma_versus_qcma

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

/-- `ψ` is a legal quantum input: the registers after the witness hold `x` and then zeros. -/
def IsQuantumInput (m k : ℕ) (x : List Bool) (ψ : QState m) : Prop :=
  (∀ v : Fin m → Bool, (∃ i : Fin m, k ≤ (i : ℕ) ∧ v i ≠ x.getD ((i : ℕ) - k) false) → ψ v = 0) ∧
    ∑ v : Fin m → Bool, Complex.normSq (ψ v) = 1

/-- The basis state of a classical witness `w` with the input `x`. -/
noncomputable def classicalInput (m k : ℕ) (x w : List Bool) : QState m :=
  fun v => if ∀ i : Fin m,
      v i = if (i : ℕ) < k then w.getD i false else x.getD ((i : ℕ) - k) false then 1 else 0

/-- The promise problem is in `QMA`. -/
def InQMA (Y N : List Bool → Prop) : Prop :=
  ∃ (f : List Bool → List Bool) (qubits wit : ℕ → ℕ) (circuit : ℕ → List Gate) (p : Polynomial ℕ),
    PolyTime f ∧
    (∀ n, f (List.replicate n true) = encodeGates (p.eval n + 1) (circuit n)) ∧
    (∀ n, wit n + n ≤ qubits n ∧ qubits n ≤ p.eval n + 1 ∧ wit n ≤ p.eval n + 1 ∧
      (circuit n).length ≤ p.eval n + 1) ∧
    ∀ x : List Bool,
      (Y x → ∃ ψ, IsQuantumInput (qubits x.length) (wit x.length) x ψ ∧
        2 / 3 ≤ accProbOf (qubits x.length) (circuit x.length) ψ) ∧
      (N x → ∀ ψ, IsQuantumInput (qubits x.length) (wit x.length) x ψ →
        accProbOf (qubits x.length) (circuit x.length) ψ ≤ 1 / 3)

/-- The promise problem is in `QCMA`: the same, with a classical witness. -/
def InQCMA (Y N : List Bool → Prop) : Prop :=
  ∃ (f : List Bool → List Bool) (qubits wit : ℕ → ℕ) (circuit : ℕ → List Gate) (p : Polynomial ℕ),
    PolyTime f ∧
    (∀ n, f (List.replicate n true) = encodeGates (p.eval n + 1) (circuit n)) ∧
    (∀ n, wit n + n ≤ qubits n ∧ qubits n ≤ p.eval n + 1 ∧ wit n ≤ p.eval n + 1 ∧
      (circuit n).length ≤ p.eval n + 1) ∧
    ∀ x : List Bool,
      (Y x → ∃ w : List Bool, w.length = wit x.length ∧
        2 / 3 ≤ accProbOf (qubits x.length) (circuit x.length)
          (classicalInput (qubits x.length) (wit x.length) x w)) ∧
      (N x → ∀ w : List Bool, w.length = wit x.length →
        accProbOf (qubits x.length) (circuit x.length)
          (classicalInput (qubits x.length) (wit x.length) x w) ≤ 1 / 3)

/-- QMA equals QCMA. -/
theorem main : ∀ Y N : List Bool → Prop, (∀ x, ¬ (Y x ∧ N x)) → (InQMA Y N ↔ InQCMA Y N) := by
  sorry

end OMA.S_tcs500_6448_qma_versus_qcma
