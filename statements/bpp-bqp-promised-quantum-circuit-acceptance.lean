import Mathlib

/-!
# Can randomized classical computation decide promised quantum circuit acceptance in polynomial time?

Source: https://lefttosolve.com/p/bpp-bqp-promised-quantum-circuit-acceptance (the question of this
community proposal; its reference https://arxiv.org/abs/0804.3401, J. Watrous, Quantum Computational
Complexity, Sections III.2 and IV, defines the gates and the classes BPP and BQP of promise problems)

The input consists of an explicit list of gates for a quantum circuit C on n ≥ 1 qubits and an
n-bit string x. The gates are X, controlled-NOT, Toffoli and Hadamard, with their wire indices given
in binary. The circuit starts in the computational basis state |x⟩. Let a(C,x) be the probability of
observing 1 when the first qubit is measured in the computational basis after the last gate.

Does there exist a single classical probabilistic Turing machine and a polynomial p such that the
machine halts within p(m) steps on every input of bit length m for every choice of its independent
fair random bits, and satisfies both conditions below on every well-formed input?
- If a(C,x) ≥ 2/3, the machine outputs 1 with probability at least 2/3.
- If a(C,x) ≤ 1/3, the machine outputs 0 with probability at least 2/3.

Either output is permitted between the two thresholds. The machine receives the full gate list and
basis input.

Conventions:
- Wires are numbered 0, …, n - 1 and the first qubit is wire 0. The number of qubits n is the length
  of x, and wire j starts in the bit x[j] (`CircuitInput`). Numbering the wires from 1 instead
  changes nothing (a polynomial-time translation of inputs).
- Well-formed (`CircuitInput.WellFormed`): n ≥ 1, every wire index is below n, the two wires of a
  CNOT are distinct and the three wires of a Toffoli are pairwise distinct, as these gates act on
  two, resp. three, different qubits.
- Gate semantics (`Gate.matrix`, as in Watrous, Section III.2): a state is a vector of complex
  amplitudes indexed by the basis states b : Fin n → Bool. X on wire i, CNOT (control c, target t)
  and Toffoli (controls c₁ c₂, target t) send |b⟩ to |b'⟩, where b' is b with bit i negated, resp.
  with bit t negated when b c = 1, resp. with bit t negated when b c₁ = b c₂ = 1. The Hadamard gate
  on wire i has the entry ⟨b'|H|b⟩ = (-1)^(b'ᵢ bᵢ) / √2 when b' and b agree on every other wire,
  and 0 otherwise. The gates act in list order, the first gate first, on |x⟩
  (`CircuitInput.finalState`), and a(C,x) is the sum of |ψ(b)|² over the basis states b with
  bit 1 on wire 0 (`CircuitInput.acceptProb`, the Born rule).
- Input word (`CircuitInput.code`, a bit string): for each gate a 1, a two-bit tag (00 X, 01 CNOT,
  10 Toffoli, 11 H) and its wire indices in binary, each written self-delimiting by `natCode`
  (every binary digit d, least significant first, as the pair 1 d, then a final 0); after the
  gates a 0, then the n bits of x. Its bit length m is linear in the size of the gate list with
  binary indices plus n, so any other reasonable encoding (polynomially related length, translated
  both ways in polynomial time) gives the same answer. Words that encode no well-formed input carry
  no condition beyond the time bound.
- The probabilistic machine is taken in the standard verifier form (Watrous, Section IV.3, Boolean
  circuit definition of BPP; the merged statement opg-p-vs-bpp): a polynomial q and a deterministic
  V, polynomial-time computable in the sense of Mathlib's `Turing.TM2ComputableInPolyTime`, whose
  input is the pair (w, r) encoded by Mathlib's `Computability.encodingProd` of two copies of
  `Computability.encodingList Bool` and whose output is one bit (`Computability.encodeBool`). On
  the input word w of bit length m the random bits are r : Fin (q m) → Bool, uniformly, and the
  machine outputs 1 with probability #{r | V (w, r) = true} / 2^(q m). This is the source's
  machine: one halting within p(m) steps reads at most p(m) of its fair random bits, so V simulates
  it with r as those bits (q = p); conversely a probabilistic machine flips q(m) bits and runs V.
  V must run in polynomial time on every pair (w, r), well-formed or not. Polynomial time on
  Mathlib's multi-stack machines is the usual class.
- Probability at least 2/3 over the 2^(q m) strings r is written 2 * 2^(q m) ≤ 3 * #{r | …} in ℕ.
  The thresholds on a(C,x) are non-strict, as in the source; nothing is required when
  1/3 < a(C,x) < 2/3.
- The source asks a yes/no question and does not conjecture an answer; `main` states yes (such a
  machine exists), and a disproof of `main` answers no.

Not stated here: the proposer's motivation (BPP versus BQP for languages, the Raz and Tal oracle
separation) and the proposed three-step route through Forrelation; they are not part of the question.

Credit: @cenyejinxi
-/

namespace OMA.S_bpp_bqp_promised_quantum_circuit_acceptance

/-- The four kinds of gates, with their wire indices (wires are numbered from `0`). -/
inductive Gate
  /-- NOT on wire `i`. -/
  | X (i : ℕ)
  /-- Controlled-NOT with control wire `c` and target wire `t`. -/
  | CNOT (c t : ℕ)
  /-- Toffoli with control wires `c₁`, `c₂` and target wire `t`. -/
  | Toffoli (c₁ c₂ t : ℕ)
  /-- Hadamard on wire `i`. -/
  | H (i : ℕ)

/-- An input: the gate list, applied in list order, and the initial basis string `x`.
The number of qubits is `n = x.length`. -/
structure CircuitInput where
  /-- the gates, first gate first -/
  gates : List Gate
  /-- the initial basis string: wire `j` starts in `x[j]` -/
  x : List Bool

/-- A gate is well formed on `n` wires: its wire indices are below `n`, and the wires of a
CNOT, resp. of a Toffoli gate, are distinct. -/
def Gate.WellFormed (n : ℕ) : Gate → Prop
  | .X i => i < n
  | .CNOT c t => c < n ∧ t < n ∧ c ≠ t
  | .Toffoli c₁ c₂ t => c₁ < n ∧ c₂ < n ∧ t < n ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .H i => i < n

/-- A well-formed input: at least one qubit, and every gate well formed. -/
def CircuitInput.WellFormed (C : CircuitInput) : Prop :=
  1 ≤ C.x.length ∧ ∀ g ∈ C.gates, g.WellFormed C.x.length

/-- The bit on wire `i` of the basis state `b` of `n` qubits (`false` when `i ≥ n`, which a
well-formed input never uses). -/
def wire {n : ℕ} (b : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then b ⟨i, h⟩ else false

/-- The basis state `b` with the bit on wire `i` negated. -/
def flipWire {n : ℕ} (b : Fin n → Bool) (i : ℕ) : Fin n → Bool :=
  fun j => if (j : ℕ) = i then !b j else b j

/-- The matrix of a classical gate sending each basis state `|b⟩` to `|f b⟩`:
the entry in row `b'` and column `b` is `1` if `b' = f b` and `0` otherwise. -/
def classicalGate {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun b' b => if b' = f b then 1 else 0

/-- The Hadamard gate on wire `i`: the entry in row `b'` and column `b` is
`(-1)^(b'ᵢ bᵢ) / √2` if `b'` and `b` agree on every other wire, and `0` otherwise. -/
noncomputable def hadamardGate {n : ℕ} (i : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun b' b =>
    if ∀ j : Fin n, (j : ℕ) ≠ i → b' j = b j then
      (if wire b' i && wire b i then -1 else 1) / (Real.sqrt 2 : ℂ)
    else 0

/-- The matrix of a gate acting on `n` qubits. -/
noncomputable def Gate.matrix (n : ℕ) : Gate → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | .X i => classicalGate fun b => flipWire b i
  | .CNOT c t => classicalGate fun b => if wire b c then flipWire b t else b
  | .Toffoli c₁ c₂ t => classicalGate fun b => if wire b c₁ && wire b c₂ then flipWire b t else b
  | .H i => hadamardGate i

/-- The state after the last gate: start from the basis state `|x⟩` and apply the gates in
list order, the first gate first. -/
noncomputable def CircuitInput.finalState (C : CircuitInput) : (Fin C.x.length → Bool) → ℂ :=
  C.gates.foldl (fun ψ g => Matrix.mulVec (g.matrix C.x.length) ψ)
    (fun b => if b = (fun j => C.x[j]) then 1 else 0)

/-- `a(C, x)`: the probability of observing `1` when the first qubit (wire `0`) is measured in
the computational basis after the last gate. -/
noncomputable def CircuitInput.acceptProb (C : CircuitInput) : ℝ :=
  ∑ b : Fin C.x.length → Bool, if wire b 0 then ‖C.finalState b‖ ^ 2 else 0

/-- Self-delimiting binary code of a natural number: each binary digit `d` of `k`, least
significant first (`Nat.bits`), is written as `true, d`, and a final `false` ends the code. -/
def natCode (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun d => [true, d]) ++ [false]

/-- The code of a gate: a two-bit tag for its kind, then its wire indices in binary. -/
def Gate.code : Gate → List Bool
  | .X i => [false, false] ++ natCode i
  | .CNOT c t => [false, true] ++ natCode c ++ natCode t
  | .Toffoli c₁ c₂ t => [true, false] ++ natCode c₁ ++ natCode c₂ ++ natCode t
  | .H i => [true, true] ++ natCode i

/-- The input word: each gate as `true` followed by its code, then `false`, then the `n` bits
of `x`. -/
def CircuitInput.code (C : CircuitInput) : List Bool :=
  C.gates.flatMap (fun g => true :: g.code) ++ false :: C.x

/-- There are a polynomial `q` and a polynomial-time `V` such that, for every well-formed input
with input word `w` of length `m`, if `a(C,x) ≥ 2/3` then `V (w, r) = true` for at least two
thirds of the `2 ^ q(m)` strings `r` of length `q(m)`, and if `a(C,x) ≤ 1/3` then
`V (w, r) = false` for at least two thirds of them. -/
theorem main :
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime
        (Computability.encodingProd (Computability.encodingList Bool)
          (Computability.encodingList Bool)).encode
        Computability.encodeBool V) ∧
      ∀ C : CircuitInput, C.WellFormed →
        (2 / 3 ≤ C.acceptProb →
          2 * 2 ^ q.eval C.code.length ≤
            3 * (Finset.univ.filter fun r : Fin (q.eval C.code.length) → Bool =>
              V (C.code, List.ofFn r) = true).card) ∧
        (C.acceptProb ≤ 1 / 3 →
          2 * 2 ^ q.eval C.code.length ≤
            3 * (Finset.univ.filter fun r : Fin (q.eval C.code.length) → Bool =>
              V (C.code, List.ofFn r) = false).card) := by
  sorry

end OMA.S_bpp_bqp_promised_quantum_circuit_acceptance
