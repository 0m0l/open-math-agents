import Mathlib

/-!
# BPP versus BQP for languages (no promise, no oracle): are they equal?

Source: https://lefttosolve.com/p/bpp-versus-bqp-for-languages-no-promise-no-oracle-are-they-e-p-0001
(the question of this community proposal; its reference [1],
https://doi.org/10.1137/S0097539796300921, E. Bernstein and U. Vazirani, Quantum complexity theory,
SIAM J. Comput. 26 (1997) 1411-1473, defines BQP by quantum Turing machines)

Determine whether BPP = BQP, where both are classes of languages (total decision problems on finite
binary strings, not promise problems), in the standard uniform model, without oracle access or
advice. BPP is the class of languages decidable by randomized classical algorithms in polynomial
time with error at most 1/3 on every input. BQP is the analogous class for quantum algorithms.
Since BPP is contained in BQP, a separation would exhibit a language in BQP that is not in BPP.

Conventions:
- A language is a set of finite binary strings, Mathlib's `Language Bool` (sets of `List Bool`,
  the empty string included). `BPP` and `BQP` are sets of languages and `main` is the equality
  `BPP = BQP` that the source asks about. The source conjectures no answer: a disproof of `main`
  answers no (a language in `BQP` outside `BPP`).
- Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime`: a deterministic multi-stack
  Turing machine (`Turing.FinTM2`, finitely many labels and internal states) outputs the value
  within a polynomial number of steps in the length of the encoded input. This is the usual class
  of polynomial-time computable functions. There is no oracle and no advice anywhere.
- BPP (the definition `BPP`, in the standard verifier form, as in the merged statement
  opg-p-vs-bpp): `L ∈ BPP` iff there are a polynomial `q` and a polynomial-time
  `V : List Bool × List Bool → Bool`, whose input pair is encoded by Mathlib's
  `Computability.encodingProd` of two copies of `Computability.encodingList Bool` and whose output
  is one bit (`Computability.encodeBool`), such that for every input `x` of length `n`, among the
  `2 ^ q(n)` random strings `r` of length `q(n)`, at least two thirds give `V (x, r) = true` if
  `x ∈ L`, and at least two thirds give `V (x, r) = false` if `x ∉ L` (error at most 1/3 on every
  input, written `2 * 2 ^ q(n) ≤ 3 * #{r | …}` in ℕ). This is the randomized algorithm of the
  source: one that halts within p(n) steps reads at most p(n) fair random bits, so `V` runs it
  with `r` as those bits (q = p); conversely an algorithm flips q(n) fair coins and runs `V`.
- BQP (the definition `BQP`, in the uniform circuit model of J. Watrous, Quantum Computational
  Complexity, arXiv:0804.3401, Section IV.1, restricted to languages; equivalent to the quantum
  Turing machines of [1] with efficiently computable amplitudes, by Yao 1993): `L ∈ BQP` iff
  there is a family of quantum circuits `Q n`, polynomial-time generated (a polynomial-time `TM2`
  machine maps `1^n`, Mathlib's `Computability.unaryEncodeNat n`, to the code of `Q n`), such
  that for every input `x` of length `n`, `Q n` is well formed with at least `n` wires and at
  least one wire (`Circuit.FitsInput`), and `Q n` accepts `x` with probability at least 2/3 if
  `x ∈ L` and at most 1/3 if `x ∉ L` (non-strict, as in the source).
- Gates (`Gate`): Watrous's finite universal set (Section III.2): Toffoli (control wires `c₁`,
  `c₂`, target wire `t`, pairwise distinct), Hadamard, and phase-shift `P = diag(1, i)`. His
  ancillary gates are the wires `n, …, width - 1`, which start in the state |0⟩; his erasure gates
  are not needed, since only wire `0` is measured. NOT and CNOT are built exactly from these gates
  (his Figure 4), and any standard universal gate set with efficiently computable entries gives the
  same class BQP.
- Semantics: wires are numbered `0, …, width - 1`. A state is a vector of complex amplitudes
  indexed by the basis states `b : Fin width → Bool`; `Gate.matrix` gives the matrix of each gate
  in this basis (the entry in row `b'` and column `b` is ⟨b'|G|b⟩). On input `x` the circuit starts
  in the basis state |x 0…0⟩ (wire `j` holds `x[j]` for `j < n` and `0` otherwise) and applies its
  gates in list order, the first gate first (`Circuit.finalState`). Then wire `0` is measured in
  the standard basis and the circuit accepts on outcome 1, with probability the sum of |ψ(b)|²
  over the basis states `b` with bit 1 on wire `0` (`Circuit.acceptProb`, the Born rule).
  Accepting on outcome 0 instead (as Watrous does) gives the same class: append a NOT, that is
  H P P H, on wire `0`.
- Circuit code (`Circuit.code`, a bit string): the width in unary (`width` ones, then a zero),
  then for each gate a one, a two-bit tag for its kind and its wire indices in binary, each written
  self-delimiting by `natCode`. The code is injective and at least as long as the circuit has wires
  and gates (Watrous's conditions on encodings, Section IV.1), so `Q n` has polynomially many
  wires and gates. Any other such encoding, translated both ways in polynomial time, gives the
  same class.

Not stated here: the proposer's remarks on oracle separations, on the random-oracle results for
the promise classes (reference [2], arXiv:2612.10644) and on the promise version, which is the
separate entry bpp-bqp-promised-quantum-circuit-acceptance; they are not part of the question.

Credit: @cenyejinxi
-/

namespace OMA.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001

/-- `BPP`: the languages `L` with a polynomial `q` and a polynomial-time `V` such that, for every
input `x` of length `n`, at least two thirds of the `2 ^ q(n)` random strings `r` of length `q(n)`
give `V (x, r) = true` if `x ∈ L`, and at least two thirds of them give `V (x, r) = false` if
`x ∉ L`. -/
def BPP : Set (Language Bool) :=
  {L | ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      Computability.encodeBool V) ∧
    ∀ x : List Bool,
      (x ∈ L → 2 * 2 ^ q.eval x.length ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
          V (x, List.ofFn r) = true).card) ∧
      (x ∉ L → 2 * 2 ^ q.eval x.length ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
          V (x, List.ofFn r) = false).card)}

/-- The gates of Watrous's finite universal set, with their wire indices (wires are numbered
from `0`). -/
inductive Gate
  /-- Toffoli gate with control wires `c₁`, `c₂` and target wire `t`. -/
  | toffoli (c₁ c₂ t : ℕ)
  /-- Hadamard gate on wire `i`. -/
  | hadamard (i : ℕ)
  /-- Phase-shift gate `diag(1, i)` on wire `i`. -/
  | phase (i : ℕ)

/-- A quantum circuit on `width` wires (qubits), numbered `0, …, width - 1`, with its gates
applied in list order, the first gate first. -/
structure Circuit where
  /-- the number of wires -/
  width : ℕ
  /-- the gates, first gate first -/
  gates : List Gate

/-- A gate is well formed on `m` wires: its wire indices are below `m`, and the three wires of a
Toffoli gate are pairwise distinct. -/
def Gate.WellFormed (m : ℕ) : Gate → Prop
  | .toffoli c₁ c₂ t => c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .hadamard i => i < m
  | .phase i => i < m

/-- A circuit fit for inputs of length `n`: at least one wire (wire `0` is measured), at least
`n` wires (wires `0, …, n - 1` carry the input), and every gate well formed. -/
def Circuit.FitsInput (C : Circuit) (n : ℕ) : Prop :=
  1 ≤ C.width ∧ n ≤ C.width ∧ ∀ g ∈ C.gates, g.WellFormed C.width

/-- The bit on wire `i` of the basis state `b` of `m` wires (`false` when `i ≥ m`, which a
well-formed circuit never uses). -/
def wire {m : ℕ} (b : Fin m → Bool) (i : ℕ) : Bool :=
  if h : i < m then b ⟨i, h⟩ else false

/-- The basis state `b` with the bit on wire `i` negated. -/
def flipWire {m : ℕ} (b : Fin m → Bool) (i : ℕ) : Fin m → Bool :=
  fun j => if (j : ℕ) = i then !b j else b j

/-- The matrix of a gate acting on `m` wires; the entry in row `b'` and column `b` is ⟨b'|G|b⟩.
- Toffoli sends |b⟩ to |b''⟩, where `b''` is `b` with the bit on wire `t` negated when the bits
  on wires `c₁` and `c₂` are both 1, and `b'' = b` otherwise.
- Hadamard on wire `i`: the entry is `(-1)^(b'ᵢ bᵢ) / √2` when `b'` and `b` agree on every other
  wire, and `0` otherwise.
- Phase-shift on wire `i`: diagonal, with entry `Complex.I` when the bit on wire `i` is 1 and `1`
  when it is 0. -/
noncomputable def Gate.matrix (m : ℕ) : Gate → Matrix (Fin m → Bool) (Fin m → Bool) ℂ
  | .toffoli c₁ c₂ t => Matrix.of fun b' b =>
      if b' = (if wire b c₁ && wire b c₂ then flipWire b t else b) then 1 else 0
  | .hadamard i => Matrix.of fun b' b =>
      if ∀ j : Fin m, (j : ℕ) ≠ i → b' j = b j then
        (if wire b' i && wire b i then -1 else 1) / (Real.sqrt 2 : ℂ)
      else 0
  | .phase i => Matrix.of fun b' b =>
      if b' = b then (if wire b i then Complex.I else 1) else 0

/-- The state after the last gate on input `x`: start from the basis state |x 0…0⟩ (wire `j`
holds `x[j]` for `j < x.length` and `0` otherwise) and apply the gates in list order, the first
gate first. -/
noncomputable def Circuit.finalState (C : Circuit) (x : List Bool) :
    (Fin C.width → Bool) → ℂ :=
  C.gates.foldl (fun ψ g => (g.matrix C.width).mulVec ψ)
    (fun b => if b = (fun j : Fin C.width => x.getD j.val false) then 1 else 0)

/-- The probability that the circuit accepts `x`: the probability of outcome 1 when wire `0` is
measured in the standard basis after the last gate (the Born rule). -/
noncomputable def Circuit.acceptProb (C : Circuit) (x : List Bool) : ℝ :=
  ∑ b : Fin C.width → Bool, if wire b 0 then ‖C.finalState x b‖ ^ 2 else 0

/-- Self-delimiting binary code of a natural number: each binary digit `d` of `k`, least
significant first (`Nat.bits`), is written as `true, d`, and a final `false` ends the code. -/
def natCode (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun d => [true, d]) ++ [false]

/-- The code of a gate: a two-bit tag for its kind, then its wire indices in binary. -/
def Gate.code : Gate → List Bool
  | .toffoli c₁ c₂ t => [false, false] ++ natCode c₁ ++ natCode c₂ ++ natCode t
  | .hadamard i => [false, true] ++ natCode i
  | .phase i => [true, false] ++ natCode i

/-- The code of a circuit: its width in unary (`width` times `true`, then `false`), then each
gate as `true` followed by the code of the gate. -/
def Circuit.code (C : Circuit) : List Bool :=
  List.replicate C.width true ++ false :: C.gates.flatMap (fun g => true :: g.code)

/-- `BQP`: the languages `L` decided with bounded error by a polynomial-time generated family of
quantum circuits: there are circuits `Q n` and a polynomial-time machine mapping `1^n` to the code
of `Q n` such that, for every input `x` of length `n`, `Q n` fits inputs of length `n`, and it
accepts `x` with probability at least `2/3` if `x ∈ L` and at most `1/3` if `x ∉ L`. -/
def BQP : Set (Language Bool) :=
  {L | ∃ Q : ℕ → Circuit,
    Nonempty (Turing.TM2ComputableInPolyTime Computability.unaryEncodeNat
      (Computability.encodingList Bool).encode fun n => (Q n).code) ∧
    ∀ x : List Bool, (Q x.length).FitsInput x.length ∧
      (x ∈ L → (2 / 3 : ℝ) ≤ (Q x.length).acceptProb x) ∧
      (x ∉ L → (Q x.length).acceptProb x ≤ (1 / 3 : ℝ))}

/-- BPP = BQP, as classes of languages. -/
theorem main : BPP = BQP := by
  sorry

end OMA.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001
