import Mathlib

/-!
# BPP versus BQP

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @nlhoahiep

Question, as the problem states it: "Is BPP strictly contained in BQP (as language classes)?" The
problem refers to "the exact model and quantifiers of the TCS500 entry and its Lean declaration",
which the entry does not supply, so the standard models are written out here.

Conventions:
* Languages are sets of bit strings (`List Bool`). Polynomial time is Mathlib's
  `Turing.TM2ComputableInPolyTime` on bit strings, with every stack alphabet of the machine finite.
* `BPP`: a polynomial-time function `f` and a polynomial `p` such that for every `x`, at least two
  thirds of the random strings `r` of length `p(|x|)` make `f ⟨x, r⟩` answer membership correctly;
  `pair` is a self-delimiting pairing and the random string is uniform, so "at least two thirds" is
  a count of strings over `2 ^ p(|x|)`.
* Quantum circuits use the universal gate set `H`, `CNOT`, `T`, which is the usual choice. A state
  on `m` qubits is an amplitude for every bit pattern (`QState m`), `init` puts the input on the
  first qubits and `0` on the rest, a gate `(k, a, b)` is the Hadamard on qubit `a` (`k = 0`), the
  controlled not from `a` to `b` (`k = 1`) or the `T` phase on `a` (`k = 2`), and `runGates`
  applies a list of gates in order. `accProb` is the probability of measuring `1` on qubit `0`.
* `BQP`: a polynomial-time function that, on the input `1ⁿ`, writes the encoding `encodeGates` of
  the circuit for length `n` (this is the usual uniformity condition), whose qubit count and size
  are polynomially bounded, and whose acceptance probability is at least `2/3` on the words of the
  language and at most `1/3` on the others.

`main` states the positive answer (`BPP ⊊ BQP`). Its negation is the negative answer.
-/

namespace OMA.S_tcs500_0036_bpp_versus_bqp

open Turing

/-- Languages are sets of bit strings. -/
abbrev Lang := List Bool → Prop

/-- The self-delimiting pairing `⟨x, y⟩`: `x` doubled, then `01`, then `y`. -/
def pair (x y : List Bool) : List Bool :=
  (x.flatMap fun b => [b, b]) ++ [false, true] ++ y

/-- `f` is computed by a Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- The bit strings of a given length. -/
def words (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image fun v => (List.finRange n).map v

open Classical in
/-- `L ∈ BPP`: a polynomial-time machine with a uniform random string errs on at most a third. -/
def InBPP (L : Lang) : Prop :=
  ∃ (f : List Bool → List Bool) (p : Polynomial ℕ), PolyTime f ∧
    ∀ x : List Bool,
      2 * 2 ^ p.eval x.length ≤
        3 * ((words (p.eval x.length)).filter fun r =>
          (f (pair x r) = [true]) ↔ L x).card

/-- A state of `m` qubits: an amplitude for every bit pattern. -/
abbrev QState (m : ℕ) := (Fin m → Bool) → ℂ

/-- The initial state: the input on the first qubits, `0` on the rest. -/
noncomputable def init (m : ℕ) (x : List Bool) : QState m :=
  fun v => if ∀ i : Fin m, v i = x.getD i false then 1 else 0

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

/-- The probability of measuring `1` on qubit `0`. -/
noncomputable def accProb (m : ℕ) (gs : List Gate) (x : List Bool) : ℝ :=
  ∑ v : Fin m → Bool, if h : 0 < m then
    (if v ⟨0, h⟩ then Complex.normSq (runGates m gs (init m x) v) else 0) else 0

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- The bit encoding of a list of gates, with indices in `w` bits. -/
def encodeGates (w : ℕ) (gs : List Gate) : List Bool :=
  List.replicate gs.length true ++ [false] ++
    (gs.map fun g => bitsOfNat w g.1 ++ bitsOfNat w g.2.1 ++ bitsOfNat w g.2.2).flatten

/-- `L ∈ BQP`: a uniform family of polynomial-size circuits with bounded error. -/
def InBQP (L : Lang) : Prop :=
  ∃ (f : List Bool → List Bool) (qubits : ℕ → ℕ) (circuit : ℕ → List Gate) (p : Polynomial ℕ),
    PolyTime f ∧
    (∀ n, f (List.replicate n true) = encodeGates (p.eval n + 1) (circuit n)) ∧
    (∀ n, n ≤ qubits n ∧ qubits n ≤ p.eval n + 1 ∧ (circuit n).length ≤ p.eval n + 1) ∧
    ∀ x : List Bool,
      (L x → 2 / 3 ≤ accProb (qubits x.length) (circuit x.length) x) ∧
      (¬ L x → accProb (qubits x.length) (circuit x.length) x ≤ 1 / 3)

/-- BPP is strictly contained in BQP. -/
theorem main : (∀ L : Lang, InBPP L → InBQP L) ∧ ∃ L : Lang, InBQP L ∧ ¬ InBPP L := by
  sorry

end OMA.S_tcs500_0036_bpp_versus_bqp
