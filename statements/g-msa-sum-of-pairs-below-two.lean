import Mathlib

/-!
# Breaking two for sum-of-pairs multiple sequence alignment

Source: V. Bafna, E. L. Lawler and P. A. Pevzner, Approximation algorithms for multiple sequence
alignment, Theoret. Comput. Sci. 182 (1997); D. Gusfield, Efficient methods for multiple sequence
alignment with guaranteed error bounds, Bull. Math. Biol. 55 (1993).
Problem: https://lefttosolve.com/p/g-msa-sum-of-pairs-below-two
Credit: @nlhoahiep

Question, as the source states it: "Is there a constant ε>0 and a polynomial-time algorithm that,
for any number k of strings and any metric substitution-and-gap cost given in the input, returns
an alignment of sum-of-pairs cost at most (2−ε) times the optimum?"

Conventions:
* The alphabet is `{0, …, σ-1}`, with the gap as an extra symbol; a symbol is `Option ℕ`
  (`none` = gap), and the cost of a pair of symbols is read from a matrix
  `d : Fin (σ+1) → Fin (σ+1) → ℕ`, the gap being index `σ`. The cost is a metric: `d x y = 0` iff
  `x = y`, symmetric, triangle inequality. Costs are natural numbers: rational costs given in the
  input scale to natural numbers by their common denominator, which changes no ratio.
* An alignment of strings `s₀, …, s_{k-1}` is `k` rows of the same length over the letters and the
  gap such that deleting the gaps of row `i` gives `sᵢ`. Its sum-of-pairs cost is
  `∑_{i<j} ∑_columns d(row_i[c], row_j[c])`. The optimum is never named: "at most `(2-ε)` times the
  optimum" is stated against every alignment of the same strings.
* `ε > 0` is taken as `1/q` for an integer `q ≥ 1` (every real `ε > 0` exceeds some `1/q`, and
  conversely).
* Polynomial time: a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) with input and output alphabet `Bool`.
* Encoding: two-bit symbols `[true, d]` (digit `d`), `[false, true]` (end of a number) and
  `[false, false]` (end of a string). The input is `σ` in unary and end; the `(σ+1)²` entries of `d`
  row by row, each in binary (`Nat.bits`) and end; then each string, its letters in binary and
  end, followed by end of string. The output is the rows, each symbol a tag (`[true, true]` letter,
  then the letter in binary and end; `[true, false]` gap), each row followed by end of string.

`main` states the positive answer. Its negation answers the question too.
-/

namespace OMA.S_g_msa_sum_of_pairs_below_two

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- The cost matrix is a metric on the letters and the gap. -/
def IsMetric {σ : ℕ} (d : Fin (σ + 1) → Fin (σ + 1) → ℕ) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- The index of a symbol in the cost matrix (`σ` for the gap). -/
def symIndex (σ : ℕ) : Option ℕ → Fin (σ + 1)
  | some a => if h : a < σ then ⟨a, by omega⟩ else Fin.last σ
  | none => Fin.last σ

/-- `A` is an alignment of the strings `S`. -/
def IsAlignment (S : List (List ℕ)) (A : List (List (Option ℕ))) : Prop :=
  A.length = S.length ∧ (∀ r ∈ A, ∀ r' ∈ A, r.length = r'.length) ∧
    ∀ i < S.length, (A.getD i []).filterMap id = S.getD i []

/-- The sum-of-pairs cost of the alignment `A`. -/
def spCost {σ : ℕ} (d : Fin (σ + 1) → Fin (σ + 1) → ℕ) (A : List (List (Option ℕ))) : ℕ :=
  ∑ i ∈ Finset.range A.length, ∑ j ∈ Finset.range A.length,
    if i < j then
      ((List.zip (A.getD i []) (A.getD j [])).map fun p => d (symIndex σ p.1) (symIndex σ p.2)).sum
    else 0

/-- Two-bit symbol for a digit. -/
def digit (b : Bool) : List Bool := [true, b]

/-- A natural number in binary, then end of a number. -/
def encodeNat (m : ℕ) : List Bool := (Nat.bits m).flatMap digit ++ [false, true]

/-- The input: `σ`, the cost matrix, the strings. -/
def encodeInput {σ : ℕ} (d : Fin (σ + 1) → Fin (σ + 1) → ℕ) (S : List (List ℕ)) : List Bool :=
  (List.replicate σ true).flatMap digit ++ [false, true] ++
    (List.ofFn fun x => (List.ofFn (d x)).flatMap encodeNat).flatten ++
    S.flatMap fun s => s.flatMap encodeNat ++ [false, false]

/-- The output: the rows of the alignment. -/
def encodeAlignment (A : List (List (Option ℕ))) : List Bool :=
  A.flatMap fun r => r.flatMap (fun
    | some a => [true, true] ++ encodeNat a
    | none => [true, false]) ++ [false, false]

/-- Sum-of-pairs multiple sequence alignment has a polynomial-time `(2-ε)`-approximation. -/
theorem main :
    ∃ (q : ℕ) (g : List Bool → List Bool), 1 ≤ q ∧ PolyTimeFun g ∧
      ∀ (σ : ℕ) (d : Fin (σ + 1) → Fin (σ + 1) → ℕ) (S : List (List ℕ)),
        IsMetric d → (∀ s ∈ S, ∀ a ∈ s, a < σ) →
        ∃ A, g (encodeInput d S) = encodeAlignment A ∧ IsAlignment S A ∧
          ∀ A', IsAlignment S A' → q * spCost d A ≤ (2 * q - 1) * spCost d A' := by
  sorry

end OMA.S_g_msa_sum_of_pairs_below_two
