import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Walsh–Hadamard phase retrieval with binary alphabet, MathOverflow 512654.
The source fixes the first entry to +1. All remaining signs are fair
and independent. In the wire format, true means +1 and false means −1.
The coefficient at zero is treated like every other transform coefficient.
-/

namespace OMA.S_mo_512654

abbrev Index (m : ℕ) := Fin (2 ^ m)

def walshEntry (m : ℕ) (k t : Index m) : ℤ :=
  (-1 : ℤ) ^ ((Finset.range m).filter fun i =>
    k.val.testBit i && t.val.testBit i).card

/-- The negative coordinates of a signal uniquely specify all its entries. -/
def signal (m : ℕ) (neg : Finset (Index m)) : List Bool :=
  List.ofFn fun t : Index m => decide (t ∉ neg)

/-- Output signs are listed in increasing Walsh-row order. Zero gives true. -/
def observe (m : ℕ) (neg : Finset (Index m)) : List Bool :=
  List.ofFn fun k : Index m =>
    decide (0 ≤ ∑ t : Index m, walshEntry m k t * (if t ∈ neg then (-1 : ℤ) else 1))

/-- Uniform sampling from this finite set fixes exactly coordinate zero. -/
def inputs (m : ℕ) : Finset (Finset (Index m)) :=
  (Finset.univ : Finset (Index m)).powerset.filter fun neg =>
    ∀ t ∈ neg, t.val ≠ 0

noncomputable def successRate (decode : List Bool → List Bool) (m : ℕ) : ℝ :=
  (((inputs m).filter fun neg => decode (observe m neg) = signal m neg).card : ℝ) /
    (inputs m).card

/-- A single deterministic Turing machine decodes the raw N observed bits in
time polynomial in N, with block success probability tending to one. -/
theorem main :
    ∃ decode : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id decode) ∧
      Filter.Tendsto (successRate decode) Filter.atTop (nhds 1) := by sorry

end OMA.S_mo_512654
