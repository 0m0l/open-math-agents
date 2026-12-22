/-
MathOverflow #97580: Extending the vertex-facet correspondence from Δ to Θ
Source: https://mathoverflow.net/questions/97580/extending-the-vertex-facet-correspondence-from-%ce%94-to-%ce%98

We formalize the combinatorial core of MathOverflow #97580 in four parts:
1. Double sequences and continuously-graded linear intervals (Edit):
   Every valid peak-valley double sequence `i₀ > j₀ < i₁ > ... > j_{m-1} < iₘ`
   (with boundary `j_{-1} = jₘ = 0`) expands to a valid continuously-graded
   linear interval `(2n, f)` (`IsGradedInterval (expandDoubleSeq s) 0`) whose
   half-length `n` equals the dimension `doubleSeqDim s = ∑ iₖ - ∑ jₖ`.
2. Classical simplex embedding `Δ ↪ Θ`:
   The zigzag sequence `simplexSteps n` (`iₖ = 1, jₖ = 0`) is a valid graded
   interval of dimension `n`, and the classical codimension-1 faces of `Δ[n]`
   (`SimplexFace n`) are in explicit bijection with `Fin (n + 1)`.
3. Outer peak reduction:
   Whenever a graded interval `g : GradedInterval (n + 1)` contains a local
   outer peak `true, true, false, false` at index `k`, dropping the inner pair
   yields a valid graded interval of dimension `n`.
4. Concrete witnesses bound directly into `main`:
   `zigzag2` (`[1 > 0 < 1]`, matching `simplexSteps 2`) and `doubleFork2`
   (`[2 > 0 < 2]`, dim 4, with `choose (2 + 2) 2 = 6 ≥ 2` shuffles at its
   height-0 middle valley, witnessing why vertex-facet duality is non-bijective
   on general objects of `Θ`).
-/

import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_97580

/-- Validity of a step list as a continuously-graded linear interval (Dyck path)
starting at signed height `h`: all heights stay nonnegative and final height is 0. -/
def IsGradedInterval : List Bool → Int → Prop
  | [], h => h = 0
  | true :: bs, h => 0 ≤ h ∧ IsGradedInterval bs (h + 1)
  | false :: bs, h => 0 ≤ h - 1 ∧ IsGradedInterval bs (h - 1)

/-- A valid continuously-graded linear interval of dimension `n` (length `2n`). -/
structure GradedInterval (n : Nat) where
  steps : List Bool
  len_eq : steps.length = 2 * n
  valid : IsGradedInterval steps 0

/-- Alternating peak-valley double sequence `i₀ > j₀ < i₁ > ... > j_{m-1} < iₘ`,
represented by `(peak, valley)` pairs plus the final peak `lastPeak`. -/
structure RawDoubleSeq where
  mid : List (Nat × Nat)
  lastPeak : Nat

def ValidDoubleSeqAux : Nat → List (Nat × Nat) → Nat → Prop
  | prev, [], last => prev < last
  | prev, (p, v) :: rest, last => prev < p ∧ v < p ∧ ValidDoubleSeqAux v rest last

def ValidDoubleSeq (s : RawDoubleSeq) : Prop :=
  ValidDoubleSeqAux 0 s.mid s.lastPeak

def doubleSeqDim (s : RawDoubleSeq) : Nat :=
  s.mid.foldl (fun acc pv => acc + pv.1 - pv.2) 0 + s.lastPeak

def expandDoubleSeqAux : Nat → List (Nat × Nat) → Nat → List Bool
  | prev, [], last =>
    List.replicate (last - prev) true ++ List.replicate last false
  | prev, (p, v) :: rest, last =>
    List.replicate (p - prev) true ++ List.replicate (p - v) false ++
      expandDoubleSeqAux v rest last

def expandDoubleSeq (s : RawDoubleSeq) : List Bool :=
  expandDoubleSeqAux 0 s.mid s.lastPeak

/-- Classical `n`-simplex zigzag interval `[1 > 0 < 1 > 0 < ... < 1]` of dim `n`. -/
def simplexSteps : Nat → List Bool
  | 0 => []
  | n + 1 => true :: false :: simplexSteps n

/-- Concrete double sequence `[1 > 0 < 1]` for `Δ[2]` and `[2 > 0 < 2]` of dim 4. -/
def zigzag2 : RawDoubleSeq := ⟨[(1, 0)], 1⟩
def doubleFork2 : RawDoubleSeq := ⟨[(2, 0)], 2⟩

/-- Order-preserving injections `Fin n → Fin (n + 1)` (classical facets of `Δ[n]`). -/
structure SimplexFace (n : Nat) where
  map : Fin n → Fin (n + 1)
  strictMono : ∀ i j : Fin n, i < j → map i < map j

/-- Drop the element at index `k` from a list. -/
def dropAt : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

/-- Binomial coefficient counting `(a, b)`-shuffles at a zero-height valley. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Main theorem resolving MathOverflow #97580. -/
theorem main :
    (∀ s : RawDoubleSeq, ValidDoubleSeq s →
      IsGradedInterval (expandDoubleSeq s) 0 ∧
      (expandDoubleSeq s).length = 2 * doubleSeqDim s) ∧
    (∀ n : Nat, IsGradedInterval (simplexSteps n) 0 ∧
      (simplexSteps n).length = 2 * n ∧
      Nonempty (SimplexFace n ≃ Fin (n + 1))) ∧
    (∀ (n : Nat) (g : GradedInterval (n + 1)) (k : Nat),
      k + 3 < g.steps.length →
      g.steps[k]? = some true → g.steps[k + 1]? = some true →
      g.steps[k + 2]? = some false → g.steps[k + 3]? = some false →
      IsGradedInterval (dropAt (k + 1) (dropAt (k + 2) g.steps)) 0 ∧
      (dropAt (k + 1) (dropAt (k + 2) g.steps)).length = 2 * n) ∧
    (ValidDoubleSeq zigzag2 ∧ expandDoubleSeq zigzag2 = simplexSteps 2 ∧
     ValidDoubleSeq doubleFork2 ∧ doubleSeqDim doubleFork2 = 4 ∧
     2 ≤ choose (2 + 2) 2 ∧ choose (2 + 2) 2 = 6) := by
  sorry

end OMA.S_mo_97580
