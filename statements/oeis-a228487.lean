import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# A228487: Trace(Pi), where trace is defined in Comments.

Source: https://oeis.org/A228487
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a228487

def EventuallyPeriodic (w : ℕ → Bool) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n ≥ N, w (n + p) = w n

def PurelyPeriodic (w : ℕ → Bool) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, w (n + p) = w n

/-- The accelerated Euclidean algorithm defining the trace word of a rational
`x / y`, following the Mathematica definition cited by the OEIS entry. -/
def traceWordAux : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | fuel + 1, x, y =>
      if y ≤ 1 then []
      else
        let r := x % y
        let b := decide (r > y - r)
        b :: traceWordAux fuel y (if b then y - r else r)

def traceWordOfRat (q : ℚ) : List Bool :=
  traceWordAux (q.num.natAbs + q.den) q.num.natAbs q.den

/-- `w` is the trace of `r`: every coordinate of `w` eventually equals the
corresponding coordinate for the trace words of the convergents of `r`. -/
def IsTrace (r : ℝ) (w : ℕ → Bool) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ,
    ∀ n ≥ N, w k = (traceWordOfRat (Real.convergent r n)).getD k false

def IsQuadraticIrrational (r : ℝ) : Prop :=
  (¬ ∃ q : ℚ, r = q) ∧
    ∃ a b c : ℚ, a ≠ 0 ∧
      (a : ℝ) * r ^ 2 + (b : ℝ) * r + (c : ℝ) = 0

theorem main :
    (∀ w : ℕ → Bool, IsTrace Real.pi w → ¬ EventuallyPeriodic w) ∧
      (∀ k : ℕ, 0 < k →
        ∀ w : ℕ → Bool, IsTrace (Real.sqrt k) w → PurelyPeriodic w) ∧
      (∀ r : ℝ,
        (IsQuadraticIrrational r ∨
          (∃ s : ℚ, 0 < s ∧ r = (s : ℝ) * Real.exp 1) ∨
          (∃ s : ℚ, 0 < s ∧ r = (s : ℝ) * (Real.exp 1) ^ 2)) →
        ∀ w : ℕ → Bool, IsTrace r w → EventuallyPeriodic w) := by
  sorry

end OMA.S_oeis_a228487

