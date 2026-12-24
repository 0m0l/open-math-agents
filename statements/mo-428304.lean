import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Evaluating the shifted Hermite sum

Source: https://mathoverflow.net/questions/428304

The Mehler kernel used in equation (3) satisfies a first-order differential equation
with polynomial coefficients of degrees four and three. The Leibniz rule gives a
recurrence with at most four preceding values and a fixed number of arithmetic
operations per step when those values are retained.
-/

namespace OMA.S_mo_428304

open Polynomial

/-- The physicists' Hermite polynomial, obtained by rescaling the probabilists' polynomial. -/
noncomputable def hermiteValue (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt 2) ^ n * aeval (Real.sqrt 2 * x) (Polynomial.hermite n)

/-- The Mehler expression as written in the question. -/
noncomputable def kernel (x y u : ℝ) : ℝ :=
  Real.exp (-(1 / 2) * Real.log (1 - u ^ 2) +
    2 * u * x * y / (1 + u) - u ^ 2 * (x - y) ^ 2 / (1 - u ^ 2))

/-- The denominator of the logarithmic derivative of the Mehler kernel. -/
noncomputable def den : Polynomial ℝ := (1 - X ^ 2) ^ 2

/-- The numerator of the logarithmic derivative of the Mehler kernel. -/
noncomputable def num (x y : ℝ) : Polynomial ℝ :=
  X - X ^ 3 + C (2 * x * y) * (1 + X ^ 2) - C (2 * (x ^ 2 + y ^ 2)) * X

/-- A derivative of a fixed polynomial, computed by polynomial arithmetic. -/
noncomputable def polyDeriv (p : Polynomial ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (Polynomial.derivative^[i] p).eval u

/-- The normalized derivatives computed using four preceding values. -/
noncomputable def ratio (x y u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ((∑ i ∈ Finset.range 4, (n.choose i : ℝ) *
          polyDeriv (num x y) i u * ratio x y u (n - i)) -
      (∑ i ∈ Finset.range 4, (n.choose (i + 1) : ℝ) *
          polyDeriv den (i + 1) u * ratio x y u (n - i))) / den.eval u
termination_by n => n
decreasing_by all_goals omega

/-- The unshifted sum identity supplied by Mehler's formula in the source. -/
def MehlerAt (x y : ℝ) : Prop :=
  ∀ v : ℝ, |v| < 1 → HasSum
    (fun n : ℕ => hermiteValue n x * hermiteValue n y / (n.factorial : ℝ) * (v / 2) ^ n)
    (kernel x y v)

theorem main :
    ∀ (x y u : ℝ) (s : ℕ), |u| < 1 →
      let value := u ^ s * kernel x y u * ratio x y u s
      iteratedDeriv s (kernel x y) u = kernel x y u * ratio x y u s ∧
      (MehlerAt x y → HasSum
        (fun n : ℕ => hermiteValue (n + s) x * hermiteValue (n + s) y /
          (n.factorial : ℝ) * (u / 2) ^ (n + s))
        value) := by sorry

end OMA.S_mo_428304
