import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Finiteness of the boundary poles of an algebraic power series

Source: https://mathoverflow.net/questions/200816 (Helene Sigloch, question v)
Credit: @samuelkahessay

This is the finite-poles assertion in (v). We count points, with T a tuple
of variables as in the polydisc formulation. The boundary is the norm sphere.
Algebraicity means a nonzero polynomial relation on the convergent series.
A pole is witnessed by an analytic quotient extending the series across
the radius, with vanishing denominator and nonvanishing numerator there.
The identity on the original disc ties that quotient to the given series.
-/

namespace OMA.S_mo_200816

open Metric
open scoped ENNReal

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

def boundaryPoles (f : (Fin n → K) → K) (c : Fin n → K) (r : ℝ) : Set (Fin n → K) :=
  {z | dist z c = r ∧
    ∃ (R : ℝ≥0∞) (g h : (Fin n → K) → K),
      ENNReal.ofReal r < R ∧
      (∃ p : FormalMultilinearSeries K (Fin n → K) K, HasFPowerSeriesOnBall g p c R) ∧
      (∃ p : FormalMultilinearSeries K (Fin n → K) K, HasFPowerSeriesOnBall h p c R) ∧
      (∃ x ∈ ball c r, h x ≠ 0) ∧
      (∀ x ∈ ball c r, h x * f x = g x) ∧ h z = 0 ∧ g z ≠ 0}

theorem main :
    ∀ (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
      (n : ℕ) (c : Fin n → K) (r : ℝ), 0 < r →
      ∀ (f : (Fin n → K) → K) (p : FormalMultilinearSeries K (Fin n → K) K),
      HasFPowerSeriesOnBall f p c (ENNReal.ofReal r) →
      (∃ P : MvPolynomial (Option (Fin n)) K, P ≠ 0 ∧
        ∀ x ∈ ball c r, MvPolynomial.eval (fun i => i.elim (f x) x) P = 0) →
      (boundaryPoles f c r).Finite := by
  sorry

end OMA.S_mo_200816
