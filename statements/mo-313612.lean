import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The ordinary generating series of single-row shifted Schur functions

Source: https://mathoverflow.net/questions/313612

This is the first of the two series in the original question. We use the shifted power sums
of Okounkov–Olshanski (1.12), where coordinate i corresponds to p*_(i+1).
See https://arxiv.org/abs/q-alg/9605042, Theorem 12.1.

The reciprocal falling-factorial series is the unit-constant solution with logarithmic
derivative whose coefficient of degree i is the i-th input coordinate. Expanding that
series in the reciprocal falling-factorial basis amounts to inverting the triangular
Stirling transform. These definitions use that description of the single-row functions.
-/

namespace OMA.S_mo_313612

open Finset
open scoped PowerSeries

noncomputable def powerSumCoeff {A : Type*} [CommRing A] [Algebra ℚ A] (q : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 =>
    algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) *
      ∑ i ∈ range (n + 1), q i * powerSumCoeff q (n - i)
termination_by n => n
decreasing_by exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)

noncomputable def universalGenerator : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  PowerSeries.mk (powerSumCoeff MvPolynomial.X)

noncomputable def inverseStirling {A : Type*} [Ring A] (c : ℕ → A) : ℕ → A :=
  Nat.lt_wfRel.wf.fix fun n previous =>
    c n - ∑ k : Fin n, previous k k.isLt * (Nat.stirlingSecond n k : A)

noncomputable def universalRowTail : ℕ → MvPolynomial ℕ ℚ :=
  inverseStirling fun n => PowerSeries.coeff (n + 1) universalGenerator

/-- The single-row shifted Schur functions in the shifted power-sum coordinates. -/
noncomputable def universalShiftedComplete : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 => universalRowTail n

def finitePowerInput (r : ℕ) (q : Fin r → ℚ) : ℕ → ℚ :=
  fun i => if hi : i < r then q ⟨i, hi⟩ else 0

noncomputable def finiteSpecializedSeries (r : ℕ) (q : Fin r → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => MvPolynomial.aeval (finitePowerInput r q) (universalShiftedComplete n)

noncomputable def complexSpecializedSeries (r : ℕ) (q : Fin r → ℚ) : ℂ⟦X⟧ :=
  (finiteSpecializedSeries r q).map (algebraMap ℚ ℂ)

/-- A nonzero linear differential equation with complex polynomial coefficients. -/
def ComplexDFinite (f : ℂ⟦X⟧) : Prop :=
  ∃ (d : ℕ) (p : ℕ → Polynomial ℂ), p d ≠ 0 ∧
    (∑ i ∈ range (d + 1), (p i : ℂ⟦X⟧) * ((d⁄dX ℂ)^[i]) f) = 0

theorem main :
    ∃ (r : ℕ) (q : Fin r → ℚ), ¬ ComplexDFinite (complexSpecializedSeries r q) := by
  sorry

end OMA.S_mo_313612
