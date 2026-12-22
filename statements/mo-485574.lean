import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Computing the exponential form of a unitary operator

Source: https://mathoverflow.net/questions/485574

The complex Hilbert space is Lebesgue \(L^2([0,\pi/2])\), realized using restricted
Lebesgue measure on \(\mathbb R\). The operator is the unitary that sends each
\(\cos((2k+1)x)\) to \(\sin((2k+1)x)\), starting at \(k=0\). The dense cosine span
is the basis property given in the question.

For \(W=(1-U)/2\), the answer is the operator-norm convergent series
\(A=i\sum_{n=1}^{\infty}(W^n-(W^*)^n)/n\). The statement asserts convergence,
self-adjointness, and the exponential identity for this explicit generator.
-/

namespace OMA.S_mo_485574

open MeasureTheory
open scoped Real

noncomputable abbrev H := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) (π / 2)))

/-- The frequency of the \(k\)-th mode. -/
def frequency (k : ℕ) : ℝ := 2 * k + 1

/-- The \(k\)-th odd cosine mode in \(H\). -/
noncomputable def oddCos (k : ℕ) : H :=
  MemLp.toLp (fun x : ℝ ↦ (Real.cos (frequency k * x) : ℂ)) <| by
    have hc : Continuous (fun x : ℝ ↦ (Real.cos (frequency k * x) : ℂ)) := by fun_prop
    refine MemLp.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one (frequency k * x)

/-- The \(k\)-th odd sine mode in \(H\). -/
noncomputable def oddSin (k : ℕ) : H :=
  MemLp.toLp (fun x : ℝ ↦ (Real.sin (frequency k * x) : ℂ)) <| by
    have hc : Continuous (fun x : ℝ ↦ (Real.sin (frequency k * x) : ℂ)) := by fun_prop
    refine MemLp.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (frequency k * x)

theorem main :
    ∀ U : unitary (H →L[ℂ] H),
      (∀ k : ℕ, (U : H →L[ℂ] H) (oddCos k) = oddSin k) →
      Dense (↑(Submodule.span ℂ (Set.range oddCos)) : Set H) →
      let W : H →L[ℂ] H := (2 : ℂ)⁻¹ • (1 - (U : H →L[ℂ] H))
      ∃ A : H →L[ℂ] H,
        HasSum (fun n : ℕ ↦
          (Complex.I * ((n : ℂ) + 1)⁻¹) • (W ^ (n + 1) - (star W) ^ (n + 1))) A ∧
        IsSelfAdjoint A ∧ NormedSpace.exp (Complex.I • A) = (U : H →L[ℂ] H) := by sorry

end OMA.S_mo_485574
