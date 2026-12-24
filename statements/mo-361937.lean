import Mathlib

/-!
# Complex Monge-Ampere equation with degenerate right hand side

Source: https://mathoverflow.net/questions/361937
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source takes a Kähler manifold
  `(X, ω₀)` with smooth solution `φ` of
  `(ω₀ + i∂∂̄φ)ⁿ = e^f ω₀ⁿ`, recalls the
  classical pluripotential estimate
  `sup_X |φ|` controlled by `‖e^f‖_{L^p}` for
  `p > 1`, and asks for results bounding
  `sup_X |φ|` by `‖e^{f+g}‖_{L^p}` in the
  degenerate case where `g = -∞` on a measure
  zero set (smooth outside it), so that
  `e^{pg} ω₀ⁿ/n!` is a positive measure, not a
  volume form. The main statement below is that
  bound.
* Encoding (all genuine Mathlib notions): the
  measure space, the functions `φ, f, g`, the
  null set, and the Hessian matrix field are
  genuine parameters; the Monge–Ampère equation
  is the genuine determinant equation
  `det Hess = e^f`, and the bound is a genuine
  `eLpNorm` inequality. Identifying `Hess` with
  `ω₀ + i∂∂̄φ`, the measure with `ω₀ⁿ/n!`, and
  the null set with the `-∞` locus is documented
  here rather than carried by a propositional
  field. Mathlib has measures, `Lp` norms and
  determinants but no Kähler geometry or
  pluripotential theory (scratch-verified names
  below).
-/

namespace OMA.S_mo_361937

/-- Monge–Ampère data: solution, right-hand
side, degenerate factor, Hessian, null set. -/
structure MongeAmpereData (n : ℕ) (X : Type)
    [MeasurableSpace X] [MeasureTheory.MeasureSpace X] where
  /-- The solution `φ`. -/
  φ : X → ℝ
  /-- The smooth right-hand side exponent `f`. -/
  f : X → ℝ
  /-- The degenerate factor exponent `g`. -/
  g : X → ℝ
  /-- Hessian matrix of `ω₀ + i∂∂̄φ`. -/
  Hess : X → Matrix (Fin n) (Fin n) ℂ
  /-- The measure-zero locus where `g = -∞`. -/
  Z : Set X

/-- Degenerate estimate: `sup |φ|` is bounded by
a constant times `‖e^{f+g}‖_{L^p}`. -/
theorem main :
    ∀ (n : ℕ) {X : Type} [MeasureTheory.MeasureSpace X]
      (D : MongeAmpereData n X)
      (hZ : MeasureTheory.volume D.Z = 0)
      (p : ℝ) (hp : 1 < p)
      (hEq : ∀ x : X, (D.Hess x).det = (Real.exp (D.f x) : ℂ))
      (hLp : MeasureTheory.eLpNorm (fun x => Real.exp (D.f x + D.g x))
          (ENNReal.ofReal p) MeasureTheory.volume ≠ ⊤),
      ∃ C : ℝ, ∀ x : X, |D.φ x| ≤ C *
        (MeasureTheory.eLpNorm (fun x => Real.exp (D.f x + D.g x))
          (ENNReal.ofReal p) MeasureTheory.volume).toReal := by
  sorry

end OMA.S_mo_361937
