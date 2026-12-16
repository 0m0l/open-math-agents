import Mathlib

/-!
# Evolution operator for a linear parabolic equation

Source: https://mathoverflow.net/questions/207945

The question asks whether a small time derivative of a smooth positive definite elliptic
family can guarantee that its evolution operator is trace class at every positive time.
We formalize the counterexample in Denis Serre's comment to the claim as stated, which
allows elliptic operators of order zero. On the compact circle, for any real constant
`a > 0`, multiplication by `a` is the order-zero elliptic operator `A(t) = a I`.
It is smooth, self-adjoint, and positive definite, with `A'(t) = 0` at every time.
Its evolution `U(t) = exp(-a t) I` satisfies `U(0) = I` and `U'(t) = -A(t) U(t)`.
For every `t > 0`, `U(t)` fails to be trace class. Thus even a derivative bound that
allows the zero derivative cannot by itself ensure trace class in the stated class.

We use complex `L²` with normalized Haar measure on the circle of period one and real
time. We express trace class by the finite supremum of the absolute matrix-coefficient
sums over pairs of finite orthonormal families, the standard trace-norm characterization.
-/

namespace OMA.S_mo_207945

open scoped BigOperators InnerProductSpace

/-- Square-integrable functions on the circle of period one. -/
noncomputable abbrev CircleL2 :=
  MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨by norm_num⟩)

abbrev Operator := CircleL2 →L[ℂ] CircleL2

/-- An operator is trace class when its finite orthonormal matrix-coefficient sums are bounded. -/
def IsTraceClass (T : Operator) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (e f : Fin n → CircleL2),
    Orthonormal ℂ e → Orthonormal ℂ f →
      (∑ i : Fin n, ‖⟪e i, T (f i)⟫_ℂ‖) ≤ C

/-- Strict positivity of the quadratic form, together with self-adjointness. -/
def IsPositiveDefinite (T : Operator) : Prop :=
  (∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) ∧
  (∀ x : CircleL2, x ≠ 0 → 0 < (⟪x, T x⟫_ℂ).re)

/-- The constant operator of multiplication by `a`. -/
noncomputable def generator (a : ℝ) (_t : ℝ) : Operator :=
  a • ContinuousLinearMap.id ℂ CircleL2

/-- The evolution operator of the scalar generator. -/
noncomputable def evolution (a t : ℝ) : Operator :=
  Real.exp (-a * t) • ContinuousLinearMap.id ℂ CircleL2

theorem main : ∀ a : ℝ, 0 < a →
    ContDiff ℝ ⊤ (generator a) ∧
    (∀ t, IsPositiveDefinite (generator a t) ∧ HasDerivAt (generator a) 0 t) ∧
    evolution a 0 = ContinuousLinearMap.id ℂ CircleL2 ∧
    (∀ t, HasDerivAt (evolution a) (-((generator a t).comp (evolution a t))) t) ∧
    (∀ t > 0, ¬ IsTraceClass (evolution a t)) := by
  sorry

end OMA.S_mo_207945
