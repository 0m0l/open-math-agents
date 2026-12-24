import Mathlib

/-!
The proposed uniform estimate fails for the usual negative Sobolev norm,
the dual of the Dirichlet test space. Translate the lower strip vertically
by one: s=0 is the bottom and s=1 is the interface. In the counterexamples
the upper forcing and interface datum are zero. The smooth lower forcing
has zero mean, and a smooth solution is given with upper velocity zero.
Every coupled solution satisfies the lower weak equation against tests
vanishing on the interface. Its vertical derivative alone violates the
bound. The test on the negative norm below also bounds the full Dirichlet
dual norm since the vertical derivative is one term of the H1 norm.

Source: https://mathoverflow.net/questions/410402
Credit: @dzako.
-/

namespace OMA.S_mo_410402

open Set Real MeasureTheory

abbrev Plane := ℝ × ℝ
abbrev Scalar := Plane → ℝ

noncomputable def area : Measure Plane :=
  ((volume : Measure ℝ).restrict (Icc (-1) 1)).prod ((volume : Measure ℝ).restrict (Icc 0 1))

noncomputable def size (g : Scalar) := sqrt (∫ z, (g z)^2 ∂area)

noncomputable def horizontal (φ : Scalar) (z : Plane) := fderiv ℝ φ z (1,0)
noncomputable def vertical (φ : Scalar) (z : Plane) := fderiv ℝ φ z (0,1)

def Test (φ : Scalar) :=
  ContDiff ℝ 1 φ ∧ (∀ x s : ℝ, φ (x+2,s) = φ (x,s)) ∧ ∀ x : ℝ, φ (x,1) = 0

def LowerEquation (f : ℝ → ℝ) (gx gy : Scalar) : Prop :=
  MemLp gx 2 area ∧ MemLp gy 2 area ∧ ∀ φ : Scalar, Test φ →
    (∫ z, gx z * horizontal φ z + gy z * vertical φ z ∂area) = ∫ z, f z.2 * φ z ∂area

theorem main : ∀ C : ℝ, 0 < C → ∃ (f v : ℝ → ℝ) (ε : ℝ),
    0 < ε ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 1 f ∧ (∫ s in (0:ℝ)..1, f s) = 0 ∧
    (∀ s : ℝ, -deriv (deriv v) s = f s) ∧ deriv v 0 = 0 ∧ deriv v 1 = 0 ∧
    (∀ φ : Scalar, Test φ → (∀ x : ℝ, φ (x,0) = 0) →
      |∫ z, f z.2 * φ z ∂area| ≤ ε * size (vertical φ)) ∧
    (∀ gx gy : Scalar, LowerEquation f gx gy → C * ε < size gy) := by
  sorry

end OMA.S_mo_410402
