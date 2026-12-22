import Mathlib

/-!
# Stable normal framings of parallelizable manifolds

Source: https://mathoverflow.net/questions/309309
Asker: Panagiotis Konstantis
Credit: @evnsnclr

The first question asks whether opposite orientations of the circle give distinct
classes in one-dimensional framed bordism under the construction in the question.

In the sentence asking whether the two classes depend on the orientation of the
circle, the orientation is the one induced by the chosen tangent framing.
We use the complex unit circle, writing every smooth tangent framing uniquely
as a nowhere-zero scalar function times the tangent vector i p at p.
Opposite orientations mean opposite signs at every point.

The sentence beginning with Any other embedding grants independence of the
embedding, so we use the unit circle in the complex plane. The displayed
trivialization of the stable normal bundle sends tangent and radial coordinates
to their sum in the plane. We realize the added tangent coordinate as an extra
ambient real axis. On the punctured plane we use log of the radius as the radial
normal coordinate, with unit derivative at radius one.

The sentence identifying framed bordism with the stable homotopy group allows
comparison by Pontryagin–Thom, as in https://mathoverflow.net/a/309315.
We use one-point compactifications with basepoint at infinity. Extra real axes
with their coordinate framing are suspensions, so equality means based homotopy
at some finite stage.

Not stated here: how to distinguish the two classes by framing the tangent
bundle. This is the conditional second question.

Controls: evaluated the collapse formula for the constant framings +1 and -1.
At the four cardinal points, three radii and three real normal coordinates,
compared the negative frame collapse with the positive frame collapse pre- and
post-composed by conjugation and reflection of one added axis. The values agreed.
Also checked that the zero section maps to zero and the excluded axis to infinity.
-/

namespace OMA.S_mo_309309

open scoped Manifold ContDiff

structure TangentFraming where
  coefficient : Circle → ℝ
  smooth : ContMDiff (𝓡 1) (𝓘(ℝ, ℝ)) ∞ coefficient
  nonzero : ∀ p, coefficient p ≠ 0

noncomputable def radialProjection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

abbrev Ambient (k : ℕ) := ℂ × ℝ × (Fin k → ℝ)

abbrev NormalCoordinates (k : ℕ) := ℂ × (Fin k → ℝ)

noncomputable def collapse (k : ℕ) (f : TangentFraming) :
    OnePoint (Ambient k) → OnePoint (NormalCoordinates k) :=
  fun x => x.elim OnePoint.infty fun (z, t, v) =>
    if hz : z ≠ 0 then
      let p := radialProjection z hz
      OnePoint.some
        (((Real.log ‖z‖ : ℝ) : ℂ) * (p : ℂ) +
          ((f.coefficient p * t : ℝ) : ℂ) * (Complex.I * (p : ℂ)), v)
    else
      OnePoint.infty

def SameFramedBordismClass (f g : TangentFraming) : Prop :=
  ∃ (k : ℕ) (H : C(unitInterval × OnePoint (Ambient k), OnePoint (NormalCoordinates k))),
    (∀ x, H (0, x) = collapse k f x) ∧
    (∀ x, H (1, x) = collapse k g x) ∧
    (∀ s, H (s, OnePoint.infty) = OnePoint.infty)

theorem main : ∀ f g : TangentFraming,
    (∀ p, f.coefficient p * g.coefficient p < 0) →
    ¬ SameFramedBordismClass f g := by
  sorry

end OMA.S_mo_309309
