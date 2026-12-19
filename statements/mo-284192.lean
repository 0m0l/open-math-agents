import Mathlib

/-!
# The Hopf fiber-average bracket fails the Leibniz rule

Source: https://mathoverflow.net/questions/284192

Scope: the explicit question in the Hopf-bundle remark asking whether the proposed
pullback of the averaged Poisson bracket satisfies Leibniz on the standard three-sphere.
The two numbered questions are outside the scope of this statement.

The spheres are given by their unit Euclidean coordinate equations. The circle acts
by simultaneous phase rotation and the Hopf map is the usual complex-coordinate
map. The average uses normalized circle Haar measure on an orbit. In a chart at the
north pole, the bracket on the unit two-sphere is the Jacobian divided by the
coefficient of the outward area form. The source pole maps to that chart's center.
-/

namespace OMA.S_mo_284192

open MeasureTheory TopologicalSpace
open scoped ContDiff

abbrev S3 := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}

abbrev S2 := {y : ℂ × ℝ // Complex.normSq y.1 + y.2 ^ 2 = 1}

def hopf (p : S3) : S2 :=
  ⟨(2 * p.1.1 * star p.1.2, Complex.normSq p.1.1 - Complex.normSq p.1.2), by
    dsimp
    rw [Complex.normSq_mul, Complex.normSq_mul]
    simp only [show ∀ z : ℂ, Complex.normSq (starRingEnd ℂ z) = Complex.normSq z
      from Complex.normSq_conj]
    norm_num
    calc
      _ = (Complex.normSq p.1.1 + Complex.normSq p.1.2) ^ 2 := by ring
      _ = 1 := by rw [p.2, one_pow]⟩

def rotate (g : Circle) (p : S3) : S3 :=
  ⟨((g : ℂ) * p.1.1, (g : ℂ) * p.1.2), by
    dsimp
    rw [Complex.normSq_mul, Complex.normSq_mul, Circle.normSq_coe, one_mul, one_mul]
    exact p.2⟩

def north : S2 := ⟨(0, 1), by norm_num⟩

def northCoordinates (p : S2) : ℝ × ℝ := (p.1.1.re, p.1.1.im)

noncomputable def northChartOn (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1) : S2 :=
  ⟨(⟨u.1, u.2⟩, Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2))), by
    rw [Real.sq_sqrt (sub_nonneg.mpr hu)]
    change u.1 * u.1 + u.2 * u.2 + (1 - (u.1 ^ 2 + u.2 ^ 2)) = 1
    ring⟩

noncomputable def northChart (u : ℝ × ℝ) : S2 :=
  if hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1 then northChartOn u hu else north

noncomputable def northTangent : (ℝ × ℝ) →L[ℝ] (ℂ × ℝ) :=
  fderiv ℝ (fun u : ℝ × ℝ => (northChart u).1) 0

noncomputable def northPartial (f : S2 → ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  fderiv ℝ (f ∘ northChart) 0

noncomputable def northJacobian (f g : S2 → ℝ) : ℝ :=
  northPartial f (1, 0) * northPartial g (0, 1) -
    northPartial f (0, 1) * northPartial g (1, 0)

-- The outward-normal area form on the unit sphere, evaluated on ambient
-- representatives of tangent vectors, is det[p,u,v].
def sphereArea (p : S2) (u v : ℂ × ℝ) : ℝ :=
  p.1.1.re * (u.1.im * v.2 - u.2 * v.1.im) -
    p.1.1.im * (u.1.re * v.2 - u.2 * v.1.re) +
    p.1.2 * (u.1.re * v.1.im - u.1.im * v.1.re)

noncomputable def northAreaCoefficient : ℝ :=
  sphereArea north (northTangent (1, 0)) (northTangent (0, 1))

noncomputable def areaPoissonAtNorth (f g : S2 → ℝ) : ℝ :=
  northJacobian f g / northAreaCoefficient

noncomputable local instance : MeasurableSpace Circle := borel Circle

local instance : BorelSpace Circle := ⟨rfl⟩

noncomputable def circleProbability : Measure Circle :=
  Measure.haarMeasure (⊤ : PositiveCompacts Circle)

def sourcePole : S3 := ⟨(1, 0), by norm_num⟩

noncomputable def hopfSection (b : S2) : S3 := by
  letI : Nonempty S3 := ⟨sourcePole⟩
  exact Classical.epsilon (fun p => hopf p = b)

-- Transport normalized group Haar measure to the actual Hopf fiber.
noncomputable def fiberMeasure (b : S2) : Measure S3 :=
  Measure.map (fun g : Circle => rotate g (hopfSection b)) circleProbability

noncomputable def fiberAverage (f : S3 → ℝ) (b : S2) : ℝ :=
  ∫ g : Circle, f (rotate g (hopfSection b)) ∂circleProbability

def SphereSmooth (f : S3 → ℝ) : Prop :=
  ∃ F : ℂ × ℂ → ℝ, ContDiff ℝ ∞ F ∧ ∀ p : S3, F p.1 = f p

-- The original pulled-back bracket, evaluated at one point at which the
-- Leibniz rule must hold. The chart used here is at its image under hopf.
noncomputable def liftedBracketAtPole (f g : S3 → ℝ) : ℝ :=
  areaPoissonAtNorth (fiberAverage f) (fiberAverage g)

theorem main :
  ∃ f g h : S3 → ℝ, SphereSmooth f ∧ SphereSmooth g ∧ SphereSmooth h ∧
    liftedBracketAtPole f (fun p => g p * h p) ≠
      liftedBracketAtPole f g * h sourcePole + g sourcePole * liftedBracketAtPole f h := by
  sorry

end OMA.S_mo_284192
