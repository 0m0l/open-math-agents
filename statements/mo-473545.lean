import Mathlib

/-!
# Local Wick rotation on a distinguishing boost quotient

Source: https://mathoverflow.net/questions/473545

This family exhibits an obstruction to a global analytic Wick rotation by
deformation in the complexification. The spacetime is the future Minkowski wedge
modulo a nonzero boost, presented as a real time axis times the unit circle
times a real plane. The natural complexification uses the same periodic angular
coordinate. On its complex cover the developing chart is
`(r, θ, x, y) ↦ (exp (r + c * θ), exp (r - c * θ), x, y)`.
Its derivative is invertible for `c > 0`, and the angular deck translation
acts by the complex boost, preserving the flat bilinear metric. An analytic
positive real slice obtained by deforming the original inclusion lifts to the
complex covering with the same deck action by homotopy lifting. Composing with
the developing chart gives the germs in `AnalyticWickGluing`. The theorem
excludes even a real analytic immersion with that lift.
See https://mathoverflow.net/a/165317 for the deformation definition.
-/

open Set Topology Filter unitInterval
open scoped Topology

noncomputable section

namespace OMA.S_mo_473545

abbrev Coordinates (K : Type*) := K × K × K × K

abbrev R4 := Coordinates ℝ

abbrev C4 := Coordinates ℂ

abbrev Angle := AddCircle (1 : ℝ)

abbrev Spacetime := ℝ × Angle × ℝ × ℝ

def project (x : R4) : Spacetime := (x.1, (x.2.1 : Angle), x.2.2.1, x.2.2.2)

def develop (c : ℝ) (x : R4) : R4 :=
  (Real.exp (x.1 + c * x.2.1), Real.exp (x.1 - c * x.2.1), x.2.2.1, x.2.2.2)

def positiveWedge : Set R4 := {v | 0 < v.1 ∧ 0 < v.2.1}

def boost (s : ℝ) (x : R4) : R4 :=
  (Real.exp s * x.1, Real.exp (-s) * x.2.1, x.2.2.1, x.2.2.2)

def shift (n : ℝ) (x : R4) : R4 := (x.1, x.2.1 + n, x.2.2.1, x.2.2.2)

def minkowski (x y : C4) : ℂ :=
  -x.1 * y.2.1 - x.2.1 * y.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2

def complexBoost (c : ℝ) (x : C4) : C4 :=
  ((Real.exp c : ℂ) * x.1, (Real.exp (-c) : ℂ) * x.2.1, x.2.2.1, x.2.2.2)

def complexify (x : R4) : C4 := (x.1, x.2.1, x.2.2.1, x.2.2.2)

def complexDevelop (c : ℝ) (z : C4) : C4 :=
  (Complex.exp (z.1 + (c : ℂ) * z.2.1), Complex.exp (z.1 - (c : ℂ) * z.2.1), z.2.2)

def positiveConj (x : C4) : C4 :=
  (-star x.2.1, -star x.1, star x.2.2.1, star x.2.2.2)

def realConj (x : C4) : C4 :=
  (star x.1, star x.2.1, star x.2.2.1, star x.2.2.2)

def futureCone (v : R4) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ v.2.2.1 ^ 2 + v.2.2.2 ^ 2 < 2 * v.1 * v.2.1

def futureVector (w : R4) : R4 := (w.1,w.2.1,0,0)

def TimelikeWedgePath (f : ℝ → R4) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, f t ∈ positiveWedge) ∧
    ∀ t ∈ Ioo 0 1, ∃ d, HasDerivAt f d t ∧ futureCone d

def pathChronological (c : ℝ) (P Q : Spacetime) : Prop :=
  ∃ p q : R4, project p = P ∧ project q = Q ∧
    ∃ f, TimelikeWedgePath f ∧ f 0 = develop c p ∧ f 1 = develop c q

def pullbackMinkowski (F : C4 → C4) (z u v : C4) : ℂ :=
  minkowski (fderiv ℂ F z u) (fderiv ℂ F z v)

def localReflection (F G : C4 → C4) : C4 → C4 := F ∘ (star ∘ G ∘ star)

structure CoordinateSlice (p : C4) where
  F : C4 → C4
  G : C4 → C4
  radius : ℝ
  radius_pos : 0 < radius
  region : Set C4
  isOpen_region : IsOpen region
  connected_region : IsPreconnected region
  center_mem : p ∈ region
  centerReal : star p = p
  F_center : F 0 = p
  G_center : G p = 0
  smoothF : ContDiffOn ℂ 2 F (Metric.ball 0 radius)
  smoothG : ∀ w ∈ region, ContDiffAt ℂ 2 G (star w)
  G_range : ∀ w ∈ region, G (star w) ∈ Metric.ball 0 (radius/4)
  rightInv : ∀ w ∈ region, (F ∘ G) =ᶠ[𝓝 (star w)] id
  leftInv_atCenter : (G ∘ F) =ᶠ[𝓝 0] id
  real_metric : ∀ x : R4, complexify x ∈ Metric.ball 0 radius →
    ∀ u v : R4, (pullbackMinkowski F (complexify x) (complexify u) (complexify v)).im = 0
  positive_metric : ∀ x : R4, complexify x ∈ Metric.ball 0 radius →
    ∀ u : R4, u ≠ 0 → 0 <
      (pullbackMinkowski F (complexify x) (complexify u) (complexify u)).re

def CoordinateSlice.tangentField {p : C4} (S : CoordinateSlice p) (w v : C4) : C4 :=
  fderiv ℝ (localReflection S.F S.G) w (star v)

/-- The complex coordinate increment corresponding to the angular generator. -/
def deckStep : C4 := (0, 1, 0, 0)

/-- A lift of a global positive real slice, in the flat developing coordinates.
The holomorphic germs parametrize the slice, and translate each chart image to
the origin. The last condition preserves the original angular winding. -/
def AnalyticWickGluing (c : ℝ) : Prop :=
  ∃ F : C4 → C4,
    (∀ p : R4, ∃ S : CoordinateSlice (0 : C4),
      ∀ᶠ z in 𝓝 (0 : C4), F (complexify p + z) = F (complexify p) + S.F z) ∧
    ∀ p : R4, ∀ᶠ z in 𝓝 (complexify p), F (z + deckStep) = complexBoost c (F z)

theorem main :
  ∀ c : ℝ, 0 < c →
    (∀ p : R4, complexDevelop c (complexify p) = complexify (develop c p)) ∧
    (∀ z : C4, complexDevelop c (z + deckStep) = complexBoost c (complexDevelop c z)) ∧
    (∀ z : C4, AnalyticAt ℂ (complexDevelop c) z ∧
      Function.Bijective (fderiv ℂ (complexDevelop c) z)) ∧
    (∀ p ∈ positiveWedge, futureCone (futureVector p)) ∧
    (∀ s p, futureVector (boost s p) = boost s (futureVector p)) ∧
    (∀ p : R4, Nonempty (CoordinateSlice (complexify (develop c p)))) ∧
    (∀ P Q : Spacetime, (∀ R, pathChronological c P R ↔ pathChronological c Q R) → P = Q) ∧
    (∀ P Q : Spacetime, (∀ R, pathChronological c R P ↔ pathChronological c R Q) → P = Q) ∧
    ¬ AnalyticWickGluing c := by
  sorry

end OMA.S_mo_473545
