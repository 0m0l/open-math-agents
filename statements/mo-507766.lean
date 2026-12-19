import Mathlib

/-!
# Quantitative Mautner phenomenon

Source: https://mathoverflow.net/questions/507766

Let a compact Hausdorff SL₂(ℝ)-space carry a probability measure that changes by at most ε
in total variation under elements of the unit ball in the upper triangular parabolic.
Is there a choice of positive parameters f₁, f₂, f₃, tending to 1, infinity and 0 respectively
as ε tends to zero, such that on a set of measure at least f₁, each x has a set of unipotents
v in the unit ball of normalized Haar measure at least f₁ for which the forward orbit
averages of x and vx up to time f₂ have weak-* distance at most f₃?

The action and the weak-* pseudodistance are fixed. The measure may vary with ε, so the
chosen time can depend on the measure being tested. The length of g is its distance to the
identity. The proof uses only continuity, zero length of the identity, and compactness of
the closed unit ball, which also apply to the right invariant Riemannian distance in the
comments. Lebesgue measure in the upper unipotent coordinate is Haar measure.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace OMA.S_mo_507766

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ

noncomputable def flow (c t : ℝ) : G :=
  ⟨!![Real.exp (c * t), 0; 0, Real.exp (-(c * t))], by
    simp [Matrix.det_fin_two_of, ← Real.exp_add]⟩

def unipotent (u : ℝ) : G :=
  ⟨!![1, u; 0, 1], by simp [Matrix.det_fin_two_of]⟩

def PBall (ell : G → ℝ) : Set G := {g | g 1 0 = 0 ∧ ell g ≤ 1}

def VBall (ell : G → ℝ) : Set ℝ := {u | ell (unipotent u) ≤ 1}

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- The dual formula for the total variation norm of the difference of the measures. -/
def AlmostInvariant (ell : G → ℝ) (μ : ProbabilityMeasure X) (ε : ℝ) : Prop :=
  ∀ g ∈ PBall ell, ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    |(∫ x, f (g • x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ ε

noncomputable def timeProbability (T : ℝ) (hT : 0 < T) : ProbabilityMeasure ℝ :=
  ⟨cond volume (Ioc 0 T), cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc, sub_zero]; exact ne_of_gt (ENNReal.ofReal_pos.mpr hT))
    (by simp [Real.volume_Ioc])⟩

noncomputable def orbitAverage (c T : ℝ) (hT : 0 < T) (x : X) : ProbabilityMeasure X :=
  (timeProbability T hT).map (f := fun t : ℝ => flow c t • x) <| by
    have hf : Continuous (flow c) := by
      apply continuous_induced_rng.mpr
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [flow] <;> fun_prop
    exact (hf.smul continuous_const).measurable.aemeasurable

structure WeakDistance (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] where
  dist : ProbabilityMeasure X → ProbabilityMeasure X → ℝ
  continuous_dist : Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X =>
    dist p.1 p.2)
  self : ∀ μ, dist μ μ = 0
  symm : ∀ μ ν, dist μ ν = dist ν μ
  triangle : ∀ μ ν η, dist μ η ≤ dist μ ν + dist ν η

def QuantitativeMautner (ell : G → ℝ) (c : ℝ) (d : WeakDistance X)
    (μ : ProbabilityMeasure X) (p T e : ℝ) (hT : 0 < T) : Prop :=
  ∃ S : Set X, MeasurableSet S ∧ ENNReal.ofReal p ≤ (μ : Measure X) S ∧
    ∀ x ∈ S, ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ VBall ell ∧
      ENNReal.ofReal p ≤ cond volume (VBall ell) U ∧
      ∀ v ∈ U, d.dist (orbitAverage c T hT x) (orbitAverage c T hT (unipotent v • x)) ≤ e

abbrev Error := Ioc (0 : ℝ) 1

variable [instCompact : CompactSpace X] [instT2 : T2Space X]

include instCompact instT2 in
theorem main : ∀ (ell : G → ℝ)
    (hell : Continuous ell) (hell₁ : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1})
    (c : ℝ) (hc : 0 < c) (d : WeakDistance X) (μ : Error → ProbabilityMeasure X),
    ∃ (f₁ f₂ f₃ : Error → ℝ) (h₂ : ∀ ε, 0 < f₂ ε),
      (∀ ε, 0 < f₁ ε ∧ f₁ ε < 1 ∧ 0 < f₃ ε) ∧
      Tendsto f₁ (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) ∧
      Tendsto f₂ (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop ∧
      Tendsto f₃ (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
      ∀ ε, AlmostInvariant ell (μ ε) ε.val →
        QuantitativeMautner ell c d (μ ε) (f₁ ε) (f₂ ε) (f₃ ε) (h₂ ε) := by
  sorry

end OMA.S_mo_507766
