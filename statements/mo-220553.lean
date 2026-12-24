import Mathlib

/-!
# Geodesically convex neighborhoods in Finsler manifolds

Source: https://mathoverflow.net/questions/220553

Every point of a finite-dimensional smooth manifold with the Finsler metric
specified in the question has a countable neighborhood basis of geodesically
convex open sets. For each ordered pair of points in such a set, there is a
unique geodesic segment between them whose entire image lies in that set.

The question requires a continuous, nonnegative function on the tangent
bundle, smooth and positive off the zero section, positively homogeneous of
degree one, with positive definite fiber Hessian off zero. The Hessian here
is that of \(F\) itself, as written in the question. Its quadratic form is
expressed by taking the second derivative along an affine line in the fiber.
Geodesic segments use constant speed on the unit interval and locally minimize
length. Coincident endpoints allow the constant segment.
-/

namespace OMA.S_mo_220553

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The metric hypotheses in the question, including its literal Hessian condition. -/
structure FinslerMetric (F : TangentBundle 𝓘(ℝ, E) M → ℝ) : Prop where
  nonnegative : ∀ z, 0 ≤ F z
  continuous : Continuous F
  smooth_off_zero :
    ContMDiffOn (𝓘(ℝ, E)).tangent 𝓘(ℝ, ℝ) ∞ F {z | z.2 ≠ 0}
  positive_off_zero : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < F ⟨x, v⟩
  homogeneous : ∀ x (v : TangentSpace 𝓘(ℝ, E) x) (r : ℝ),
    0 < r → F ⟨x, r • v⟩ = r * F ⟨x, v⟩
  positive_hessian : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → w ≠ 0 →
    0 < deriv (deriv (fun t : ℝ => F ⟨x, v + t • w⟩)) 0

/-- The speed of a curve evaluated by the fiber function. -/
noncomputable def speed (F : TangentBundle 𝓘(ℝ, E) M → ℝ) (γ : ℝ → M) (t : ℝ) : ℝ :=
  F ⟨γ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1⟩

/-- Length on an ordered parameter interval. The endpoints do not affect the integral. -/
noncomputable def length (F : TangentBundle 𝓘(ℝ, E) M → ℝ)
    (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ENNReal.ofReal (speed F γ t)

/-- A constant-speed smooth segment that minimizes length on small parameter intervals. -/
def IsGeodesic (F : TangentBundle 𝓘(ℝ, E) M → ℝ) {x y : M} (γ : Path x y) : Prop :=
  let g : ℝ → M := γ.extend
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g (Ioo 0 1) ∧
  (∃ c : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, speed F g t = c) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
    ∀ a ∈ Icc (0 : ℝ) 1 ∩ Ioo (t - ε) (t + ε),
    ∀ b ∈ Icc (0 : ℝ) 1 ∩ Ioo (t - ε) (t + ε),
      a ≤ b → ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc a b) →
        η a = g a → η b = g b → length F g a b ≤ length F η a b

/-- The uniqueness quantifier only includes segments lying entirely inside the set. -/
def GeodesicallyConvex (F : TangentBundle 𝓘(ℝ, E) M → ℝ) (U : Set M) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃! γ : Path x y, IsGeodesic F γ ∧ ∀ t, γ t ∈ U

theorem main : ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (F : TangentBundle 𝓘(ℝ, E) M → ℝ),
    FinslerMetric F → ∀ p : M, ∃ U : ℕ → Set M,
      (∀ n, IsOpen (U n) ∧ p ∈ U n ∧ GeodesicallyConvex F (U n)) ∧
      ∀ V ∈ 𝓝 p, ∃ n, U n ⊆ V := by
  sorry

end OMA.S_mo_220553
