import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace OMA.S_mo_272224

/-- The open Euclidean unit disk `𝔻 = {x ∈ ℝ² : ‖x‖ < 1}`. -/
def unitDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- The classical planar Laplacian `Δw(x) = ∂₁²w(x) + ∂₂²w(x)` along the standard orthonormal
basis of `ℝ²`. -/
noncomputable def planarLaplacian
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • e₀)) s) 0 +
    deriv (fun s : ℝ => deriv (fun r : ℝ => w (x + r • e₁)) s) 0

/-- A real continuous linear operator on `ℝ²` is conformal (with nonvanishing derivative) if it
scales all Euclidean norms by a single strictly positive factor. -/
def IsConformalLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin 2), ‖L v‖ = c * ‖v‖

/-- A map `g : ℝ² → ℝ²` is a conformal diffeomorphism from the open unit disk `𝔻` onto `D` smooth
up to the boundary if `g` is `C²` on an open neighborhood of `closure 𝔻`, injective on
`closure 𝔻`, carries `𝔻` onto `D`, and has a conformal Fréchet derivative at every point of
`closure 𝔻`. -/
def IsSmoothConformalMap
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ closure unitDisk ⊆ U ∧ ContDiffOn ℝ 2 g U) ∧
    Set.InjOn g (closure unitDisk) ∧
    g '' unitDisk = D ∧
    ∀ x ∈ closure unitDisk, IsConformalLinearMap (fderiv ℝ g x)

/-- A function `u : ℝ² → ℝ → ℝ` is a classical solution of the Dirichlet heat equation
`u_t = Δu` on `Ω × (0, ∞)` with `u = 0` on `∂Ω × (0, ∞)` and initial datum `f` in `L¹(Ω)`. -/
def IsDirichletHeatSolution
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => u p.1 p.2) (closure Ω ×ˢ Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun x => u x t) Ω) ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun s => u x s) t ∧
      HasDerivAt (fun s => u x s) (planarLaplacian (fun y => u y t) x) t) ∧
    (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → u x t = 0) ∧
    Filter.Tendsto (fun t : ℝ => ∫ x in Ω, |u x t - f x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Existence of a continuous fixed-time transformation `F : L²(D) → L²(𝔻)` at time `t > 0`
sending `u(·, t)` to `v(·, t)` across all initial data `f ∈ L¹(D)` and all classical Dirichlet
heat solutions `u` on `D` with initial datum `f` and `v` on `𝔻` with pulled-back initial datum
`f ∘ g`. -/
def HasContinuousFixedTimeIntertwiner
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : Prop :=
  ∃ F : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict D) →
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict unitDisk),
    Continuous F ∧
    ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, MeasureTheory.IntegrableOn f D MeasureTheory.volume →
      ∀ u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
        IsDirichletHeatSolution D f u →
        IsDirichletHeatSolution unitDisk (f ∘ g) v →
        ∀ (u₂ : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict D))
          (v₂ : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict unitDisk)),
          (∀ᵐ x ∂MeasureTheory.volume.restrict D, u₂ x = u x t) →
          (∀ᵐ x ∂MeasureTheory.volume.restrict unitDisk, v₂ x = v x t) →
          F u₂ = v₂

/-- For every fixed time `t > 0` and every equal-area bounded planar domain `D ⊆ ℝ²` equipped
with a conformal diffeomorphism `g : 𝔻 → D` smooth up to the boundary, does there exist a
continuous fixed-time transformation `F_t : L²(D) → L²(𝔻)` mapping the time-`t` Dirichlet heat
state `u(·, t)` on `D` to the time-`t` Dirichlet heat state `v(·, t)` on `𝔻` with initial datum
`f ∘ g` for all `f ∈ L¹(D)`? -/
theorem main :
    ∀ t : ℝ, 0 < t →
      ∀ (D : Set (EuclideanSpace ℝ (Fin 2)))
        (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsSmoothConformalMap g D →
        MeasureTheory.volume D = MeasureTheory.volume unitDisk →
        HasContinuousFixedTimeIntertwiner D g t := by
  sorry

end OMA.S_mo_272224
