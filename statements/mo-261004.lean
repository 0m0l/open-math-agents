import Mathlib

/-!
# Rigidity at a single time in spherical heat comparison
Source: https://mathoverflow.net/questions/261004
Credit: @treybeathard-jpg

Work componentwise on the interior X with its Riemannian distance and volume.
Y is the ambient round sphere with its spherical distance. F is the minimal
immersion, K the intrinsic (Dirichlet for nonempty boundary) heat kernel and H
the heat kernel of the equatorial model at the ambient distance of the images.
The integrated model diagonal is exactly the volume ratio times the model trace.

We use the standard pointwise Cheng–Li–Yau comparison and its supersolution
property. The result applies to any kernels with these data. The conclusion
excludes a Dirichlet boundary and forces an isometric embedding for the distance,
which in a round sphere gives a once-covered great sphere. See the proof
comment for the geometric interpretation and converse.
-/

namespace OMA.S_mo_261004
open Filter Topology MeasureTheory

structure Comparison {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (K H : ℝ → X → X → ℝ) : Prop where
  contK : ∀ t, 0 < t → Continuous (fun z : X × X => K t z.1 z.2)
  contH : ∀ t, 0 < t → Continuous (fun z : X × X => H t z.1 z.2)
  diagK : ∀ t, 0 < t → Integrable (fun x => K t x x) μ
  diagH : ∀ t, 0 < t → Integrable (fun x => H t x x) μ
  pos : ∀ t, 0 < t → ∀ x y, 0 < K t x y
  lower : ∀ t, 0 < t → ∃ a : ℝ, 0 < a ∧ ∀ x y, a ≤ H t x y
  compare : ∀ t, 0 < t → ∀ x y, K t x y ≤ H t x y
  propagate : ∀ s t, 0 < s → 0 < t → ∀ x,
    Integrable (fun y => K t x y * K s y x) μ ∧
    Integrable (fun y => K t x y * H s y x) μ ∧
    (∫ y, K t x y * K s y x ∂μ) = K (s+t) x x ∧
    (∫ y, K t x y * H s y x ∂μ) ≤ H (s+t) x x

def Rate {X : Type} (K : ℝ → X → X → ℝ) (d : X → X → ℝ) : Prop :=
  ∀ x y, Tendsto (fun t => -4 * t * Real.log (K t x y)) (𝓝[>] 0) (𝓝 (d x y ^ 2))
theorem main :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [μ.IsOpenPosMeasure] (Y : Type) [MetricSpace Y]
      (F : X → Y) (K H : ℝ → X → X → ℝ),
      Comparison μ K H →
      ∀ T : ℝ, 0 < T → (∫ x, K T x x ∂μ) = (∫ x, H T x x ∂μ) →
        (∀ s, 0 < s → s < T → K s = H s) ∧
        (∀ s, 0 < s → s < T → ∃ a : ℝ, 0 < a ∧ ∀ x y, a ≤ K s x y) ∧
        (Rate K dist → Rate H (fun x y => dist (F x) (F y)) → Isometry F) := by
  sorry
end OMA.S_mo_261004
