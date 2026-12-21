import Mathlib

/-!
# Taylor expansion on convenient manifolds

Source: https://mathoverflow.net/questions/497900

We work in an arbitrary chart at the initial point. The model space is tested
by its continuous real linear functionals, with no normability hypothesis.
Kriegl and Michor, The Convenient Setting of Global Analysis, Theorem 2.14(4),
identifies smooth curves by these tests. For a smooth curve `c` and time `t`,
the normalized secant is `s⁻¹ • (c (t + s) - c t)` for nonzero `s` and
`c' t` at zero. Each scalar test of this extension is the ordinary smooth
divided difference, so Theorem 2.14(4) gives a smooth vector-valued extension,
as in the proof of Theorem 3.18. This model-space property is used below to
construct vector derivatives and prove the two chain-rule identities.
The continuous linear dual separates points in a Hausdorff locally convex
space, so the scalar tests uniquely determine the velocity and acceleration.
Corollary 3.14 identifies ordinary smoothness on finite-dimensional parameter
spaces with the convenient notion. Thus a smooth chart function has smooth
pullbacks along all the scalarwise smooth finite-dimensional plots used below.
A chart domain is open in the curve topology, so its preimage under each such
plot is open in the ordinary topology of the parameter space.

In a chart, the connector of Section 37.28 has the form
`(x, v; w, b) ↦ (x, b + Γ x w v)`. The Hessian is the covariant derivative
of the differential under the dual connection. A curve on a closed interval
is taken smooth up to its endpoint, so its chart expression can be extended
locally across zero. A smooth cutoff in the real parameter extends this
expression to a total model-space curve without affecting the germ.

Reference: https://www.mat.univie.ac.at/~michor/apbookh-ams.pdf
-/

namespace OMA.S_mo_497900

open Filter
open scoped Asymptotics ContDiff Topology

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A plot tested by the continuous linear dual of the model space. -/
def WeakPlot {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (c : P → E) : Prop :=
  ∀ ℓ : E →L[ℝ] ℝ, ContDiff ℝ ∞ (fun t => ℓ (c t))

/-- A vector derivative of a curve, evaluated against every continuous linear functional. -/
def IsCurveDerivative (c v : ℝ → E) : Prop :=
  ∀ t (ℓ : E →L[ℝ] ℝ), HasDerivAt (fun s => ℓ (c s)) (ℓ (v t)) t

/-- Smooth extension of each normalized secant of a scalarwise smooth curve.
This is the division property of smooth curves in a convenient model space. -/
def HasSmoothSecants (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ c : ℝ → E, WeakPlot c → ∀ t : ℝ,
    ∃ q : ℝ → E, WeakPlot q ∧ ∀ s : ℝ, c (t + s) = c t + s • q s

/-- Openness of a chart range, expressed by finite-dimensional plots. -/
def PlotOpen (U : Set E) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (c : P → E), WeakPlot c → IsOpen (c ⁻¹' U)

/-- Smoothness of a real chart function, expressed by finite-dimensional plots. -/
def PlotSmooth (U : Set E) (φ : E → ℝ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (c : P → E), WeakPlot c → ∀ t, c t ∈ U → ContDiffAt ℝ ∞ (fun s => φ (c s)) t

/-- The differential of the chart function applied to a tangent vector. -/
def differential (φ : E → ℝ) (p v : E) : ℝ :=
  deriv (fun s : ℝ => φ (p + s • v)) 0

/-- The covariant Hessian in the chart, using the coefficients of the connector. -/
def covariantHessian (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E) (φ : E → ℝ) (p v w : E) : ℝ :=
  differential (fun x => differential φ x w) p v - differential φ p (Γ p v w)

/-- The covariant acceleration in the chart. -/
def covariantAcceleration (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E) (p v b : E) : E :=
  b + Γ p v v

/-- The second-order Taylor formula along a curve with an arbitrary linear connection.
The coordinate identity holds for every field of bilinear connection coefficients,
in particular for the coefficients of a smooth linear connector. -/
theorem main :
    ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [SeparatingDual ℝ E] (hE : HasSmoothSecants E) (U : Set E) (hU : PlotOpen U)
      (φ : E → ℝ) (hφ : PlotSmooth U φ)
      (Γ : E → E →ₗ[ℝ] E →ₗ[ℝ] E)
      (c : ℝ → E) (hc : WeakPlot c) (hp : c 0 ∈ U),
    ∃ v b : ℝ → E,
      (∀ w, IsCurveDerivative c w ↔ w = v) ∧
      (∀ w, IsCurveDerivative v w ↔ w = b) ∧
      (fun t : ℝ => φ (c t) -
        (φ (c 0) + t * differential φ (c 0) (v 0) +
          t ^ 2 / 2 * (covariantHessian Γ φ (c 0) (v 0) (v 0) +
            differential φ (c 0) (covariantAcceleration Γ (c 0) (v 0) (b 0)))))
        =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  sorry

end
end OMA.S_mo_497900
