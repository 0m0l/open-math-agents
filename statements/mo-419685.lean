import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
Source: https://mathoverflow.net/questions/419685

For data supported in a fixed Euclidean ball, assume that the ordinary
projection densities are uniformly bounded and the weighted projection
densities are uniformly bounded and Lipschitz. A compactly supported C¹
density satisfies these conditions by integration on parallel slices.
The densities below are specified by testing their pushforwards against
bounded measurable functions. For a Euclidean density the coarea formula
identifies these with the hyperplane integrals in the question.

The first conjunct identifies the weighted projection of the isotropic
Gaussian kernel whose covariance is σ² times the identity. The second
gives a nonnegative integrable majorant of the error simultaneously for
all unit directions and all slice locations. With n ≥ m^(3d+4) and
covariance m⁻² times the identity, its mean is at most C / m. Taking
m = floor(n^(1/(3d+4))) gives the requested polynomial decay, also for
the outer expectation of the supremum.
-/

namespace OMA.S_mo_419685

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

noncomputable def empiricalMean {Ω : Type*} {n : ℕ}
    (sample : Fin n → Ω) (f : Ω → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f (sample i)

noncomputable def gaussianShape (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

noncomputable def gaussianFirstShape (x : ℝ) : ℝ := x * gaussianShape x

noncomputable def gaussianNormalization : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

/-- Weighted one-dimensional projection density of one isotropic Gaussian kernel. -/
noncomputable def projectedKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (w u : E) (b : ℝ) (x : E) : ℝ :=
  let z := (b - ⟪x, w⟫_ℝ) / σ
  gaussianNormalization *
    (⟪x, u⟫_ℝ * gaussianShape z / σ + ⟪w, u⟫_ℝ * gaussianFirstShape z)

/-- A projection and its weighted signed projection, described by their Lebesgue densities. -/
def ProjectionDensities {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure T) (V : T → E) (w u : E) (D F : ℝ → ℝ) : Prop :=
  (∀ g : ℝ → ℝ, Measurable g → (∃ B : ℝ, ∀ t, |g t| ≤ B) →
    (∫ x, g ⟪V x, w⟫_ℝ ∂μ) = ∫ t, g t * D t) ∧
  (∀ g : ℝ → ℝ, Measurable g → (∃ B : ℝ, ∀ t, |g t| ≤ B) →
    (∫ x, ⟪V x, u⟫_ℝ * g ⟪V x, w⟫_ℝ ∂μ) = ∫ t, g t * F t)

abbrev Ball (d : ℕ) (R : ℝ) := {x : EuclideanSpace ℝ (Fin d) // ‖x‖ ≤ R}

theorem main :
    (∀ (d : ℕ) (σ : ℝ), 0 < σ →
      ∀ (w u x : EuclideanSpace ℝ (Fin d)), ‖w‖ = 1 →
      ∀ g : ℝ → ℝ, Measurable g →
      ∀ M : ℝ, 0 ≤ M → (∀ t, |g t| ≤ M) →
      (∫ z, ⟪x + σ • z, u⟫_ℝ * g ⟪x + σ • z, w⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∫ t, projectedKernel σ w u t x * g t) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (d n m : ℕ), 0 < m → m ^ (3 * d + 4) ≤ n →
      ∀ R : ℝ, 0 < R →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Ball d R)) [IsProbabilityMeasure μ],
      ∀ X : Fin n → Ω → Ball d R,
      (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = μ) →
      ∀ (D : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (L M MF : ℝ), 0 ≤ L → 0 ≤ M →
      (∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → ProjectionDensities μ Subtype.val w u (D w) (F w u)) →
      (∀ w, ‖w‖ = 1 → Measurable (D w)) →
      (∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → Measurable (F w u)) →
      (∀ w, ‖w‖ = 1 → ∀ t, |D w t| ≤ M) →
      (∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → ∀ t, |F w u t| ≤ MF) →
      (∀ w u, ‖w‖ = 1 → ‖u‖ = 1 → ∀ t s, |F w u t - F w u s| ≤ L * |t - s|) →
      ∃ H : Ω → ℝ, Integrable H P ∧ (∀ ω, 0 ≤ H ω) ∧
        (∀ ω w u, ‖w‖ = 1 → ‖u‖ = 1 → ∀ b : ℝ,
          |empiricalMean (fun i => X i ω)
            (fun x => projectedKernel (m : ℝ)⁻¹ w u b x.val) - F w u b| ≤ H ω) ∧
        (∫ ω, H ω ∂P) ≤ (L + M + 8 * R * Real.sqrt d * (4 + R) + R + 1) / (m : ℝ)) := by
  sorry

end OMA.S_mo_419685
