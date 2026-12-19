import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Squared increments of a Brownian bridge

Source: https://mathoverflow.net/questions/484056

For each fixed lag, the law is the weak limit of weighted sums of independent
chi-square variables with one degree of freedom. The weights are the eigenvalues
of explicit covariance matrices of scaled increments. For both integration domains,
the energy centered at the lag and divided by the lag to the power three halves
converges in law to a centered normal with variance four thirds.
-/

namespace OMA.S_mo_484056

open Filter Set MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology Interval

/-- The covariance kernel of a standard Brownian bridge. -/
noncomputable def kernel (s t : ℝ) : ℝ := min s t - s * t

/-- Covariance of two increments with starting times `s, t` and endpoints `u, v`. -/
noncomputable def incrementCov (s u t v : ℝ) : ℝ :=
  kernel u v - kernel u t - kernel s v + kernel s t

/-- Centered Gaussian law with the indicated covariance. -/
structure CenteredGaussianWith {ι : Type} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (C : Matrix ι ι ℝ) : Prop where
  gaussian : IsGaussian μ
  mean : (∫ z, z ∂μ) = 0
  cov : ∀ a b : EuclideanSpace ℝ ι, covarianceBilin μ a b = dotProduct a.ofLp (C.mulVec b.ofLp)

/-- Brownian bridge, specified by its continuous paths and the finite Gaussian
laws of its increments. Taking all starting times equal to zero recovers the
usual finite-dimensional distributions of the bridge itself. -/
structure IsBridge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ → Ω → ℝ) : Prop where
  coordinate : ∀ t, AEMeasurable (B t) P
  paths : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ B 0 ω = 0 ∧ B 1 ω = 0
  finiteLaw : ∀ (ι : Type) [Fintype ι] (s u : ι → ℝ) (r : ℝ),
    (∀ i, s i ∈ Icc 0 1) → (∀ i, u i ∈ Icc 0 1) →
    CenteredGaussianWith
      (P.map (fun ω => toLp 2 (fun i => r * (B (u i) ω - B (s i) ω))))
      (Matrix.of fun i j => r ^ 2 * incrementCov (s i) (u i) (s j) (u j))

/-- The upper integration endpoint, with or without wrapping. -/
noncomputable def endpoint (periodic : Bool) (x : ℝ) : ℝ := if periodic then 1 else 1 - x

/-- Shift by the lag, wrapping at the right endpoint in the periodic case. -/
noncomputable def shifted (periodic : Bool) (x t : ℝ) : ℝ :=
  if periodic then (if t + x ≤ 1 then t + x else t + x - 1) else t + x

/-- Left endpoint of a cell in the uniform mesh. -/
noncomputable def grid (a : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * (a / (n + 1 : ℕ))

/-- The two bridge evaluation times associated with one mesh cell. -/
noncomputable def sample (periodic : Bool) (x : ℝ) (n : ℕ) :
    Bool × Fin (n + 1) → ℝ := fun i =>
  let t := grid (endpoint periodic x) n i.2
  if i.1 then shifted periodic x t else t

/-- The covariance matrix of the scaled, sampled increments. -/
noncomputable def meshCov (p : Bool) (x : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let t := sample p x n
  (Matrix.of fun i j => (endpoint p x / (n + 1 : ℕ)) *
    incrementCov (t (false, i)) (t (true, i)) (t (false, j)) (t (true, j)))

/-- The one-degree-of-freedom chi-square law, defined as the square of a standard normal. -/
noncomputable def chiSquareOne : Measure ℝ := (gaussianReal 0 1).map (fun z => z ^ 2)

/-- The product measure makes the chi-square coordinates mutually independent. -/
noncomputable def approxLaw (p : Bool) (x : ℝ) (n : ℕ)
    (h : (meshCov p x n).IsHermitian) : Measure ℝ :=
  (Measure.pi (fun _ : Fin (n + 1) => chiSquareOne)).map
    (fun z => ∑ j, h.eigenvalues j * z j)

/-- The squared increment integral in either version of the question. -/
noncomputable def energy {Ω : Type*} (B : ℝ → Ω → ℝ) (periodic : Bool) (x : ℝ)
    (ω : Ω) : ℝ :=
  ∫ t in (0 : ℝ)..endpoint periodic x, (B (shifted periodic x t) ω - B t ω) ^ 2

/-- Probability laws of the integrals, and their centered small-lag Gaussian limit. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ → Ω → ℝ), IsBridge P B →
      ∀ (p : Bool),
        (∀ (x : ℝ), x ∈ Ioo 0 1 →
          ∃ laws : ℕ → ProbabilityMeasure ℝ, ∃ law : ProbabilityMeasure ℝ,
            (∀ n, ∃ h : (meshCov p x n).IsHermitian,
              (laws n : Measure ℝ) = approxLaw p x n h) ∧
            (law : Measure ℝ) = P.map (energy B p x) ∧
            Tendsto laws atTop (𝓝 law)) ∧
        ∃ laws : ℝ → ProbabilityMeasure ℝ,
          (∀ x ∈ Ioo (0 : ℝ) 1, (laws x : Measure ℝ) =
            P.map (fun ω => (energy B p x ω - x) / (x * Real.sqrt x))) ∧
          Tendsto laws (𝓝[>] 0) (𝓝 ⟨gaussianReal 0 (4 / 3), inferInstance⟩) := by sorry

end OMA.S_mo_484056
