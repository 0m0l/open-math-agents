import Mathlib

/-!
# Weighted reverse Poincaré inequalities for one-hidden-layer networks

Source: https://mathoverflow.net/questions/320492
Credit: @saphitv

The question asks for sufficient conditions. The first assertion fixes the
hidden directions, and asks for almost-everywhere differentiability and
square integrability of the features and their gradients. The features are
independent as elements of the weighted L² space. The second assertion allows
all hidden and output weights in one input dimension with ReLU activation,
as in the source's bias-free network, and gives the smallest constant.
For a probability law with density p, integration against the law is
integration with weight p. The last assertion exhibits failure already for
one sine neuron of unrestricted frequency under the standard Gaussian law.
-/

namespace OMA.S_mo_320492

open MeasureTheory

abbrev Input (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The hidden feature in direction w, with activation σ and no bias term. -/
noncomputable def ridge {n : ℕ} (σ : ℝ → ℝ) (w x : Input n) : ℝ :=
  σ (inner ℝ w x)

/-- The output layer is free to choose arbitrary real coefficients. -/
noncomputable def readout {X : Type*} {r : ℕ} (φ : Fin r → X → ℝ) (v : Fin r → ℝ) (x : X) : ℝ :=
  ∑ i, v i * φ i x

def ScalarReLU (f : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (v w : Fin r → ℝ), f = fun x => ∑ i, v i * max (w i * x) 0

def ScalarBound (μ : Measure ℝ) (K : ℝ) : Prop :=
  ∀ f g, ScalarReLU f → ScalarReLU g →
    (∫ x, (deriv f x - deriv g x)^2 ∂μ) ≤ K * ∫ x, (f x - g x)^2 ∂μ

/-- The mass and unnormalized second moment on each open half-line. -/
noncomputable def plusMass (μ : MeasureTheory.Measure ℝ) : ℝ := μ.real (Set.Ioi 0)
noncomputable def minusMass (μ : MeasureTheory.Measure ℝ) : ℝ := μ.real (Set.Iio 0)
noncomputable def plusMoment (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, x^2 ∂μ
noncomputable def minusMoment (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x in Set.Iio 0, x^2 ∂μ

theorem main :
    (∀ (n r : ℕ) (μ : Measure (Input n)) [IsProbabilityMeasure μ]
        (σ : ℝ → ℝ) (w : Fin r → Input n),
      let φ := fun i => ridge σ (w i)
      (∀ i, ∀ᵐ x ∂μ, DifferentiableAt ℝ (φ i) x) →
      ∀ hφ : ∀ i, MemLp (φ i) 2 μ,
      (∀ i, MemLp (gradient (φ i)) 2 μ) →
      LinearIndependent ℝ (fun i => (hφ i).toLp (φ i)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ v z : Fin r → ℝ,
        (∫ x, ‖gradient (readout φ v) x - gradient (readout φ z) x‖^2 ∂μ) ≤
          K * ∫ x, (readout φ v x - readout φ z x)^2 ∂μ) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ],
      μ {0} = 0 →
      Integrable (fun x : ℝ => x^2) μ →
      ∀ K : ℝ, ScalarBound μ K ↔
        max (plusMass μ / plusMoment μ) (minusMass μ / minusMoment μ) ≤ K) ∧
    (∀ K : ℝ, ∃ w : ℝ,
      K * (∫ x, (Real.sin (w*x))^2 ∂ProbabilityTheory.gaussianReal 0 1) <
        ∫ x, (deriv (fun y : ℝ => Real.sin (w*y)) x)^2 ∂ProbabilityTheory.gaussianReal 0 1) := by
  sorry

end OMA.S_mo_320492
