import Mathlib

/-! # Probability that a drifted Gaussian process does not hit zero
https://mathoverflow.net/questions/409414

Semi-explicit dense-grid Gaussian quadrature. Specify the deterministic Wiener integral
by its continuous version and finite-dimensional Gaussian laws (integrated covariance).
-/
namespace OMA.S_mo_409414
open MeasureTheory ProbabilityTheory Set
noncomputable def clock (m : ℝ → ℝ) (σ t : ℝ) := ∫ s in (0 : ℝ)..t, (σ / (1 + m s)) ^ 2
noncomputable def gridLaw (m : ℝ → ℝ) (σ b : ℝ) {T : ℝ} (q : ℕ → Icc (0:ℝ) T) (n : ℕ) :=
  multivariateGaussian (WithLp.toLp 2 (fun i : Fin (n+1) => 1 + b * (q i : ℝ)))
    (fun i j => clock m σ (min (q i : ℝ) (q j : ℝ)))
noncomputable def obs {Ω : Type*} {T : ℝ} (X : Icc (0:ℝ) T → Ω → ℝ) (q : ℕ → Icc (0:ℝ) T) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 (fun i => X (q i) ω)
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ → ℝ) (b σ T : ℝ), 0 < b → 0 < σ → 0 ≤ T → ContinuousOn m (Ici 0) → AntitoneOn m (Ici 0) → (∀ s ≥ 0, m s ∈ Icc 0 1) →
    ∀ (X : Icc (0:ℝ) T → Ω → ℝ) (q : ℕ → Icc (0:ℝ) T), DenseRange q →
    (∀ ω, Continuous (fun s => X s ω)) → (∀ n, Measurable (obs X q n)) →
    (∀ n, P.map (obs X q n) = gridLaw m σ b q n) →
    P {ω | 0 < iInf (fun s => X s ω)} = ⨆ k : ℕ, ⨅ n : ℕ, gridLaw m σ b q n
      {v | ∀ i, 1 / ((k:ℝ)+1) ≤ v i} := by sorry
end OMA.S_mo_409414
