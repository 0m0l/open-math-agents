import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Local asymptotics near zero for the Lévy law

Source: https://mathoverflow.net/questions/294118

The displayed additive error already follows from the uniform absolute local
limit theorem. In contrast, the attraction data do not determine a relative
leading term, even at a fixed normalization and at diverging positive lattice
locations where both laws have positive probability.

The strict half-stability of the limiting Lévy law is expressed by the law of
its scaled finite sums on the independent product space.
-/

namespace OMA.S_mo_294118

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable def levyMain (a x : ℝ) : ℝ :=
  Real.sqrt a * Real.exp (-a / (2 * x)) /
    (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x))

noncomputable def levyDensity (t : ℝ) : ℝ :=
  if 0 < t then levyMain 1 t else 0

noncomputable def levyLaw : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (levyDensity t))

noncomputable def samples (ν : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (samples ν) := by
  unfold samples
  infer_instance

noncomputable def norming (n : ℕ) : ℝ := (max 1 (n : ℝ)) ^ 2

noncomputable def scaledRealSums (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, ω i) / norming n

def partialSum (X : ℕ → (ℕ → ℝ) → ℤ) (n : ℕ) (ω : ℕ → ℝ) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

noncomputable def scaledSums (X : ℕ → (ℕ → ℝ) → ℤ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (partialSum X n ω : ℝ) / norming n

noncomputable def latticeMass (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℤ)
    (n : ℕ) (x : ℤ) : ℝ :=
  μ.real {ω | partialSum X n ω = x}

/-- Two consecutive atoms certify maximal lattice span one. -/
def LatticeIID (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℤ) : Prop :=
  iIndepFun X μ ∧ (∀ i, IdentDistrib (X 0) (X i) μ μ) ∧
    0 < μ {ω | X 0 ω = 1} ∧ 0 < μ {ω | X 0 ω = 2}

def GeometricSeparation : Prop :=
  ∀ [IsProbabilityMeasure levyLaw],
  (∀ n : ℕ, 0 < n → (samples levyLaw).map (scaledRealSums n) = levyLaw) →
  ∃ X Y : ℕ → (ℕ → ℝ) → ℤ,
    LatticeIID (samples levyLaw) X ∧ LatticeIID (samples levyLaw) Y ∧
    TendstoInDistribution (scaledSums X) atTop (fun t : ℝ => t)
      (fun _ => samples levyLaw) levyLaw ∧
    TendstoInDistribution (scaledSums Y) atTop (fun t : ℝ => t)
      (fun _ => samples levyLaw) levyLaw ∧
    Tendsto (fun n : ℕ => (n : ℝ) / norming n) atTop (nhds 0) ∧
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧
      (∀ n : ℕ, latticeMass (samples levyLaw) X n n = p ^ n ∧
        latticeMass (samples levyLaw) Y n n = q ^ n) ∧
      Tendsto (fun n : ℕ => latticeMass (samples levyLaw) X n n /
        latticeMass (samples levyLaw) Y n n) atTop (nhds 0) ∧
      ∀ lead : ℕ → ℝ, (∀ᶠ n in atTop, 0 < lead n) →
        ¬ (Tendsto (fun n : ℕ => latticeMass (samples levyLaw) X n n / lead n) atTop (nhds 1) ∧
          Tendsto (fun n : ℕ => latticeMass (samples levyLaw) Y n n / lead n) atTop (nhds 1))

def AdditiveRemainder : Prop :=
  ∀ (a η : ℕ → ℝ) (mass : ℕ → ℤ → ℝ) (density : ℝ → ℝ),
    (∀ n, 0 ≤ η n) →
    Tendsto η atTop (nhds 0) →
    (∀ n x, |mass n x - density ((x : ℝ) / a n) / a n| ≤ η n / a n) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ n (x : ℤ), 0 < x → (x : ℝ) ≤ a n →
        |mass n x - density ((x : ℝ) / a n) / a n| ≤
          ε n * a n / ((x : ℝ) * Real.sqrt x)

/-- Full answer: the displayed additive remainder is automatic, but the
stable attraction data do not determine a common relative leading term at the
divergent subscale location `x = n` under the fixed normalization `n²`. -/
theorem main : AdditiveRemainder ∧ GeometricSeparation := by
  sorry

end OMA.S_mo_294118
