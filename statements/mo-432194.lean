import Mathlib

/-!
# Donsker–Varadhan optimizers and the Laplace principle

Source https://mathoverflow.net/questions/432194

The Donsker–Varadhan identity and the Laplace principle are the premises
of the question. Applied to scalar multiples of the test function, they
give convergence of the variational values. Expectations under the
optimizing measures give supporting slopes of these values, and the
scaled relative entropy is the difference between the expectation and
the optimized value. A differentiable limiting pressure identifies both
limits at any maximizing point.

The discrete example uses the full probability simplex on two points.
Each measure equivalent to the reference is specified by its mass
`p ∈ (0,1)` on true. The observable and the rate are both 0 at false
and 1 at true. The reference probabilities are proportional to
`1` and `exp (-1 / ε)`, so the exponential tilt gives mass 1/2 to
each point. The Laplace principle is checked for every test function
on this finite discrete space, and both of the proposed limits fail
at each of the two maximizing points.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_432194

/-- Equivalent probability measures with finite relative entropy. An infinite
relative entropy gives objective value minus infinity and can be omitted. -/
def Admissible {Ω : Type*} [MeasurableSpace Ω] (ν μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≪ ν ∧ ν ≪ μ ∧ InformationTheory.klDiv μ ν ≠ ⊤

noncomputable def expectation {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ) (μ : Measure Ω) : ℝ := ∫ x, f x ∂μ

noncomputable def cost {Ω : Type*} [MeasurableSpace Ω]
    (ν μ : Measure Ω) (ε : ℝ) : ℝ := ε * (InformationTheory.klDiv μ ν).toReal

noncomputable def logMoment {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (f : Ω → ℝ) (ε t : ℝ) : ℝ :=
  ε * Real.log (∫ x, Real.exp (t * f x / ε) ∂ν)

noncomputable def objective {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (f : Ω → ℝ) (ε t : ℝ) (μ : Measure Ω) : ℝ :=
  t * expectation f μ - cost ν μ ε

/-- Points at infinite rate contribute minus infinity to the variational value. -/
noncomputable def limitingPressure {Ω : Type*} (f : Ω → ℝ)
    (I : Ω → ℝ≥0∞) (t : ℝ) : ℝ :=
  sSup (range (fun x : {x // I x ≠ ⊤} => t * f x - (I x).toReal))

def generalAnswer : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν μ : ℝ → Measure Ω) (f : Ω → ℝ)
    (I : Ω → ℝ≥0∞),
    Bornology.IsBounded (range f) →
    (∃ x, I x ≠ ⊤) →
    (∀ ε > 0, IsProbabilityMeasure (ν ε)) →
    (∀ ε > 0, ∀ t,
      IsGreatest (range (fun P : {P // Admissible (ν ε) P} => objective (ν ε) f ε t P))
        (logMoment (ν ε) f ε t)) →
    (∀ t, Tendsto (fun ε => logMoment (ν ε) f ε t) (𝓝[>] 0) (𝓝 (limitingPressure f I t))) →
    (∀ ε > 0, Admissible (ν ε) (μ ε) ∧
      objective (ν ε) f ε 1 (μ ε) = logMoment (ν ε) f ε 1) →
    (∀ t, Tendsto (fun ε => sSup
        (range (fun P : {P // Admissible (ν ε) P} => objective (ν ε) f ε t P)))
      (𝓝[>] 0) (𝓝 (limitingPressure f I t))) ∧
    (∀ m, Tendsto (fun ε => expectation f (μ ε)) (𝓝[>] 0) (𝓝 m) ↔
      Tendsto (fun ε => cost (ν ε) (μ ε) ε) (𝓝[>] 0) (𝓝 (m - limitingPressure f I 1))) ∧
    (∀ m, Tendsto (fun ε => expectation f (μ ε)) (𝓝[>] 0) (𝓝 m) →
      ∀ t, limitingPressure f I 1 + (t - 1) * m ≤ limitingPressure f I t) ∧
    (∀ x, I x ≠ ⊤ → f x - (I x).toReal = limitingPressure f I 1 →
      DifferentiableAt ℝ (limitingPressure f I) 1 →
      Tendsto (fun ε => expectation f (μ ε)) (𝓝[>] 0) (𝓝 (f x)) ∧
      Tendsto (fun ε => cost (ν ε) (μ ε) ε) (𝓝[>] 0) (𝓝 (I x).toReal))

/-- A Bernoulli law is parameterized by its mass at true. -/
def binaryExpectation (p : ℝ) (g : Bool → ℝ) : ℝ :=
  (1 - p) * g false + p * g true

noncomputable def binaryKL (p q : ℝ) : ℝ :=
  (1 - p) * Real.log ((1 - p) / (1 - q)) + p * Real.log (p / q)

noncomputable def referenceMass (ε : ℝ) : ℝ :=
  Real.exp (-1 / ε) / (1 + Real.exp (-1 / ε))

def binaryRate (x : Bool) : ℝ := if x then 1 else 0

noncomputable def binaryPressure (ε : ℝ) (g : Bool → ℝ) : ℝ :=
  ε * Real.log (binaryExpectation (referenceMass ε) (fun x => Real.exp (g x / ε)))

noncomputable def binaryScore (ε p : ℝ) : ℝ :=
  binaryExpectation p binaryRate - ε * binaryKL p (referenceMass ε)

def counterexample : Prop :=
  (∀ ε > 0, referenceMass ε ∈ Ioo 0 1 ∧
    IsGreatest (range (fun p : Ioo (0 : ℝ) 1 => binaryScore ε p)) (binaryScore ε (1 / 2)) ∧
    binaryScore ε (1 / 2) = binaryPressure ε binaryRate) ∧
  (∀ g, Tendsto (fun ε => binaryPressure ε g) (𝓝[>] 0)
    (𝓝 (max (g false - binaryRate false) (g true - binaryRate true)))) ∧
  binaryExpectation (1 / 2) binaryRate = 1 / 2 ∧
  Tendsto (fun ε => ε * binaryKL (1 / 2) (referenceMass ε)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
  (∀ x : Bool, binaryRate x - binaryRate x =
      max (binaryRate false - binaryRate false) (binaryRate true - binaryRate true) ∧
    ¬ Tendsto (fun _ : ℝ => binaryExpectation (1 / 2) binaryRate)
        (𝓝[>] 0) (𝓝 (binaryRate x)) ∧
    ¬ Tendsto (fun ε => ε * binaryKL (1 / 2) (referenceMass ε))
        (𝓝[>] 0) (𝓝 (binaryRate x)))

theorem main : generalAnswer ∧ counterexample := by
  sorry

end OMA.S_mo_432194
