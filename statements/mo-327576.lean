import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# First variation in $L^2$ sense of the square of the Wasserstein metric

Source: https://mathoverflow.net/questions/327576

The ambient space is a finite-dimensional real inner product space with Lebesgue
measure. An additive Haar measure gives the same absolute continuity and $L^2$
conditions under any normalization. The fixed measure $\mu$ is a probability
measure with finite second moment. The argument $\rho$ ranges over all such
measures that are absolutely continuous with respect to Lebesgue measure. The
cost is the squared Euclidean distance, so the transport infimum is $W_2^2$.

The $L^2$ first variation is a Lebesgue-square-integrable function. Chapter 7 of
Santambrogio tests the right derivative along mixtures with all probability
measures having bounded, compactly supported densities. The derivative is the
pairing of the first variation with the difference of the measures. The
potential is taken on the marginal being varied and is the first component of
an integrable optimal Kantorovich dual pair for the squared-distance cost.
-/

namespace OMA.S_mo_327576

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The probability measures in $\mathcal P_2$. -/
def IsProbabilityWithSecondMoment (ρ : Measure E) : Prop :=
  IsProbabilityMeasure ρ ∧ Integrable (fun x => ‖x‖ ^ 2) ρ

/-- Couplings with first marginal `ρ` and second marginal `μ`. -/
def Couplings (ρ μ : Measure E) : Set (Measure (E × E)) :=
  {π | π.map Prod.fst = ρ ∧ π.map Prod.snd = μ}

/-- The squared Wasserstein distance on measures with finite second moment. -/
noncomputable def wassersteinSquared (ρ μ : Measure E) : ℝ :=
  sInf ((fun π : Measure (E × E) => ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) '' Couplings ρ μ)

/-- Bounds the density of `ν` by a finite constant and confines it to a compact set. -/
def HasBoundedCompactDensity (m ν : Measure E) : Prop :=
  ∃ (K : Set E) (C : ℝ≥0∞), IsCompact K ∧ C < ∞ ∧ ν ≤ C • m.restrict K

/-- The first component of an optimal dual pair for squared Euclidean distance. -/
def IsKantorovichPotential (ρ μ : Measure E) (φ : E → ℝ) : Prop :=
  ∃ ψ : E → ℝ, Integrable φ ρ ∧ Integrable ψ μ ∧
    (∀ x y, φ x + ψ y ≤ ‖x - y‖ ^ 2) ∧
    (∫ x, φ x ∂ρ) + (∫ y, ψ y ∂μ) = wassersteinSquared ρ μ

/-- The density first variation in the Lebesgue $L^2$ sense. -/
def IsL2FirstVariation (m ρ μ : Measure E) (φ : E → ℝ) : Prop :=
  MemLp φ 2 m ∧
  ∀ ν : Measure E, IsProbabilityMeasure ν → HasBoundedCompactDensity m ν →
    Integrable φ ρ ∧ Integrable φ ν ∧
    Tendsto (fun t : ℝ =>
      (wassersteinSquared (ENNReal.ofReal (1 - t) • ρ + ENNReal.ofReal t • ν) μ -
        wassersteinSquared ρ μ) / t)
      (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 ((∫ x, φ x ∂ν) - ∫ x, φ x ∂ρ))

/-- Does a Kantorovich potential give the $L^2$ first variation on $\mathbb R^d$? -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (m : Measure E), m.IsAddHaarMeasure →
      ∀ μ ρ : Measure E, IsProbabilityWithSecondMoment μ →
        IsProbabilityWithSecondMoment ρ → ρ ≪ m →
        ∃ φ : E → ℝ, IsKantorovichPotential ρ μ φ ∧ IsL2FirstVariation m ρ μ φ := by sorry

end OMA.S_mo_327576
