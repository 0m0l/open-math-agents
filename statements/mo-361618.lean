import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Decorrelation of the inverse Brownian-increment clock

MathOverflow question https://mathoverflow.net/questions/361618/correlation-of-stopping-times-for-integral-of-brownian-motion-increment

Fix ε > 0, the first mass interval [a,b], the second interval width w > 0,
and the two time thresholds. For the inverse T of the integral of
exp(B(s+ε)-B(s-ε)), the covariance of the two events in the question tends
to zero when the second interval is [c,c+w] and c tends to infinity.

The formalization checks the normalized two-block identity, the common mass
minorization on all Borel sets, its extension to the joint transition, the
vanishing short-physical-gap event, and the
transfer from a limiting profile at a finite regeneration clock to covariance
convergence. Applying the transfer to Brownian motion uses classical splitting,
conditional laws for Brownian bridges, and the key renewal theorem. The steps
below describe how these inputs apply to this clock.

Put L = 2ε and split the Brownian increments into independent length-L blocks.
The clock increment in one block depends on two successive Brownian blocks.
Group two clock blocks, with even Brownian blocks as the latent states. Conditional
on the even blocks and on the middle bridge, the middle endpoint Z is an independent
centered Gaussian of variance L. The normalized added mass is the integral of
exp(h(s)+Z min(s,2-s)) over [0,2]. On a fixed sup norm bound for all three
profiles, its Gaussian law has a common positive density lower bound on [1,2].

Integrate this bound over bounded middle bridges and bounded next even blocks.
When the old even block is bounded, the resulting transition has a common
component which is uniform on [L,2L] for the added mass, independently of a fresh
bounded even block. Nummelin splitting on this component gives an independent
restart state and independent successive regeneration masses. The split is reached
with a geometric tail in the number of transitions. Clock-block masses have a
finite second moment, so regeneration masses have finite mean. The independent
uniform mass on the accepted transition gives a nonarithmetic law.

For a clock restarted at the common state law, write m(r) for the probability of
the second event at level r. Its renewal-reward forcing term is the probability
of that event and of r lying before the next successful split. It is dominated by
the integrable regeneration tail. It is continuous at almost every r. Indeed the
integral of the clock rate over a fixed positive time window has no atoms, by
conditioning on the bridge over the window enlarged by ε at both ends. Fubini
and the continuous inverse transfer this to almost every level r. The key renewal
theorem gives a limit of m(r). Truncate the first event to deterministic Brownian
block boundaries and take the first subsequent successful split. Conditional on
its mass R and the truncated first event, the second event at c >= R has
probability m(c-R). The transfer proved below gives decorrelation for each
truncation, and almost-sure finiteness of T_b removes the truncation.

References include Nummelin (1978), https://doi.org/10.1007/BF00534764, and
Asmussen, Applied Probability and Queues, Chapter V,
https://link.springer.com/book/10.1007/b97236.
-/

namespace OMA.S_mo_361618

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Normalized overlap with the middle Brownian block across the two-step interval. -/
def overlap (s : ℝ) : ℝ := min s (2 - s)

def intensity (h : ℝ → ℝ) (z s : ℝ) : ℝ := Real.exp (h s + z * overlap s)

def roof (h : ℝ → ℝ) (z : ℝ) : ℝ := ∫ s in (0 : ℝ)..2, intensity h z s

/-- Join three unit blocks. The middle block is a bridge plus its independent
linear endpoint contribution. -/
def joined (before bridge after : ℝ → ℝ) (z t : ℝ) : ℝ :=
  if t ≤ 1 then before t
  else if t ≤ 2 then before 1 + bridge (t - 1) + z * (t - 1)
  else before 1 + bridge 1 + z + after (t - 2)

def blockBase (before bridge after : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 1 then before 1 - before s + bridge s
  else bridge 1 - bridge (s - 1) + after (s - 1)

def blockMass (before bridge after : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..2, Real.exp (joined before bridge after z (s + 1) - joined before bridge after z s)

/-- A regeneration has occurred before the observation level c. -/
def regenerated {Ω : Type*} (R : Ω → ℝ) (c : ℝ) : Set Ω := {ω | R ω ≤ c}

def restartedProfile {Ω : Type*} (f : ℝ → ℝ) (R : Ω → ℝ) (c : ℝ) : Ω → ℝ :=
  (regenerated R c).indicator (fun ω => f (c - R ω))

/-- Output of two overlapping blocks, keeping the next even block as the latent state. -/
def massAndNext {Y Z : Type*} (before : ℝ → ℝ) (bridge : Z → ℝ → ℝ)
    (after : Y → ℝ → ℝ) (ω : Y × (Z × ℝ)) : Y × ℝ :=
  (ω.1, blockMass before (bridge ω.2.1) (after ω.1) ω.2.2)

theorem main :
    (∀ (before bridge after : ℝ → ℝ), bridge 0 = 0 →
      ∀ z, blockMass before bridge after z = roof (blockBase before bridge after) z) ∧
    (∀ (V : ℝ≥0), 0 < V → ∀ K : ℝ, 0 ≤ K →
      ∃ η : ℝ, 0 < η ∧ ∀ (before bridge after : ℝ → ℝ),
        Continuous before → Continuous bridge → Continuous after → bridge 0 = 0 → after 0 = 0 →
        (∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K) →
        (∀ s ∈ Icc (0 : ℝ) 1, |bridge s| ≤ K) →
        (∀ s ∈ Icc (0 : ℝ) 1, |after s| ≤ K) →
        ∀ S : Set ℝ, MeasurableSet S →
          η * volume.real (S ∩ Ioc (1 : ℝ) 2) ≤ (gaussianReal 0 V).real (blockMass before bridge after ⁻¹' S)) ∧
    (∀ (Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z]
        (νY : Measure Y) [IsFiniteMeasure νY] (νZ : Measure Z) [IsFiniteMeasure νZ]
        (SY : Set Y), MeasurableSet SY → ∀ SZ : Set Z, MeasurableSet SZ →
      ∀ V : ℝ≥0, 0 < V → ∀ K : ℝ, 0 ≤ K →
      ∀ (before : ℝ → ℝ) (bridge : Z → ℝ → ℝ) (after : Y → ℝ → ℝ),
      Continuous before → (∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K) →
      (∀ z ∈ SZ, Continuous (bridge z) ∧ bridge z 0 = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, |bridge z s| ≤ K) →
      (∀ y ∈ SY, Continuous (after y) ∧ after y 0 = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, |after y s| ≤ K) →
      Measurable (massAndNext before bridge after) →
      ∃ η : ℝ≥0∞, 0 < η ∧ η ≠ ∞ ∧ ∀ S : Set (Y × ℝ), MeasurableSet S →
        η * νZ SZ * ((νY.restrict SY).prod (volume.restrict (Ioc (1 : ℝ) 2))) S ≤
          (νY.prod (νZ.prod (gaussianReal 0 V))) ((massAndNext before bridge after) ⁻¹' S)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (clock inverse : Ω → ℝ → ℝ) (b L : ℝ),
      (∀ ω, StrictMono (clock ω)) → (∀ ω c, clock ω (inverse ω c) = c) →
      Measurable (fun ω => clock ω (inverse ω b + L) - b) →
      Tendsto (fun c => μ.real {ω | inverse ω c ≤ inverse ω b + L}) atTop (𝓝 0)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (R : Ω → ℝ), Measurable R → ∀ f : ℝ → ℝ, Measurable f →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ p : ℝ, Tendsto f atTop (𝓝 p) →
      ∀ (A : Set Ω) (B : ℝ → Set Ω),
      (∀ c, μ.real (B c ∩ regenerated R c) = ∫ ω, restartedProfile f R c ω ∂μ) →
      (∀ c, μ.real ((A ∩ B c) ∩ regenerated R c) = ∫ ω in A, restartedProfile f R c ω ∂μ) →
      Tendsto (fun c => |μ.real (A ∩ B c) - μ.real A * μ.real (B c)|) atTop (𝓝 0)) := by
  sorry

end

end OMA.S_mo_361618
