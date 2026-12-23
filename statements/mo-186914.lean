import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Joint density of interview time, recalled lag, event status, and covariates

Source: https://mathoverflow.net/questions/186914

The design law of the pair (S,Z) has density g with respect to a sigma-finite
measure ν. For a fixed interview time s₀ one can take ν to be the product of
the point mass at s₀ and the covariate reference measure, and take g(s,z) to
be the covariate density. For varying interview times with a conditional
density h given Z, the joint design density on the product reference is
h(s,z) times the covariate density. The conditional density f of T and the
conditional recall probability r are jointly measurable in (s,z,t).
The proportional-hazards assumption specifies the conditional survival
function given (S,Z); thus its use assumes that the event-time model still
holds conditional on the interview design. The theorem allows any time
support, including the bounded interval in the question.

The two recall weights give two measures on ((S,Z),T). Pushing them
forward by the recording rules and adding gives the law of X=(S,V,δ,Z).
The reference for V is a unit atom at zero plus positive Lebesgue measure.
The reference for δ is counting measure on Bool. An exact positive lag uses
the density at T=S-V with unit Jacobian. An unrecalled past event gives
V=0. If a lag interval is also reported, its contribution to that atom is
the corresponding interval integral. The survival model alone leaves the
recall mechanism undetermined.
-/

namespace OMA.S_mo_186914

open MeasureTheory Set
open scoped ENNReal

/-- The interview design and covariates. -/
abbrev Design (Z : Type*) := ℝ × Z

/-- The four recorded coordinates in their original order. -/
abbrev Recorded (Z : Type*) := ℝ × ℝ × Bool × Z

variable {Z : Type*}

/-- The event has occurred at or before the interview. -/
noncomputable def occurred (s t : ℝ) : Bool := decide (t ≤ s)

/-- The recorded delay is zero except for a recalled past event. -/
noncomputable def delay (s t : ℝ) (recall : Bool) : ℝ :=
  if recall && occurred s t then s - t else 0

/-- Reorder the design, lag, and indicator into the original observation order. -/
def record (a : Design Z) (v : ℝ) (d : Bool) : Recorded Z := (a.1, v, d, a.2)

/-- Apply the observation rule on the branch with the given recall indicator. -/
noncomputable def observe (b : Bool) (x : Design Z × ℝ) : Recorded Z :=
  record x.1 (delay x.1.1 x.2 b) (occurred x.1.1 x.2)

/-- The conditional event time and recall weight on a single recall branch. -/
noncomputable def branchWeight (g : Design Z → ℝ≥0∞) (f r : Design Z → ℝ → ℝ≥0∞)
    (b : Bool) (x : Design Z × ℝ) : ℝ≥0∞ :=
  g x.1 * f x.1 x.2 * (if b then r x.1 x.2 else 1 - r x.1 x.2)

variable [MeasurableSpace Z]

/-- The law of the recorded vector obtained from the two latent recall branches. -/
noncomputable def observedLaw (ν : Measure (Design Z)) (g : Design Z → ℝ≥0∞)
    (f r : Design Z → ℝ → ℝ≥0∞) : Measure (Recorded Z) :=
  Measure.map (observe true) ((ν.prod volume).withDensity (branchWeight g f r true)) +
    Measure.map (observe false) ((ν.prod volume).withDensity (branchWeight g f r false))

/-- The mixed reference measure in the original observation coordinates. -/
noncomputable def reference (ν : Measure (Design Z)) : Measure (Recorded Z) :=
  Measure.map (fun x : Design Z × (ℝ × Bool) => record x.1 x.2.1 x.2.2)
    (ν.prod (((Measure.dirac (0 : ℝ)) + volume.restrict (Ioi 0)).prod
      (Measure.dirac false + Measure.dirac true)))

/-- The conditional mass of a future event. -/
noncomputable def futureMass (f : Design Z → ℝ → ℝ≥0∞) (a : Design Z) : ℝ≥0∞ :=
  ∫⁻ t in Ioi a.1, f a t

/-- The conditional mass of an unrecalled past event. -/
noncomputable def unrecalledMass (f r : Design Z → ℝ → ℝ≥0∞) (a : Design Z) : ℝ≥0∞ :=
  ∫⁻ t in Iic a.1, f a t * (1 - r a t)

/-- Latent past events whose lag is in the reported interval [lo, hi). -/
def binSet (lo hi : ℝ) : Set (Design Z × ℝ) :=
  {x | x.2 ∈ Ioc (x.1.1 - hi) (min (x.1.1 - lo) x.1.1)}

/-- The conditional mass of a specified interval among unrecalled past events. -/
noncomputable def binMass (f r : Design Z → ℝ → ℝ≥0∞) (lo hi : ℝ)
    (a : Design Z) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (a.1 - hi) (min (a.1 - lo) a.1), f a t * (1 - r a t)

/-- The subprobability law of observations with this reported interval. -/
noncomputable def unrecalledBinLaw (ν : Measure (Design Z)) (g : Design Z → ℝ≥0∞)
    (f r : Design Z → ℝ → ℝ≥0∞) (lo hi : ℝ) : Measure (Recorded Z) :=
  Measure.map (observe false)
    ((ν.prod volume).withDensity ((binSet lo hi).indicator (branchWeight g f r false)))

/-- The joint density in the original observation order. -/
noncomputable def density (g : Design Z → ℝ≥0∞) (f r : Design Z → ℝ → ℝ≥0∞)
    (x : Recorded Z) : ℝ≥0∞ :=
  let a : Design Z := (x.1, x.2.2.2)
  let v := x.2.1
  let d := x.2.2.1
  g a * (if v = 0 then
    if d then unrecalledMass f r a else futureMass f a
  else if d ∧ 0 < v then f a (a.1 - v) * r a (a.1 - v) else 0)

/-- Conditional integration under the observation rule. -/
noncomputable def observation (s : ℝ) (f r : ℝ → ℝ≥0∞)
    (φ : ℝ → Bool → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, f t *
    (r t * φ (delay s t true) (occurred s t) +
      (1 - r t) * φ (delay s t false) (occurred s t))

/-- The indicator of an exactly recalled positive lag. -/
noncomputable def positiveRecall (v : ℝ) (δ : Bool) : ℝ≥0∞ :=
  if δ = true ∧ 0 < v then 1 else 0

/-- The joint law, its measurable density, and the effects of interval reporting and recall. -/
theorem main : ∀ {Z : Type*} [MeasurableSpace Z] (ν : Measure (Design Z)) [SigmaFinite ν]
    (η : Z → ℝ) (surv : ℝ → ℝ) (g : Design Z → ℝ≥0∞)
    (f r : Design Z → ℝ → ℝ≥0∞),
    Measurable g → Measurable (Function.uncurry f) → Measurable (Function.uncurry r) →
    (∀ a t, r a t ≤ 1) → (∫⁻ a, g a ∂ν) = 1 → (∀ a, (∫⁻ t, f a t) = 1) →
    (∀ a u, (∫⁻ t in Ioi u, f a t) =
      ENNReal.ofReal (surv u ^ Real.exp (η a.2))) →
    (∀ b : Bool, Measurable (observe b : Design Z × ℝ → Recorded Z)) ∧
    SigmaFinite (reference ν) ∧
    Measurable (density g f r) ∧
    observedLaw ν g f r Set.univ = 1 ∧
    observedLaw ν g f r = (reference ν).withDensity (density g f r) ∧
    (∀ a, density g f r (record a 0 false) =
      g a * ENNReal.ofReal (surv a.1 ^ Real.exp (η a.2))) ∧
    (∀ lo hi, Measurable (binMass f r lo hi) ∧
      unrecalledBinLaw ν g f r lo hi =
        Measure.map (fun a => record a 0 true)
          (ν.withDensity (fun a => g a * binMass f r lo hi a))) ∧
    (∀ a, observation a.1 (f a) (fun _ => 0) positiveRecall = 0 ∧
      observation a.1 (f a) (fun _ => 1) positiveRecall =
        ∫⁻ t in Iio a.1, f a t) := by sorry

end OMA.S_mo_186914
