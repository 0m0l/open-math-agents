import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Jump diffusions without manifold structure

Source: https://mathoverflow.net/questions/87864
Credit: @samuelkahessay

There is no unique maximal category without specifying what counts as
a diffusion. We use continuous Markov motion (possibly degenerate)
interrupted by finite activity jumps. Here is a construction with both
an explicit stochastic process and transition laws.

At the transition level any measurable space with a measurable real
action and a fixed point p suffices. Move by the action with a standard
Brownian coordinate until an independent unit exponential clock rings,
then jump to p and stay there. Independent Brownian increments and
memorylessness give the Markov interpretation. We verify measurability,
probability, time zero and Chapman-Kolmogorov. On a space with topology,
continuous orbits give continuous motion until the jump. We check these
paths and their laws on the product of any given Brownian and clock spaces.

Every nonempty Polish space admits the construction (use the trivial
action for pure jumps). For genuine diffusive motion we give a stronger
answer: any Hausdorff Borel space with an injective continuous real curve
missing p admits an action transporting Brownian translation along that
curve. In particular take an open subarc in any embedded interval and
one endpoint for p. No local compactness is needed. Conversely even a
nonconstant continuous stretch requires a nonconstant path, impossible
on totally disconnected Polish spaces. Thus requiring a genuine diffusion
and a genuine jump on *every* Polish space would give a negative answer.
-/
noncomputable section
namespace OMA.S_mo_87864
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {X : Type} [MeasurableSpace X]

def action (A : X → ℝ → X) (p : X) : Prop :=
  Measurable (Function.uncurry A) ∧ (∀ x, A x 0 = x) ∧
    (∀ x u v, A (A x u) v = A x (u+v)) ∧ (∀ u, A p u = p)

def survive (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-t : ℝ))
def jump (t : ℝ≥0) := ENNReal.ofReal (1 - Real.exp (-t : ℝ))

def law (A : X → ℝ → X) (p : X) (t : ℝ≥0) (x : X) : Measure X :=
  survive t • (gaussianReal 0 t).map (A x) + jump t • Measure.dirac p

def transitions (P : ℝ≥0 → X → Measure X) : Prop :=
  (∀ t, Measurable (P t)) ∧ (∀ t x, IsProbabilityMeasure (P t x)) ∧
  (∀ x, P 0 x = Measure.dirac x) ∧ (∀ s t x, (P s x).bind (P t) = P (s+t) x)

def path {Ω : Type} (A : X → ℝ → X) (p x : X) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (w : Ω × ℝ≥0) : X := if t < w.2 then A x (B t w.1) else p

theorem main :
    (∀ (X : Type) [MeasurableSpace X] (p : X),
      action (fun x _ => x) p ∧
      ∀ A, action A p → transitions (law A p)) ∧
    (∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] (p : X) (A : X → ℝ → X),
      action A p → (∀ x, Continuous (A x)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → (∀ t, Measurable (B t)) →
        ∀ (ν : Measure ℝ≥0) [IsProbabilityMeasure ν],
        (∀ t, ν (Ioi t) = survive t ∧ ν (Iic t) = jump t) →
        ∀ x, (∀ t, HasLaw (path A p x B t) (law A p t x) (P.prod ν)) ∧
        (∀ᵐ w ∂P, ∀ τ : ℝ≥0,
          ContinuousOn (fun t => path A p x B t (w,τ)) (Iio τ) ∧
          Filter.Tendsto (fun t => path A p x B t (w,τ))
            (nhdsWithin τ (Iio τ)) (nhds (A x (B τ w))) ∧
          ∀ t ≥ τ, path A p x B t (w,τ) = p)) ∧
    (∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X]
      (p : X) (f : ℝ → X), Continuous f → Function.Injective f → p ∉ range f →
      ∃ A, action A p ∧ (∀ x, Continuous (A x)) ∧ (∀ u v, A (f u) v = f (u+v))) ∧
    (∀ (X : Type) [TopologicalSpace X] [TotallyDisconnectedSpace X]
      (f : ℝ → X), Continuous f → ∀ u v, f u = f v) := by
  sorry

end OMA.S_mo_87864
