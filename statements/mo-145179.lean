import Mathlib

open MeasureTheory Set Filter Manifold Bundle
open scoped ENNReal ContDiff Topology
noncomputable section

namespace OMA.S_mo_145179

variable {M : Type} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized Hausdorff volume for the Riemannian distance. Mathlib uses
    diameter powers, so the normalizing factor is the unit ball volume / 2^n. -/
def dvol (M : Type) [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] : Measure M :=
  let n := Module.finrank ℝ E
  (volume (Metric.ball (0 : E) 1) / 2 ^ n) • Measure.hausdorffMeasure (n : ℝ)

variable [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

abbrev Field (M : Type) [EMetricSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)

/-- Graph norm approximation by smooth functions. The tangent spaces
    of the real target are canonically the real line. -/
def approx (μ : Measure M) (f : M → ℝ) (D : Field E M) (compact : Bool) : Prop :=
  MemLp f 2 μ ∧ MemLp (fun x => ‖D x‖) 2 μ ∧
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g ∧
    (compact = true → HasCompactSupport g) ∧ eLpNorm (f - g) 2 μ < ε ∧
    let dg : Field E M := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
    eLpNorm (fun x => ‖D x - dg x‖) 2 μ < ε

/-- Local graph closure on each compact set, with one common weak differential. -/
def weakD (μ : Measure M) (f : M → ℝ) (D : Field E M) : Prop :=
  ∀ K : Set M, IsCompact K → approx E (μ.restrict K) f D false

inductive Domain
  | globalW
  | localW
  | zeroClosure
  | compactSupport

/-- Both readings of the last option are included. Support for a Sobolev
    class means support of some representative modulo null sets. -/
def belongs (μ : Measure M) (i : Domain) (f : M → ℝ) : Prop :=
  match i with
  | .globalW => ∃ D, approx E μ f D false
  | .localW => ∃ D, weakD E μ f D
  | .zeroClosure => ∃ D, approx E μ f D true
  | .compactSupport => (∃ D, approx E μ f D false) ∧
      ∃ K : Set M, IsCompact K ∧ ∀ᵐ x ∂μ.restrict Kᶜ, f x = 0

/-- Polarization of the dual metric gives the gradient inner product. -/
def gradientForm (μ : Measure M) (A : (M → ℝ) → Prop)
    (B : (M → ℝ) → (M → ℝ) → ℝ) : Prop :=
  ∀ f g, A f → A g → ∀ D G, weakD E μ f D → weakD E μ g G →
    let p := fun x => (‖D x + G x‖ ^ 2 - ‖D x - G x‖ ^ 2) / 4
    Integrable p μ ∧ B f g = ∫ x, p x ∂μ

def sq (μ : Measure M) (B : (M → ℝ) → (M → ℝ) → ℝ) (f : M → ℝ) : ℝ :=
  (∫ x, (f x)^2 ∂μ) + B f f

/-- The real symmetric form on a.e. classes, written on representatives.
    Closedness uses the squared form norm. Tightness uses ordinary 1-capacity
    as in MO 136598, with the infimum expanded on the open complement of K. -/
structure Good (μ : Measure M) (A : (M → ℝ) → Prop)
    (B : (M → ℝ) → (M → ℝ) → ℝ) : Prop where
  subL2 : ∀ f, A f → MemLp f 2 μ
  congr : ∀ f g h, A f → A h → f =ᵐ[μ] g → A g ∧ B f h = B g h
  zero : A 0
  linear : ∀ a : ℝ, ∀ f g h, A f → A g → A h →
    A (a • f + g) ∧ B (a • f + g) h = a * B f h + B g h
  symm : ∀ f g, A f → A g → B f g = B g f
  positive : ∀ f, A f → 0 ≤ B f f
  dense : ∀ f : M → ℝ, MemLp f 2 μ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ g, A g ∧ eLpNorm (f - g) 2 μ < ε
  closed : ∀ u : ℕ → M → ℝ, (∀ n, A (u n)) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → sq μ B (u m - u n) < ε) →
    ∃ f, A f ∧ Tendsto (fun n => sq μ B (u n - f)) atTop (𝓝 0)
  markov : ∀ f, A f →
    let g : M → ℝ := fun x => min 1 (max 0 (f x))
    A g ∧ B g g ≤ B f f
  strongLocal : ∀ f g, A f → A g → ∀ K : Set M, IsCompact K →
    (∀ᵐ x ∂μ.restrict Kᶜ, f x = 0) → ∀ U : Set M, IsOpen U → K ⊆ U →
    ∀ c : ℝ, (∀ᵐ x ∂μ.restrict U, g x = c) → B f g = 0
  regularForm : ∀ f, A f → ∀ ε : ℝ, 0 < ε →
    ∃ g, A g ∧ Continuous g ∧ HasCompactSupport g ∧ sq μ B (f - g) < ε
  regularSup : ∀ f : M → ℝ, Continuous f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
    ∃ g, A g ∧ Continuous g ∧ HasCompactSupport g ∧ ∀ x, |f x - g x| < ε
  tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set M, IsCompact K ∧
    ∃ f, A f ∧ (∀ᵐ x ∂μ.restrict Kᶜ, 1 ≤ f x) ∧ sq μ B f < ε



theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Type) [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M],
    ∃ i : Domain, ∃ B : (M → ℝ) → (M → ℝ) → ℝ,
      gradientForm E (dvol E M) (belongs E (dvol E M) i) B ∧
      Good (dvol E M) (belongs E (dvol E M) i) B := by sorry

end OMA.S_mo_145179
