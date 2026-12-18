import Mathlib

/-!
Volume of an attraction basin for a negative gradient flow of a Morse function on
a compact Riemannian manifold. We use its metric, volume, the gradient energy
identity with slope equal to the gradient norm, and convergence to critical
points as in the question. The estimates hold for any finite Borel measure.
A sphere above the chosen energy level gives a trapping neighborhood verified
from the potential. Measure its inverse images under the time-n flow to obtain
increasing lower bounds. The unresolved volume after simultaneously testing
different minima bounds the error, and decreases to the mass outside their basins.
A second derivative bound L along radial geodesics gives the explicit condition
L*s^2/2 < b-f(p) ensuring that the ball of radius s lies in the basin.

A smooth periodic family on the flat circle illustrates the limits of local
information. Its value, first derivative and second derivative at zero are fixed,
while its basin occupies any prescribed fraction of the circumference.
Angles are lifted to the real line with the endpoints of a fundamental period
identified and arc length given by Lebesgue measure.

Source: https://mathoverflow.net/questions/262433
Credit: @dzako.
-/

namespace OMA.S_mo_262433
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
noncomputable section

structure Descent {X : Type*} [MetricSpace X] (f slope : X → ℝ) (flow : ℝ → X → X) : Prop where
  potential : Continuous f
  atZero : ∀ x, flow 0 x = x
  addTime : ∀ t s x, flow (t+s) x = flow t (flow s x)
  path : ∀ x, Continuous (fun t => flow t x)
  slice : ∀ t, Continuous (flow t)
  energy : ∀ x t, HasDerivAt (fun s => f (flow s x)) (-(slope (flow t x))^2) t
  criticalLimit : ∀ x, ∃ y, slope y = 0 ∧ Tendsto (fun t => flow t x) atTop (𝓝 y)

def isolatedMin {X : Type*} [MetricSpace X] (f slope : X → ℝ) (p : X) : Prop :=
  slope p = 0 ∧ ∃ R > 0, ∀ x, 0 < dist x p → dist x p ≤ R → f p < f x ∧ slope x ≠ 0

def barrier {X : Type*} [MetricSpace X] (f slope : X → ℝ) (p : X) (r b : ℝ) : Prop :=
  0 < r ∧ f p < b ∧ (∀ x, dist x p = r → b ≤ f x) ∧
  ∀ x, dist x p ≤ r → f x < b → slope x = 0 → x = p

def seed {X : Type*} [MetricSpace X] (f : X → ℝ) (p : X) (r b : ℝ) : Set X :=
  ball p r ∩ f ⁻¹' Iio b
def basin {X : Type*} [MetricSpace X] (flow : ℝ → X → X) (p : X) : Set X :=
  {x | Tendsto (fun t => flow t x) atTop (𝓝 p)}
def entry {X : Type*} [MetricSpace X] (flow : ℝ → X → X) (f : X → ℝ) (p : X)
    (r b : ℝ) (n : ℕ) : Set X := flow n ⁻¹' seed f p r b

def potential (a x : ℝ) := ((1-a)^2-(Real.cos x-a)^2)/(2*(1-a))
def slope1 (a x : ℝ) := (Real.cos x-a)*Real.sin x/(1-a)
def curve2 (a x : ℝ) := ((Real.cos x-a)*Real.cos x-(Real.sin x)^2)/(1-a)

def volumeEstimate : Prop := ∀ {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f slope : X → ℝ) (flow : ℝ → X → X), Descent f slope flow →
    (∀ p, isolatedMin f slope p → ∃ r b, barrier f slope p r b) ∧
    (∀ p r b, barrier f slope p r b →
      Monotone (entry flow f p r b) ∧ (⋃ n, entry flow f p r b n) = basin flow p ∧
      (∀ n, μ (entry flow f p r b n) ≤ μ (basin flow p)) ∧
      Tendsto (fun n => μ (entry flow f p r b n)) atTop (𝓝 (μ (basin flow p)))) ∧
    (∀ {k : ℕ} (p : Fin k → X) (r b : Fin k → ℝ), Function.Injective p →
      (∀ i, barrier f slope (p i) (r i) (b i)) →
      let E := fun i n => entry flow f (p i) (r i) (b i) n
      let U := fun n => (⋃ i, E i n)ᶜ
      (∀ i n, μ (basin flow (p i)) ≤ μ (E i n) + μ (U n)) ∧
      Tendsto (fun n => μ (U n)) atTop (𝓝 (μ (⋃ i, basin flow (p i))ᶜ)))

open scoped Manifold in
def gradientEnergy : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f speed : M → ℝ) (g : (x : M) → TangentSpace I x)
    (df : (x : M) → TangentSpace I x →L[ℝ] ℝ),
    (∀ x, HasMFDerivAt I 𝓘(ℝ,ℝ) f x (df x)) →
    (∀ x, df x (g x) = (speed x)^2) →
    ∀ γ : ℝ → M, IsMIntegralCurve (I := I) γ (fun x => -g x) →
    ∀ t, HasDerivAt (fun s => f (γ s)) (-(speed (γ t))^2) t

def radialControl {X : Type*} [MetricSpace X] (f : X → ℝ) (p : X) (s L : ℝ) : Prop :=
  ∀ x ∈ ball p s, ∃ (γ : ℝ → X) (v w : ℝ → ℝ), γ 0 = p ∧ γ 1 = x ∧ v 0 = 0 ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => f (γ u)) (v t) t ∧
      HasDerivAt v (w t) t ∧ w t ≤ L * dist x p ^ 2

def localVolumeEstimate : Prop := ∀ {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (f slope : X → ℝ) (flow : ℝ → X → X), Descent f slope flow →
    ∀ p r b s L, barrier f slope p r b → 0 ≤ L → s ≤ r → L*s^2/2 < b-f p →
    radialControl f p s L → ball p s ⊆ basin flow p ∧ μ (ball p s) ≤ μ (basin flow p)

def circleEstimate : Prop := ∀ θ ∈ Ioo (0:ℝ) Real.pi,
    let a := Real.cos θ
    Function.Periodic (potential a) (2*Real.pi) ∧
    (∀ x, HasDerivAt (potential a) (slope1 a x) x ∧
      HasDerivAt (slope1 a) (curve2 a x) x ∧ (slope1 a x = 0 → curve2 a x ≠ 0)) ∧
    potential a 0 = 0 ∧ slope1 a 0 = 0 ∧ curve2 a 0 = 1 ∧
    (∀ (flow : ℝ → ℝ → ℝ), (∀ x, flow 0 x = x) →
      (∀ x t, HasDerivAt (fun s => flow s x) (-slope1 a (flow t x)) t) →
      (Icc (-Real.pi) Real.pi ∩ basin flow 0 = Ioo (-θ) θ) ∧
      volume.real (Icc (-Real.pi) Real.pi ∩ basin flow 0) = 2*θ)

def circleExistence : Prop := ∀ a : ℝ, ∃ flow : ℝ → ℝ → ℝ, (∀ x, flow 0 x = x) ∧
  ∀ x t, HasDerivAt (fun s => flow s x) (-slope1 a (flow t x)) t

theorem main : gradientEnergy ∧ volumeEstimate ∧ localVolumeEstimate ∧ circleExistence ∧ circleEstimate := by
  sorry

end
end OMA.S_mo_262433
