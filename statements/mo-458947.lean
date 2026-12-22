import Mathlib

/-!
# Intrinsic displacement of Brownian motion before exit

Source: https://mathoverflow.net/questions/458947 (Benjamin)
Credit: @asieke

For every open set D, every starting point o ∈ D and all positive
times T, the supremum of the intrinsic distance from o up to T
and before first exit has a Gaussian upper tail. The constants
are independent of the open set. No boundary regularity is needed.

A route is a polygonal path in D with its length. In an open set
this gives the usual intrinsic distance. Each rectifiable curve
admits a sufficiently fine inscribed polygon in D of no greater
length, by compactness of the parameter interval. We express the
event sup ≥ R by testing all positive r < R, so that even a level
only approached at exit is covered. We use outer probability.

The process is specified by continuous paths and the standard
Brownian transition law given the past, tested against arbitrary
nonnegative measurable functions.
-/

namespace OMA.S_mo_458947

open MeasureTheory Set
open scoped ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

inductive Route (D : Set (E d)) (o : E d) : E d → ℝ → Prop where
  | start (h : o ∈ D) : Route D o o 0
  | step {x y : E d} {l : ℝ} : Route D o x l → segment ℝ x y ⊆ D →
      Route D o y (l + dist x y)

def crossing (D : Set (E d)) (o : E d) (B : ℝ → X → E d) (T R : ℝ) : Set X :=
  {ω | ∀ r : ℝ, 0 < r → r < R → ∃ s ∈ Icc 0 T,
    (∀ t ∈ Icc 0 s, B t ω ∈ D) ∧ ∀ l, Route D o (B s ω) l → r ≤ l}

noncomputable def peak (d : ℕ) (h : ℝ) := (2 * Real.pi * h) ^ (-(d : ℝ) / 2)

noncomputable def heat (h : ℝ) (x y : E d) :=
  peak d h * Real.exp (-(dist x y)^2 / (2*h))

abbrev past (B : ℝ → X → E d) (a : ℝ) : MeasurableSpace X :=
  ⨆ t ∈ Icc 0 a, MeasurableSpace.comap (B t) inferInstance

def Brownian (μ : Measure X) (o : E d) (B : ℝ → X → E d) : Prop :=
  (∀ᵐ ω ∂μ, B 0 ω = o ∧ ContinuousOn (fun t => B t ω) (Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → Measurable (B t)) ∧
  ∀ a h : ℝ, 0 ≤ a → 0 < h →
    ∀ H : X → ℝ≥0∞, Measurable[past B a] H →
    ∀ G : E d → E d → ℝ≥0∞, Measurable (Function.uncurry G) →
    (∫⁻ ω, H ω * G (B a ω) (B (a+h) ω) ∂μ) =
      ∫⁻ ω, H ω * ∫⁻ y, ENNReal.ofReal (heat h (B a ω) y) * G (B a ω) y ∂volume ∂μ

theorem main : ∀ (d : ℕ), 0 < d →
    ∀ (D : Set (E d)), IsOpen D → ∀ o ∈ D,
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (B : ℝ → X → E d), Brownian μ o B →
    ∀ T R : ℝ, 0 < T → 0 < R →
    μ.real (crossing D o B T R) ≤
      (Real.exp 16 + 4 * (2 + 2 * (2 : ℝ)^d)) * Real.exp (-R^2 / (512 * d * T)) := by
  sorry

end OMA.S_mo_458947
