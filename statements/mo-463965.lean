import Mathlib

/-!
Source: https://mathoverflow.net/questions/463965
Credit: @kent234535

Scope: pathwise nonuniqueness in the second question, for measurable state
feedback. Use the globally Lipschitz coefficients f = 2, g = 0 and h = 1,
and the Lévy measure given by the unit atom at 1/2. Take a rate-one Poisson
counting measure on the time axis and mark every point by 1/2. Its time
projection is locally finite, and its counts are adapted to the natural
filtration jointly with an independent Brownian motion. The Brownian
integral is zero because g = 0.

The result is pathwise and uses only these sample-path conditions on the
Poisson random measure. The finite-activity compensated integral is the
difference of the integrals against the counting measure and its intensity.
For the feedback U(x) = 1 if x > 0 and U(x) = 0 otherwise, the zero path and
the path t + N((0,t] × ℝ) both start at zero. They differ at time 1 on
every sample path.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_463965

noncomputable section

def mark (s : ℝ) : ℝ × ℝ := (s, (1 / 2 : ℝ))

def jumpWindow (t : ℝ) : Set (ℝ × ℝ) := Ioc 0 t ×ˢ {z : ℝ | z ≠ 0 ∧ |z| < 1}

def count (μ : Measure ℝ) (t : ℝ) : ℝ := (μ (Ioc 0 t)).toReal

def switch (x : ℝ) : ℝ := if x > 0 then 1 else 0

def feedback {Ω : Type*} (X : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  switch (Function.leftLim (fun t => X t ω) s)

/-- The intensity measure for the single-mark unit-rate Poisson driver. -/
def intensity : Measure (ℝ × ℝ) := volume.prod (Measure.dirac (1 / 2 : ℝ))

/-- The finite-activity compensated integral in the original time and mark space. -/
def jumpIntegral (N : Measure (ℝ × ℝ)) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ p in jumpWindow t, q p.1 ∂N) -
  (∫ p in jumpWindow t, q p.1 ∂intensity)

/-- Local integrability for the drift and both terms of the compensated integral. -/
def IntegrandsIntegrable (N : Measure (ℝ × ℝ)) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  IntegrableOn (fun s => 2 * q s) (Ioc 0 t) ∧
  IntegrableOn (fun p : ℝ × ℝ => q p.1) (jumpWindow t) N ∧
  IntegrableOn (fun p : ℝ × ℝ => q p.1) (jumpWindow t) intensity

def Cadlag {Ω : Type*} (X : ℝ → Ω → ℝ) : Prop :=
  ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t ∧
    Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 (Function.leftLim (fun s => X s ω) t))

def Solution {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
    (N : Ω → Measure (ℝ × ℝ)) (X : ℝ → Ω → ℝ) : Prop :=
  (∀ ω, X 0 ω = 0) ∧ Cadlag X ∧ Adapted F (fun t ω => X t.val ω) ∧
    IsStronglyPredictable F (fun t ω => feedback X t.val ω) ∧
    ∀ t ≥ 0, ∀ ω,
      IntegrandsIntegrable (N ω) (fun s => feedback X s ω) t ∧
      X t ω = (∫ s in Ioc 0 t, 2 * feedback X s ω) +
        jumpIntegral (N ω) (fun s => feedback X s ω) t

theorem main :
    Measurable switch ∧ (∀ x, switch x = 0 ∨ switch x = 1) ∧
    ∀ (Ω : Type*) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m)
      (N : Ω → Measure (ℝ × ℝ)),
      (∀ ω, ∀ᵐ p ∂(N ω), p.2 = 1 / 2) →
      (∀ ω, IsLocallyFiniteMeasure (Measure.map Prod.fst (N ω))) →
      Adapted F (fun t ω => ((N ω) (Ioc 0 t.val ×ˢ univ)).toReal) →
      ∃ X Y : ℝ → Ω → ℝ, Solution F N X ∧ Solution F N Y ∧
        (∀ ω, X 1 ω < Y 1 ω) ∧ ¬ (∀ᵐ ω ∂P, X 1 ω = Y 1 ω) := by
  sorry

end

end OMA.S_mo_463965
