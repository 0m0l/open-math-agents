import Mathlib

/-!
# Differentiable dependence on the initial condition of an SDE

Source: https://mathoverflow.net/questions/362570

Fix a probability space with a complete, right-continuous filtration and a
Brownian motion adapted to it. Let the real drift and diffusion coefficients
be differentiable and globally Lipschitz. For each real initial value x, the
solution is a continuous adapted process, and its integral equation holds at
all nonnegative times almost surely. The question asks whether one null set
can be removed so that the spatial map of the given family is differentiable
at every nonnegative time.

Here E in the displayed hypothesis is read as ℝ, as in the spatial map in
the question. Continuity of a process refers to its time paths for each fixed
initial value. The null set in the equation may depend on the initial value.
For continuous adapted integrands, the Itô integral at time t is represented
by the limit in probability of left-endpoint sums on the dyadic grid of [0,t].
The integral process is taken in its continuous adapted version.

The theorem gives a negative answer on every Brownian probability space
specified in the question.
-/

namespace OMA.S_mo_362570

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- Brownian motion whose future increments are independent of the given past. -/
def IsFilteredBrownian {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianReal W P ∧ Adapted F W ∧
    ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P

/-- A left-endpoint sum with 2^n intervals on [0,t]. -/
noncomputable def itoSum {Ω : Type} (W H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let q := fun i : ℕ => t * (i : ℝ≥0) / (2 : ℝ≥0) ^ n
  ∑ i ∈ Finset.range (2 ^ n), H (q i) ω * (W (q (i + 1)) ω - W (q i) ω)

/-- For each initial value, the equation holds almost surely as an identity in time. -/
def Solves {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) (b σ : ℝ → ℝ)
    (X : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ x : ℝ, Adapted F (X x) ∧ (∀ᵐ ω ∂P, Continuous (fun t => X x t ω)) ∧
    ∃ I : ℝ≥0 → Ω → ℝ, Adapted F I ∧ (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧
      (∀ t, TendstoInMeasure P
        (fun n => itoSum W (fun s ω => σ (X x s ω)) t n) atTop (I t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X x t ω = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X x (Real.toNNReal s) ω)) + I t ω

theorem main :
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ),
      (∀ N : Set Ω, P N = 0 → MeasurableSet[F 0] N) →
      F.IsRightContinuous → IsFilteredBrownian P F W →
      ¬ (∀ (b σ : ℝ → ℝ) (X : ℝ → ℝ≥0 → Ω → ℝ),
        Differentiable ℝ b → Differentiable ℝ σ →
        (∃ K : ℝ≥0, LipschitzWith K b) → (∃ K : ℝ≥0, LipschitzWith K σ) →
        Solves P F W b σ X →
        ∃ N : Set Ω, P N = 0 ∧ ∀ ω ∉ N, ∀ t : ℝ≥0,
          Differentiable ℝ (fun x => X x t ω)) := by
  sorry

end OMA.S_mo_362570
