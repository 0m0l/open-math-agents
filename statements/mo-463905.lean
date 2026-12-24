import Mathlib

/-!
# Slow points of diffusion processes

Source: https://mathoverflow.net/questions/463905
Credit: @romechenko

The SDE is written using the convergence in probability of the left-endpoint
sums on dyadic partitions of [0,t]. The right-hand limit defining a slow
point is pathwise. The almost-sure conclusion is simultaneous in all times.
-/

namespace OMA.S_mo_463905

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsBrownianInFiltration {Ω : Type*} [m : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Filtration NNReal m) (W : NNReal → Ω → State d) : Prop :=
  Adapted F W ∧
  (∀ i : Fin d, IsBrownianReal (fun t ω => W t ω i) P) ∧
  iIndepFun (fun (i : Fin d) (ω : Ω) (t : NNReal) => W t ω i) P ∧
  ∀ s t : NNReal, s < t →
    Indep (F s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) (borel (State d))) P

noncomputable def gridTime (t : NNReal) (N j : ℕ) : NNReal :=
  t * (j : NNReal) / (N : NNReal)

noncomputable def sdeSum {Ω : Type*} {d : ℕ}
    (μ : State d → State d) (σ : State d → State d →L[ℝ] State d)
    (X W : NNReal → Ω → State d) (t : NNReal) (n : ℕ) (ω : Ω) : State d :=
  let N := 2 ^ n
  ∑ j ∈ Finset.range N,
    (let s := gridTime t N j
     let s' := gridTime t N (j + 1)
     ((t : ℝ) / (N : ℝ)) • μ (X s ω) + σ (X s ω) (W s' ω - W s ω))

def IsSlowPoint {d : ℕ} (x : NNReal → State d) (t : NNReal) : Prop :=
  Tendsto (fun s : NNReal => ‖x s - x t‖ / Real.sqrt ((s : ℝ) - (t : ℝ)))
    (𝓝[>] t) (𝓝 0)

/-- Are the right-hand slow points exactly the times of zero diffusion
coefficient, almost surely? -/
theorem main :
    ∀ (Ω : Type*) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal m) (d : ℕ) (W X : NNReal → Ω → State d)
      (μ : State d → State d) (σ : State d → State d →L[ℝ] State d)
      (Lμ Lσ : NNReal),
      IsBrownianInFiltration P F W → Adapted F X →
      (∀ᵐ ω ∂P, Continuous fun t => X t ω) →
      LipschitzWith Lμ μ → LipschitzWith Lσ σ →
      (∀ t : NNReal, TendstoInMeasure P (fun n ω => sdeSum μ σ X W t n ω)
        atTop (fun ω => X t ω - X 0 ω)) →
      ∀ᵐ ω ∂P, ∀ t : NNReal, IsSlowPoint (fun s => X s ω) t ↔ σ (X t ω) = 0 := by
  sorry

end OMA.S_mo_463905
