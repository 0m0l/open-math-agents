import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-stage estimation of a de Finetti mixing law

Source: https://mathoverflow.net/questions/245482
Credit: Asterix (original question), @davidNbreslauer (formalization).

There are n independent rows with n conditionally iid observations per row.
The first-stage estimator may be any measurable consistent choice of a row
maximum likelihood estimator. The empirical measure of the fitted parameters
maximizes the second-stage nonparametric likelihood of their observed point
masses. For every bounded continuous test normalized into the unit interval,
it estimates the mixing law with an exponentially decreasing deviation bound.
Neither the parameter space nor the mixing law requires compact support.
Distinct point masses in a two-parameter model with identical response laws
show why arbitrary latent labels cannot always be recovered from observations.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ProbabilityTheory
namespace OMA.S_mo_245482
noncomputable section

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

/-- Each row has its own latent parameter and independently sampled observations. -/
def panel (P : Measure H) {n : ℕ} (K : Kernel H (Fin n → X)) :
    Measure (Fin n → H × (Fin n → X)) := Measure.pi (fun _ => P ⊗ₘ K)

/-- The empirical distribution of the row estimates evaluated against f. -/
def fittedMean {n : ℕ} (T : (Fin n → X) → H) (f : H → ℝ)
    (z : Fin n → H × (Fin n → X)) : ℝ := (∑ i, f (T (z i).2)) / n

/-- The mass assigned to one observation value by the empirical measure. -/
def empiricalMass {H : Type*} [DecidableEq H] {n : ℕ} (x : Fin n → H) (h : H) : ℝ :=
  ((Finset.univ.filter (fun i => x i = h)).card : ℝ)/n


end
end OMA.S_mo_245482

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ProbabilityTheory
namespace OMA.S_mo_245482
noncomputable section

theorem main : ∀ {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
    [MetricSpace H] [BorelSpace H] [SecondCountableTopology H] [DecidableEq H]
    (P : Measure H) [IsProbabilityMeasure P] (g : Kernel H X) [IsMarkovKernel g]
    (K : ∀ n, Kernel H (Fin n → X)) [∀ n, IsMarkovKernel (K n)]
    (hK : ∀ n h, K n h = Measure.pi (fun _ : Fin n => g h))
    (T : ∀ n, (Fin n → X) → H) (hT : ∀ n, Measurable (T n))
    (hc : ∀ᵐ h ∂P, ∀ d : ℝ, 0<d → Tendsto
      (fun n => (Measure.pi (fun _ : Fin n => g h)).real {y | d ≤ dist (T n y) h}) atTop (𝓝 0)),
    (∀ (f : H → ℝ), Continuous f → (∀ h, f h ∈ Set.Icc 0 1) → ∀ e : ℝ, 0<e →
      ∀ᶠ n : ℕ in atTop, (panel P (K n)).real {z | e ≤ |fittedMean (T n) f z - ∫ h, f h ∂P|} ≤
        2 * Real.exp (-2*n*(e/2)^2)) ∧
    (∀ (n : ℕ), 0<n → ∀ (x : Fin n → H),
      (∑ h ∈ univ.image x, empiricalMass x h = 1) ∧
      ∀ (Q : Measure H) [IsProbabilityMeasure Q],
        (∏ i, Q.real {x i}) ≤ ∏ i, empiricalMass x (x i)) ∧
    ((Measure.dirac false : Measure Bool) ≠ Measure.dirac true ∧
      ∀ n : ℕ, let K₀ := Kernel.const Bool (Measure.pi (fun _ : Fin n => Measure.dirac false));
        (⇑K₀ ∘ₘ Measure.dirac false) = (⇑K₀ ∘ₘ Measure.dirac true)) := by
  sorry

end
end OMA.S_mo_245482
