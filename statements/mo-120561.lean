import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Gaussian conditional laws with common covariance (MathOverflow 120561)
https://mathoverflow.net/questions/120561
Credit: @ruben-deev
The joint-law disintegration identity is tested on all Borel subsets of the
observation/state product. The optional predicate on the whole kernel permits
both weak continuity and the measurable-only question. The theorem is for
arbitrary real Banach spaces, using separable closed supports of Radon laws.
-/
open MeasureTheory ProbabilityTheory Set
namespace OMA.S_mo_120561

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

noncomputable def shift (γ : Measure E) (a : E) : Measure E :=
  γ.map (fun z => z + a)

def Disintegrates (μ : Measure E) (φ : E →L[ℝ] F) (κ : F → Measure E) : Prop :=
  ∀ (B : Set (F × E)), MeasurableSet B →
    μ.map (fun x => (φ x, x)) B = ∫⁻ y, κ y (Prod.mk y ⁻¹' B) ∂(μ.map φ)

def Classification : Prop :=
  ∀ (μ γ : Measure E) [IsProbabilityMeasure μ] [IsGaussian γ]
    (φ : E →L[ℝ] F) (m : F → E), Measurable m →
    (∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0) →
    ∀ R : (F → Measure E) → Prop,
    (∃ κ : F → Measure E, R κ ∧ Disintegrates μ φ κ ∧
      ∀ y, IsGaussian (κ y) ∧ ∀ L : StrongDual ℝ E,
        (∫ x, L x ∂(κ y)) = L (m y) ∧ Var[L; κ y] = Var[L; γ]) ↔
    (μ.map (fun x => (φ x, x - m (φ x))) = (μ.map φ).prod γ ∧
      R (fun y => shift γ (m y)))

noncomputable def shiftProba (γ : Measure E) [IsGaussian γ] (a : E) : ProbabilityMeasure E :=
  ⟨shift γ a, by unfold shift; infer_instance⟩

def ContinuityCriterion : Prop :=
  ∀ (γ : Measure E) [IsGaussian γ], (∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0) →
    ∀ m : F → E, Continuous (fun y => shiftProba γ (m y)) ↔ Continuous m

def StepObstruction : Prop :=
  (¬ ∃ g : ℝ → ℝ, Continuous g ∧ g =ᵐ[gaussianReal 0 1] fun y => if y < 0 then 0 else 1) ∧
  ∀ (γ : Measure ℝ) [IsGaussian γ], (∀ L : StrongDual ℝ ℝ, (∫ z, L z ∂γ) = 0) →
    ¬ ∃ κ : ℝ → ProbabilityMeasure ℝ, Continuous κ ∧ κ =ᵐ[gaussianReal 0 1]
      fun y => if y < 0 then shiftProba γ 0 else shiftProba γ 1

/-- An arbitrary Radon law is exactly the pushforward of a probability on a closed
separable subspace on which the classification and the weak-continuity test hold. -/
def RadonClassification : Prop :=
  ∀ (μ : Measure E) [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop],
    ∃ S : Submodule ℝ E, IsClosed (S : Set E) ∧ TopologicalSpace.IsSeparable (S : Set E) ∧
      ∃ σ : Measure S, IsProbabilityMeasure σ ∧ σ.map (fun z : S => (z : E)) = μ ∧
        Classification (E := S) (F := F) ∧ ContinuityCriterion (E := S) (F := F)

theorem main : RadonClassification (E := E) (F := F) ∧
    (∀ [SecondCountableTopology E], Classification (E := E) (F := F) ∧
      ContinuityCriterion (E := E) (F := F)) ∧ StepObstruction := by
  sorry

end OMA.S_mo_120561
