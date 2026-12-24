import Mathlib

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace OMA.S_mo_322809
namespace FD
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Finite domain of the density formula in P₂. -/
def Domain (f : ℝ → ℝ) (Q P : Measure E) : Prop :=
  IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable (fun x => ‖x‖ ^ 2) P ∧
    Integrable (fun x => f (P.rnDeriv Q x).toReal) Q

noncomputable def divF (f : ℝ → ℝ) (Q P : Measure E) : ℝ :=
  ∫ x, f (P.rnDeriv Q x).toReal ∂Q

def Plan (P R : Measure E) (γ : Measure (E × E)) : Prop :=
  γ.map Prod.fst = P ∧ γ.map Prod.snd = R ∧
    Integrable (fun z => dist z.1 z.2 ^ 2) γ

noncomputable def cost (γ : Measure (E × E)) : ℝ :=
  ∫ z, dist z.1 z.2 ^ 2 ∂γ

def Optimal (P R : Measure E) (γ : Measure (E × E)) : Prop :=
  Plan P R γ ∧ ∀ η, Plan P R η → cost γ ≤ cost η

noncomputable def pairing (v : E → E) (γ : Measure (E × E)) : ℝ :=
  ∫ z, ⟪v z.1, z.2 - z.1⟫ ∂γ

/-- First-order expansion along optimal transports with an o(W₂) remainder. -/
def Gradient (f : ℝ → ℝ) (Q P : Measure E) (v : E → E) : Prop :=
  Measurable v ∧ Integrable (fun x => ‖v x‖ ^ 2) P ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ R, Domain f Q R → ∀ γ, Optimal P R γ → cost γ < δ ^ 2 →
      |divF f Q R - divF f Q P - pairing v γ| ≤ ε * Real.sqrt (cost γ)

/-- On every optimal plan the bound must hold for that very plan, of cost W₂².
For a nonoptimal plan we allow replacement by a strictly cheaper plan.
This is equivalent in a separable Hilbert space since an optimal coupling
exists for each pair in P₂ and can always serve as replacement. -/
def Smooth (f : ℝ → ℝ) (Q : Measure E) (μ : ℝ) : Prop :=
  ∀ P, Domain f Q P → ∃ v, Gradient f Q P v ∧
    ∀ R, Domain f Q R → ∀ γ, Plan P R γ →
      ∃ η, Plan P R η ∧ (η = γ ∨ cost η < cost γ) ∧
        divF f Q R ≤ divF f Q P + pairing v η + μ / 2 * cost η
end FD

/-- Sharp criterion for diffuse reference laws on separable real Hilbert spaces. -/
theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Q : Measure E) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    (hQ : Integrable (fun x => ‖x‖ ^ 2) Q)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ici 0) f) (μ : ℝ) (hμ : 0 ≤ μ),
    FD.Smooth f Q μ ↔ ∃ a b : ℝ, ∀ t : ℝ, 0 ≤ t → f t = a * t + b := by sorry

end OMA.S_mo_322809
