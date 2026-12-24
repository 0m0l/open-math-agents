import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Set Metric
open scoped ENNReal
def H1 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ 3 ∧ (∫ r in Ioi (3:ℝ), S (B (Complex.I*(τ:ℂ))) r) - (∫ r in Ioi (3:ℝ), S (B 0) r) ≤ (4*(Real.sqrt E*(3:ℝ)^((9:ℝ)⁻¹)*(1/2)^2 /
          ((2-(9:ℝ)⁻¹)*Real.sqrt (1-(1/2:ℝ)^4))) +
      2*(2*E*(3/2:ℝ)^(4*(9:ℝ)⁻¹)*(3:ℝ)^(-3*(9:ℝ)⁻¹) /
          (3*(9:ℝ)⁻¹*(1-(1/2:ℝ)^4))))*τ/(1/3-τ)

def H2 : Prop := ∀ τ E : ℝ, 0 < τ → τ ≤ 1/3390 → 0 ≤ E → E ≤ 3 → (4*(Real.sqrt E*(3:ℝ)^((9:ℝ)⁻¹)*(1/2)^2 /
          ((2-(9:ℝ)⁻¹)*Real.sqrt (1-(1/2:ℝ)^4))) +
      2*(2*E*(3/2:ℝ)^(4*(9:ℝ)⁻¹)*(3:ℝ)^(-3*(9:ℝ)⁻¹) /
          (3*(9:ℝ)⁻¹*(1-(1/2:ℝ)^4))))*τ/(1/3-τ) ≤ (83/1000:ℝ)
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 τ B hτ ht hF hder hcv
  obtain ⟨E,hE0,hE,he⟩ := h1 τ B hτ ht hF hder hcv
  exact he.trans (h2 τ E hτ ht hE0 hE)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
