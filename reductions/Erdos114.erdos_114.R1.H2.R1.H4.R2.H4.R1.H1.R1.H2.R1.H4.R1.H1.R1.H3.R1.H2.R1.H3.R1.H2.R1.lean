import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Set Metric
open scoped ENNReal
def H1 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    D (fun θ h => N ((B (Complex.I*(τ:ℂ)))) Jr θ h - N (B 0) Jr θ h) = (∫ r in Ioi (3:ℝ), S (B (Complex.I*(τ:ℂ))) r) - (∫ r in Ioi (3:ℝ), S (B 0) r)

def H2 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/3390 →
    (∀ β ∈ Metric.ball (0:ℂ) 1, (B β).Monic ∧ (B β).natDegree = 9 ∧ (B β).coeff (9-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (B t).coeff j)
      (((B β)^2 % (B β).derivative).coeff j) β) →
    (∀ x : ℂ, (B 0).derivative.IsRoot x → ((B 0).eval x).im = 0 ∧ |((B 0).eval x).re| ≤ 1) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum +
      ((Q - C (-r:ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum -
      2*r^((9:ℝ)⁻¹-1)
    (∫ r in Ioi (3:ℝ), S (B (Complex.I*(τ:ℂ))) r) - (∫ r in Ioi (3:ℝ), S (B 0) r) ≤ (83/1000:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 τ B hτ ht hF hder hcv
  have he := h1 τ B hτ ht hF hder hcv
  have hb := h2 τ B hτ ht hF hder hcv
  dsimp only at he hb ⊢
  rw [he]
  exact hb
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
