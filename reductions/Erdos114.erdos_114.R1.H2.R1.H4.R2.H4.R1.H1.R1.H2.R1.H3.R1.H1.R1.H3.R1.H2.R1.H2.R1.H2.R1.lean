import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Set
def H1 : Prop :=
  ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ 1/790 →
    F.Monic → F.natDegree = 8 → F.coeff (8 - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = 8 ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ r in Set.Icc (-3 : ℝ) 3, S (P 1) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S F (r : ℂ)) - ((∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S (X^8) (r : ℂ))) ≤ ((τ*3/Real.sqrt (1-(τ*3)^2)) + (τ*3/Real.sqrt (1-(τ*3)^2))^2) * ((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) * (3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ))) + (1+(1/8:ℝ))*τ^2*(3:ℝ)^(2+(1/8:ℝ))/(2+(1/8:ℝ))
def H2 : Prop := ∀ τ : ℝ, 0 < τ → τ ≤ 1/790 → ((τ*3/Real.sqrt (1-(τ*3)^2)) + (τ*3/Real.sqrt (1-(τ*3)^2))^2) * ((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) * (3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ))) + (1+(1/8:ℝ))*τ^2*(3:ℝ)^(2+(1/8:ℝ))/(2+(1/8:ℝ)) ≤ 1/8
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  exact (h1 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow).trans (h2 τ hτ hτ0)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
