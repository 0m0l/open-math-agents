import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (F : ℂ → ℂ[X]),
    (∀ β ∈ Metric.ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ (j : ℕ) (β : ℂ), β ∈ Metric.ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ x : ℂ, (F 0).derivative.IsRoot x → ‖(F 0).eval x‖ ≤ 1) →
    ∀ β ∈ Metric.ball (0:ℂ) 1, ∀ x : ℂ, (F β).derivative.IsRoot x →
      ∃ y : ℂ, (F 0).derivative.IsRoot y ∧
        (F β).eval x = (F 0).eval y / (1 - β * (F 0).eval y)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Fβ : ℂ → ℂ[X],
    (∀ β ∈ Metric.ball (0:ℂ) 1, (Fβ β).Monic ∧ (Fβ β).natDegree = n) →
    (∀ j : ℕ, DifferentiableOn ℂ (fun β => (Fβ β).coeff j) (Metric.ball (0:ℂ) 1)) →
    (∀ β ∈ Metric.ball (0:ℂ) 1, ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
      ‖(Fβ β).eval x‖ ≤ 1 / (1 - ‖β‖)) →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ h : ℕ → ℂ → ℂ,
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), (Fβ β).Monic ∧ (Fβ β).natDegree = n) ∧
      (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ →
        Summable (fun j : ℕ =>
          ‖h (j + 2) β‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ → ∀ θ : ℝ,
        S (Fβ β) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) β *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn F hF hd hcv
  apply h2 n hn F (fun β hβ => ⟨(hF β hβ).1,(hF β hβ).2.1⟩)
    (fun j β hβ => (hd j β hβ).differentiableAt.differentiableWithinAt)
  intro β hβ x hx
  obtain ⟨y,hy,he⟩ := h1 n hn F hF hd hcv β hβ x hx
  have hnβ : ‖β‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hβ
  have hv := hcv y hy
  have hm : ‖β * (F 0).eval y‖ ≤ ‖β‖ := by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg β)
  have hden := norm_sub_norm_le (1:ℂ) (β * (F 0).eval y)
  rw [norm_one] at hden
  rw [he,norm_div]
  exact div_le_div₀ zero_le_one hv (by linarith) (by linarith)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
