import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/790 →
    (∀ β ∈ Metric.ball (0:ℂ) (1/3), (B β).Monic ∧ (B β).natDegree = 8 ∧ (B β).coeff 7 = 0) →
    (∀ j : ℕ, DifferentiableOn ℂ (fun β => (B β).coeff j) (Metric.ball (0:ℂ) (1/3))) →
    (∀ β ∈ Metric.ball (0:ℂ) (1/3), ∀ x : ℂ, (B β).derivative.IsRoot x →
      ‖(B β).eval x‖ ≤ 3/2) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    D (fun θ h => N ((B (Complex.I*(τ:ℂ)))) Jr θ h - N (B 0) Jr θ h) ≤ (1/8:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 τ B hτ hs hB hd hcv
  have hc (x : ℂ) (hx : (B 0).derivative.IsRoot x) : ‖(B 0).eval x‖ ≤ 1 := by
    obtain ⟨hi,hr⟩ := hcv x hx
    have he : (B 0).eval x = (((B 0).eval x).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hsub : ball (0:ℂ) (1/3) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  apply h2 τ B hτ hs (fun β hβ => hB β (hsub hβ))
    (fun j β hβ => (hd j β (hsub hβ)).differentiableAt.differentiableWithinAt)
  intro β hβ x hx
  obtain ⟨y,hy,he⟩ := h1 8 (by norm_num) B hB hd hc β (hsub hβ) x hx
  have hnβ : ‖β‖ < 1/3 := by simpa only [mem_ball,dist_zero_right] using hβ
  have hv := hc y hy
  have hm : ‖β * (B 0).eval y‖ ≤ ‖β‖ := by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg β)
  have hden := norm_sub_norm_le (1:ℂ) (β * (B 0).eval y)
  rw [norm_one] at hden
  rw [he,norm_div]
  calc _ ≤ 1 / (2/3:ℝ) := div_le_div₀ zero_le_one hv (by norm_num) (by linarith)
    _ = _ := by norm_num

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
