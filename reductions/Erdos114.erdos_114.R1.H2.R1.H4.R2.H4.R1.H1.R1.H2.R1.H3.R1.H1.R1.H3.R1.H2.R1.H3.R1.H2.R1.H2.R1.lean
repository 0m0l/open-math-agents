import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (F G : ℂ[X]), F.Monic → F.natDegree = 8 → F.coeff 7 = 0 →
    G.Monic → G.natDegree = 8 → G.coeff 7 = 0 →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r : ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    D (fun θ h => N (G) Jr θ h - N F Jr θ h) =
      ∫ r in Set.Ioi (3 : ℝ), ((S G r - S F r) + (S G (-r) - S F (-r)))

def H2 : Prop :=
  ∀ (τ : ℝ) (B : ℂ → ℂ[X]), 0 < τ → τ ≤ 1/790 →
    (∀ β ∈ Metric.ball (0:ℂ) (1/3), (B β).Monic ∧ (B β).natDegree = 8 ∧ (B β).coeff 7 = 0) →
    (∀ j : ℕ, DifferentiableOn ℂ (fun β => (B β).coeff j) (Metric.ball (0:ℂ) (1/3))) →
    (∀ β ∈ Metric.ball (0:ℂ) (1/3), ∀ x : ℂ, (B β).derivative.IsRoot x →
      ‖(B β).eval x‖ ≤ 3/2) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r : ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫ r in Set.Ioi (3 : ℝ), ((S (B (Complex.I*(τ:ℂ))) r - S (B 0) r) + (S (B (Complex.I*(τ:ℂ))) (-r) - S (B 0) (-r))) ≤ (1/8:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 τ B hτ hs hB ha hcv
  have h0 : (0:ℂ) ∈ ball 0 (1/3) := mem_ball_self (by norm_num)
  have hβ : Complex.I*(τ:ℂ) ∈ ball 0 (1/3) := by
    simp only [mem_ball,dist_zero_right,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    linarith
  have he := h1 (B 0) (B (Complex.I*(τ:ℂ))) (hB _ h0).1 (hB _ h0).2.1 (hB _ h0).2.2
    (hB _ hβ).1 (hB _ hβ).2.1 (hB _ hβ).2.2
  dsimp only at he ⊢
  rw [he]
  exact h2 τ B hτ hs hB ha hcv

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
