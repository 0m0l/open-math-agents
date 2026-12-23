import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Convert the universal real inverse-speed bound to the required nonnegative integral. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Set

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      S Q (Complex.exp (Complex.I * (θ : ℂ)))) ≤ 2 * (n : ℝ) + 2 * Real.pi

def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (S Q (Complex.exp (Complex.I * (θ : ℂ))))) = ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      S Q (Complex.exp (Complex.I * (θ : ℂ))))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hn15 Q hQ hd
  have hh := h1 n hn hn15 Q hQ hd
  have he := h2 n hn hn15 Q hQ hd
  dsimp only at hh he ⊢
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_gt_three
  have hmul := mul_nonneg (show 0 ≤ (n:ℝ)-10 by linarith) (show 0 ≤ Real.pi-3 by linarith)
  nlinarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
