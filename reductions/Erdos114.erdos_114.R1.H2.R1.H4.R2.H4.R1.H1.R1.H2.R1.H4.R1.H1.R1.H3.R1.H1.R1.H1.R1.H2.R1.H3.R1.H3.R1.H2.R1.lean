import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0 < A → (∑ j, ξ j)=0 →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*A) → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A

def H2 : Prop :=
  ∀ (m : ℕ), (0 < m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0 < A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b < 1 → 0 ≤ s → 1 ≤((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*A) → (let η : Fin m → ℂ := fun j => ξ (i.succAbove j)+ξ i/(m:ℂ); (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-η j)‖) - ‖∑ j, (1/(z-η j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*(s*A)))

def H3 : Prop :=
  ∀ (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop),
    (∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0 < A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A) →
    (∀ (m : ℕ), (0 < m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0 < A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b < 1 → 0 ≤ s → 1 ≤((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A)) →
    ∀ F : ℂ[X], F.Monic → F.natDegree = 15 → F.coeff (15-1) = 0 →
    (∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 605588352667793/100000000000000, 116907865181917/50000000000000, 29532462014889/25000000000000, 2723792866291/4000000000000, 1058667997449/2500000000000, 3446499969721/12500000000000, 18435187304673/100000000000000]
      let gain : Array ℚ := #[0, 0, 1, 1, 1, 1, 1, 1, 1]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        E G.natDegree ξ A ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (2047/2500:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖) →
    let caps : Array ℕ := #[0, 0, 38676585113738, 28237134917, 3262280271, 4531098235, 19020140464, 163238947166, 1089655915372, 5657316904425, 18987660897182, 27260121133487, 36041658870649, 57724023697137, 0]
    ∀ j, 2 ≤ j → j < 15 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro hr hp ha F hF hd hc hE
  let E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop := fun m ξ A =>
    (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*A)
  exact ha E hr hp F hF hd hc hE
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
