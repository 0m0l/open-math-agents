import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 12 → F.coeff (12-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(12:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^12)) (R^12)))).toReal) ≤ 43/50 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 7 →
      let sample : Array ℚ := #[0, 0, 77905672144937/20000000000000, 147336590181147/100000000000000, 36353574926109/50000000000000, 2547306245041/6250000000000, 24489300576637/100000000000000, 15250895800219/100000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
        ENNReal.ofReal ((913/500:ℝ)*A) ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (43/50:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 12 → F.coeff (12-1) = 0 →
    (∀ k : ℕ, 2 ≤ k → k ≤ 7 →
      let sample : Array ℚ := #[0, 0, 77905672144937/20000000000000, 147336590181147/100000000000000, 36353574926109/50000000000000, 2547306245041/6250000000000, 24489300576637/100000000000000, 15250895800219/100000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
        ENNReal.ofReal ((913/500:ℝ)*A) ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (43/50:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖) →
    let caps : Array ℕ := #[0, 0, 9318119478820, 243696076230, 150557233746, 751501221508, 4346101979232, 10886187405563, 23608461012048, 44565251946389, 69381081175770, 0]
    ∀ j, 2 ≤ j → j < 12 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro hE hA F hF hd hc w u hu hl
  exact hA F hF hd hc (hE F hF hd hc w u hu hl)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
