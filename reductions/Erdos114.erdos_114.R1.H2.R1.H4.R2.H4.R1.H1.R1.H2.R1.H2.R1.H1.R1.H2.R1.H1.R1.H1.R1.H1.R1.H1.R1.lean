import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 10 → F.coeff (10-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(10:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^10)) (R^10)))).toReal) ≤ 841/1000 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((10-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (841/1000:ℝ)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 10 → F.coeff (10-1) = 0 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
      let sample : Array ℚ := #[0, 0, 617/250, 237/250, 463/1000, 63/250]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∀ ψ : ℝ, (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((10-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (841/1000:ℝ) →
      ∀ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal (((841/1000:ℝ)+(sample[k]?.getD 0:ℚ)*R)/(gain[k]?.getD 0:ℚ))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hcomp hcont F hF hd hc w u hu hl k hk hkn
  dsimp only
  intro ξ hξ R hR hM
  exact hcont F hF hd hc k hk hkn u.arg (hcomp F hF hd hc w u hu hl k hk hkn) ξ hξ R hR hM
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
