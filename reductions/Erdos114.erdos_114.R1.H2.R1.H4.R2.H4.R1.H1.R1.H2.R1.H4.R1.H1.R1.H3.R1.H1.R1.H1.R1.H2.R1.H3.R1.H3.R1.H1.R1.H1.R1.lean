import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 15 → F.coeff (15-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(15:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^15)) (R^15)))).toReal) ≤ 2047/2500 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((15-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (2047/2500:ℝ)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 15 → F.coeff (15-1) = 0 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 605588352667793/100000000000000, 116907865181917/50000000000000, 29532462014889/25000000000000, 2723792866291/4000000000000, 1058667997449/2500000000000, 3446499969721/12500000000000, 18435187304673/100000000000000]
      let gain : Array ℚ := #[0, 0, 1, 1, 1, 1, 1, 1, 1]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∀ ψ : ℝ, (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((15-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (2047/2500:ℝ) →
      ∀ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal (((2047/2500:ℝ)+(sample[k]?.getD 0:ℚ)*R)/(gain[k]?.getD 0:ℚ))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro hcomp hcont F hF hd hc w u hu hl k hk hkn
  dsimp only
  intro ξ hξ R hR hM
  exact hcont F hF hd hc k hk hkn u.arg (hcomp F hF hd hc w u hu hl k hk hkn) ξ hξ R hR hM
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
