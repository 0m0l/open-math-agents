import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ‖F.coeff 4‖=3/4 → ‖F.coeff 3‖≤1073/1000 →
    ∀ φ ∈ Icc ((78:ℝ)*(Real.pi/512)) ((86:ℝ)*(Real.pi/512)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ mass : ℕ → ℕ, 19933 ≤ ∑ i ∈ Finset.Ico 0 256, mass i ∧
    ∀ (i : ℕ), 0 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ‖F.coeff 4‖=3/4 → ‖F.coeff 3‖≤1073/1000 →
    ∀ φ ∈ Icc ((78:ℝ)*(Real.pi/512)) ((86:ℝ)*(Real.pi/512)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ mass : ℕ → ℕ, 10524 ≤ ∑ i ∈ Finset.Ico 256 512, mass i ∧
    ∀ (i : ℕ), 256 ≤ i → i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 F hF hd hc c4 c3 φ hφ phase
  obtain ⟨ml,hl,rl⟩ := h1 F hF hd hc c4 c3 φ hφ phase
  obtain ⟨mr,hr,rr⟩ := h2 F hF hd hc c4 c3 φ hφ phase
  let mass : ℕ → ℕ := fun i => if i < 256 then ml i else mr i
  refine ⟨mass,?_,?_⟩
  · have eqL : ∑ i ∈ Finset.Ico 0 256, mass i = ∑ i ∈ Finset.Ico 0 256, ml i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,(Finset.mem_Ico.mp hi).2]
    have eqR : ∑ i ∈ Finset.Ico 256 512, mass i = ∑ i ∈ Finset.Ico 256 512, mr i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,not_lt_of_ge (Finset.mem_Ico.mp hi).1]
    have num : 30457 ≤ 19933 + 10524 := by decide
    rw [← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_Ico_consecutive mass (by decide : 0≤256) (by decide : 256≤512),eqL,eqR]
    exact num.trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 256
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
