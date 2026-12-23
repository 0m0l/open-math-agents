import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ‖F.coeff 4‖=3/4 → ‖F.coeff 3‖≤1073/1000 →
    ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/512)) ((28:ℝ)*(Real.pi/512)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ (i : ℕ), 0 ≤ i → i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ‖F.coeff 4‖=3/4 → ‖F.coeff 3‖≤1073/1000 →
    ∀ φ ∈ Icc ((28:ℝ)*(Real.pi/512)) ((50:ℝ)*(Real.pi/512)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ (i : ℕ), 0 ≤ i → i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ‖F.coeff 4‖=3/4 → ‖F.coeff 3‖≤1073/1000 →
    ∀ φ ∈ Icc ((50:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ (i : ℕ), 0 ≤ i → i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ‖F.coeff 4‖=3/4 → ‖F.coeff 3‖≤1073/1000 →
    ∀ φ ∈ Icc ((64:ℝ)*(Real.pi/512)) ((86:ℝ)*(Real.pi/512)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ (i : ℕ), 0 ≤ i → i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 F hF hd hc c4 c3 φ hφ phase
  by_cases cut1 : φ ≤ ((28:ℝ)*(Real.pi/512))
  · have hh := h1 F hF hd hc c4 c3 φ ⟨(by simpa using hφ.1),cut1⟩ phase
    obtain ⟨mass,hmass,hr⟩ := hh
    exact ⟨mass,hmass,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
  by_cases cut2 : φ ≤ ((50:ℝ)*(Real.pi/512))
  · have hh := h2 F hF hd hc c4 c3 φ ⟨(lt_of_not_ge cut1).le,cut2⟩ phase
    obtain ⟨mass,hmass,hr⟩ := hh
    exact ⟨mass,hmass,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
  by_cases cut3 : φ ≤ ((64:ℝ)*(Real.pi/512))
  · have hh := h3 F hF hd hc c4 c3 φ ⟨(lt_of_not_ge cut2).le,cut3⟩ phase
    obtain ⟨mass,hmass,hr⟩ := hh
    exact ⟨mass,hmass,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
  have hh := h4 F hF hd hc c4 c3 φ ⟨(lt_of_not_ge cut3).le,hφ.2⟩ phase
  obtain ⟨mass,hmass,hr⟩ := hh
  exact ⟨mass,hmass,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
