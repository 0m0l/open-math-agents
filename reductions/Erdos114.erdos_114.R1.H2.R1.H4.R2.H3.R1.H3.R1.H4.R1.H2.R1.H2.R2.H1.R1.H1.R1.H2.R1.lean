import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (0:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (350:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∃ mass : ℕ→ℕ, 7615 ≤ ∑ i ∈ Finset.range 256, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (350:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (575:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∃ mass : ℕ→ℕ, 7615 ≤ ∑ i ∈ Finset.range 256, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (575:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (675:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∃ mass : ℕ→ℕ, 7615 ≤ ∑ i ∈ Finset.range 256, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (675:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (750:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∃ mass : ℕ→ℕ, 7615 ≤ ∑ i ∈ Finset.range 256, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 F hF hd hc c3 c4 φ hφ phase
  have lo : (0:ℝ) ≤ 1000*‖F.coeff 4‖ := by positivity
  have hi : 1000*‖F.coeff 4‖ ≤ (750:ℝ) := by linarith
  have hφ' : φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)) := by simpa using hφ
  have gamma_exists : ∃ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) := by
    let z := F.coeff 3
    have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*Complex.I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
      have he : z*Complex.exp ((θ:ℂ)*Complex.I) =
          (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*Complex.I) := by
        conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
        rw [Complex.ofReal_add,add_mul,Complex.exp_add]
        ring
      rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
        Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
    by_cases hs : 0 ≤ z.arg
    · exact ⟨z.arg,⟨hs,Complex.arg_le_pi z⟩,eqn⟩
    · refine ⟨z.arg+Real.pi,⟨by linarith only [Complex.neg_pi_lt_arg z],by linarith⟩,?_⟩
      intro θ
      change |(z*Complex.exp ((θ:ℂ)*Complex.I)).im| = ‖z‖*|Real.sin (θ+(z.arg+Real.pi))|
      rw [eqn,←add_assoc θ,Real.sin_add_pi,abs_neg]
  obtain ⟨β,hβ,lower⟩ := gamma_exists
  by_cases cut1 : 1000*‖F.coeff 4‖ ≤ (350:ℝ)
  · have ans := h1 F hF hd hc c3 lo cut1 φ hφ' phase β hβ lower
    obtain ⟨mass,hm,hr⟩ := ans
    exact ⟨mass,hm,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
  by_cases cut2 : 1000*‖F.coeff 4‖ ≤ (575:ℝ)
  · have ans := h2 F hF hd hc c3 (lt_of_not_ge cut1).le cut2 φ hφ' phase β hβ lower
    obtain ⟨mass,hm,hr⟩ := ans
    exact ⟨mass,hm,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
  by_cases cut3 : 1000*‖F.coeff 4‖ ≤ (675:ℝ)
  · have ans := h3 F hF hd hc c3 (lt_of_not_ge cut2).le cut3 φ hφ' phase β hβ lower
    obtain ⟨mass,hm,hr⟩ := ans
    exact ⟨mass,hm,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩
  have ans := h4 F hF hd hc c3 (lt_of_not_ge cut3).le hi φ hφ' phase β hβ lower
  obtain ⟨mass,hm,hr⟩ := ans
  exact ⟨mass,hm,fun i hi θ ht => hr i (Nat.zero_le i) hi θ ht⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
