import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (675:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (750:ℝ) →
  ∀ φ ∈ Icc ((32:ℝ)*(Real.pi/256)) ((37:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[710,698,679,675,678,700,721,734,741,748,754,755,749,743,735,740,774,798,833,849,866,886,880,831,805,811,822,825,808,779,744,721] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 128 192, mass i ∧
  ∀ (i : ℕ), 128 ≤ i → i < 192 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (675:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (750:ℝ) →
  ∀ φ ∈ Icc ((32:ℝ)*(Real.pi/256)) ((37:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[2950,3008,3110,3155,3111,3074,3017,2926,2870,2831,2764,2732,2676,2607,2569,2521,2486,2447,2426,2395,2374,2360,2335,2334,2335,2500,2634,2705,2747,2794,2834,2895] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 192 256, mass i ∧
  ∀ (i : ℕ), 192 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  obtain ⟨ml,hl,rl⟩ := h1 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  obtain ⟨mr,hr,rr⟩ := h2 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  let mass : ℕ → ℕ := fun i => if i < 192 then ml i else mr i
  refine ⟨mass,?_,?_⟩
  · have eqL : ∑ i ∈ Finset.Ico 128 192, mass i = ∑ i ∈ Finset.Ico 128 192, ml i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,(Finset.mem_Ico.mp hi).2]
    have eqR : ∑ i ∈ Finset.Ico 192 256, mass i = ∑ i ∈ Finset.Ico 192 256, mr i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,not_lt_of_ge (Finset.mem_Ico.mp hi).1]
    have numeric : ∀ q : Fin 32, ((#[3660,3706,3789,3830,3789,3774,3738,3660,3611,3579,3518,3487,3425,3350,3304,3261,3260,3245,3259,3244,3240,3246,3215,3165,3140,3311,3456,3530,3555,3573,3578,3616] : Array ℕ)[q.val]?.getD 0) ≤ ((#[710,698,679,675,678,700,721,734,741,748,754,755,749,743,735,740,774,798,833,849,866,886,880,831,805,811,822,825,808,779,744,721] : Array ℕ)[q.val]?.getD 0) + ((#[2950,3008,3110,3155,3111,3074,3017,2926,2870,2831,2764,2732,2676,2607,2569,2521,2486,2447,2426,2395,2374,2360,2335,2334,2335,2500,2634,2705,2747,2794,2834,2895] : Array ℕ)[q.val]?.getD 0) := by decide +kernel
    rw [← Finset.sum_Ico_consecutive mass (by decide : 128≤192) (by decide : 192≤256),eqL,eqR]
    exact (numeric k).trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 192
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
