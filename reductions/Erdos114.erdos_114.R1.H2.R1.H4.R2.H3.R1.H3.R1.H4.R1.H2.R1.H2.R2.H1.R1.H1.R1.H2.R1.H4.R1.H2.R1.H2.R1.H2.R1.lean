import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (675:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (750:ℝ) →
  ∀ φ ∈ Icc ((21:ℝ)*(Real.pi/256)) ((26:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[870,841,822,810,786,772,773,781,792,796,802,803,795,791,784,767,789,839,886,925,967,1014,1039,1043,1049,1076,1092,1048,1010,978,941,899] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 128 192, mass i ∧
  ∀ (i : ℕ), 128 ≤ i → i < 192 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (675:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (750:ℝ) →
  ∀ φ ∈ Icc ((21:ℝ)*(Real.pi/256)) ((26:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[3212,3261,3363,3373,3329,3260,3186,3070,3041,2987,2920,2879,2829,2748,2720,2680,2642,2603,2571,2540,2505,2484,2482,2581,2721,2834,2922,2979,3018,3065,3125,3175] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 192 256, mass i ∧
  ∀ (i : ℕ), 192 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
    have numeric : ∀ q : Fin 32, ((#[4082,4102,4185,4183,4115,4032,3959,3851,3833,3783,3722,3682,3624,3539,3504,3447,3431,3442,3457,3465,3472,3498,3521,3624,3770,3910,4014,4027,4028,4043,4066,4074] : Array ℕ)[q.val]?.getD 0) ≤ ((#[870,841,822,810,786,772,773,781,792,796,802,803,795,791,784,767,789,839,886,925,967,1014,1039,1043,1049,1076,1092,1048,1010,978,941,899] : Array ℕ)[q.val]?.getD 0) + ((#[3212,3261,3363,3373,3329,3260,3186,3070,3041,2987,2920,2879,2829,2748,2720,2680,2642,2603,2571,2540,2505,2484,2482,2581,2721,2834,2922,2979,3018,3065,3125,3175] : Array ℕ)[q.val]?.getD 0) := by decide +kernel
    rw [← Finset.sum_Ico_consecutive mass (by decide : 128≤192) (by decide : 192≤256),eqL,eqR]
    exact (numeric k).trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 192
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
