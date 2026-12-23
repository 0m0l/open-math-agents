import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (350:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (475:ℝ) →
  ∀ φ ∈ Icc ((10:ℝ)*(Real.pi/256)) ((21:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[1316,1264,1199,1154,1091,1032,998,950,890,858,917,1008,1125,1232,1321,1439,1524,1605,1675,1702,1709,1708,1673,1618,1580,1560,1540,1518,1478,1456,1410,1350] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 128 192, mass i ∧
  ∀ (i : ℕ), 128 ≤ i → i < 192 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (350:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (475:ℝ) →
  ∀ φ ∈ Icc ((10:ℝ)*(Real.pi/256)) ((21:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[2858,2791,2742,2696,2632,2602,2557,2524,2529,2500,2486,2465,2448,2431,2411,2411,2377,2377,2334,2320,2285,2255,2294,2525,2675,2799,2883,2929,2952,2955,2924,2891] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 192 256, mass i ∧
  ∀ (i : ℕ), 192 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    have numeric : ∀ q : Fin 32, ((#[4174,4055,3941,3850,3723,3634,3555,3474,3419,3358,3403,3473,3573,3663,3732,3850,3901,3982,4009,4022,3994,3963,3967,4143,4255,4359,4423,4447,4430,4411,4334,4241] : Array ℕ)[q.val]?.getD 0) ≤ ((#[1316,1264,1199,1154,1091,1032,998,950,890,858,917,1008,1125,1232,1321,1439,1524,1605,1675,1702,1709,1708,1673,1618,1580,1560,1540,1518,1478,1456,1410,1350] : Array ℕ)[q.val]?.getD 0) + ((#[2858,2791,2742,2696,2632,2602,2557,2524,2529,2500,2486,2465,2448,2431,2411,2411,2377,2377,2334,2320,2285,2255,2294,2525,2675,2799,2883,2929,2952,2955,2924,2891] : Array ℕ)[q.val]?.getD 0) := by decide +kernel
    rw [← Finset.sum_Ico_consecutive mass (by decide : 128≤192) (by decide : 192≤256),eqL,eqR]
    exact (numeric k).trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 192
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
