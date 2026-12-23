import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (0:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (200:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[2607,2679,2769,2794,2794,2771,2707,2584,2472,2335,2242,2128,2075,2076,2084,2100,2109,2078,2028,2004,1967,1952,1955,1986,2008,2050,2097,2133,2214,2294,2413,2522] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 0 64, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 64 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (0:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (200:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[1794,1814,1810,1799,1832,1880,1955,2090,2214,2351,2425,2444,2421,2408,2362,2312,2225,2111,1997,1878,1785,1708,1659,1617,1591,1540,1471,1504,1580,1652,1735,1786] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 64 128, mass i ∧
  ∀ (i : ℕ), 64 ≤ i → i < 128 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  obtain ⟨ml,hl,rl⟩ := h1 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  obtain ⟨mr,hr,rr⟩ := h2 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  let mass : ℕ → ℕ := fun i => if i < 64 then ml i else mr i
  refine ⟨mass,?_,?_⟩
  · have eqL : ∑ i ∈ Finset.Ico 0 64, mass i = ∑ i ∈ Finset.Ico 0 64, ml i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,(Finset.mem_Ico.mp hi).2]
    have eqR : ∑ i ∈ Finset.Ico 64 128, mass i = ∑ i ∈ Finset.Ico 64 128, mr i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,not_lt_of_ge (Finset.mem_Ico.mp hi).1]
    have numeric : ∀ q : Fin 32, ((#[4401,4493,4579,4593,4626,4651,4662,4674,4686,4686,4667,4572,4496,4484,4446,4412,4334,4189,4025,3882,3752,3660,3614,3603,3599,3590,3568,3637,3794,3946,4148,4308] : Array ℕ)[q.val]?.getD 0) ≤ ((#[2607,2679,2769,2794,2794,2771,2707,2584,2472,2335,2242,2128,2075,2076,2084,2100,2109,2078,2028,2004,1967,1952,1955,1986,2008,2050,2097,2133,2214,2294,2413,2522] : Array ℕ)[q.val]?.getD 0) + ((#[1794,1814,1810,1799,1832,1880,1955,2090,2214,2351,2425,2444,2421,2408,2362,2312,2225,2111,1997,1878,1785,1708,1659,1617,1591,1540,1471,1504,1580,1652,1735,1786] : Array ℕ)[q.val]?.getD 0) := by decide +kernel
    rw [← Finset.sum_Ico_consecutive mass (by decide : 0≤64) (by decide : 64≤128),eqL,eqR]
    exact (numeric k).trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 64
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
