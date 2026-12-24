import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (0:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (200:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[4401,4493,4579,4593,4626,4651,4662,4674,4686,4686,4667,4572,4496,4484,4446,4412,4334,4189,4025,3882,3752,3660,3614,3603,3599,3590,3568,3637,3794,3946,4148,4308] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 0 128, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 128 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (0:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (200:ℝ) →
  ∀ φ ∈ Icc ((0:ℝ)*(Real.pi/256)) ((43:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[4212,4034,3828,3695,3538,3434,3446,3422,3405,3429,3464,3551,3665,3804,3971,4100,4199,4249,4282,4301,4376,4425,4473,4497,4498,4503,4501,4481,4463,4455,4400,4317] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 128 256, mass i ∧
  ∀ (i : ℕ), 128 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 F hF hd hc c3 lo hi φ hφ phase β hβ lower
  have cover : ∀ (m : ℕ), 0 < m → ∀ (x d : ℝ), 0 ≤ x → x ≤ (m:ℝ)*d → ∃ k : Fin m, (k.val:ℝ)*d ≤ x ∧ x ≤ ((k.val+1:ℕ):ℝ)*d := by
    intro m hm x d nonneg upper
    induction m with
    | zero => omega
    | succ n ih =>
      by_cases last : (n:ℝ)*d ≤ x
      · exact ⟨⟨n,Nat.lt_succ_self n⟩,last,upper⟩
      · have hn : 0 < n := by
          by_contra! h
          have hn : n=0 := by omega
          simp only [hn,Nat.cast_zero,zero_mul] at last
          exact last nonneg
        obtain ⟨k,lo,hi⟩ := ih hn (le_of_lt (lt_of_not_ge last))
        exact ⟨⟨k.val,k.isLt.trans (Nat.lt_succ_self n)⟩,lo,hi⟩
  obtain ⟨k,kl,ku⟩ := cover 32 (by decide) β (Real.pi/32) hβ.1 (by linarith only [hβ.2])
  have hk : β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) := by
    constructor
    · change (((k.val*8:ℕ):ℝ)*(Real.pi/256)) ≤ β
      have e : (((k.val*8:ℕ):ℝ)*(Real.pi/256)) = (k.val:ℝ)*(Real.pi/32) := by push_cast; ring
      rw [e]
      exact kl
    · change β ≤ (((k.val*8+8:ℕ):ℝ)*(Real.pi/256))
      have e : (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) = ((k.val+1:ℕ):ℝ)*(Real.pi/32) := by push_cast; ring
      rw [e]
      exact ku
  obtain ⟨ml,hl,rl⟩ := h1 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  obtain ⟨mr,hr,rr⟩ := h2 F hF hd hc c3 lo hi φ hφ phase β hβ lower k hk
  let mass : ℕ → ℕ := fun i => if i < 128 then ml i else mr i
  refine ⟨mass,?_,?_⟩
  · have eqL : ∑ i ∈ Finset.Ico 0 128, mass i = ∑ i ∈ Finset.Ico 0 128, ml i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,(Finset.mem_Ico.mp hi).2]
    have eqR : ∑ i ∈ Finset.Ico 128 256, mass i = ∑ i ∈ Finset.Ico 128 256, mr i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mass,not_lt_of_ge (Finset.mem_Ico.mp hi).1]
    have numeric : ∀ q : Fin 32, 7615 ≤ ((#[4401,4493,4579,4593,4626,4651,4662,4674,4686,4686,4667,4572,4496,4484,4446,4412,4334,4189,4025,3882,3752,3660,3614,3603,3599,3590,3568,3637,3794,3946,4148,4308] : Array ℕ)[q.val]?.getD 0) + ((#[4212,4034,3828,3695,3538,3434,3446,3422,3405,3429,3464,3551,3665,3804,3971,4100,4199,4249,4282,4301,4376,4425,4473,4497,4498,4503,4501,4481,4463,4455,4400,4317] : Array ℕ)[q.val]?.getD 0) := by decide +kernel
    rw [← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_Ico_consecutive mass (by decide : 0≤128) (by decide : 128≤256),eqL,eqR]
    exact (numeric k).trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 128
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
