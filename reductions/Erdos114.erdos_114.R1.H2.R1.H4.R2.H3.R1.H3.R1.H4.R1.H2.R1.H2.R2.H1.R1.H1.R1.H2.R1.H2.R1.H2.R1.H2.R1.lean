import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Polynomial Complex Set Finset MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (475:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (575:ℝ) →
  ∀ φ ∈ Icc ((10:ℝ)*(Real.pi/256)) ((21:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[4886,4960,5038,5103,5147,5187,5171,5174,5119,5001,4881,4749,4621,4567,4524,4501,4418,4294,4142,4040,3902,3863,3923,3980,4063,4144,4241,4339,4453,4560,4719,4824] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 0 128, mass i ∧
  ∀ (i : ℕ), 0 ≤ i → i < 128 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 → ‖F.coeff 3‖=3/5 →
  (475:ℝ) ≤ 1000*‖F.coeff 4‖ → 1000*‖F.coeff 4‖ ≤ (575:ℝ) →
  ∀ φ ∈ Icc ((10:ℝ)*(Real.pi/256)) ((21:ℝ)*(Real.pi/256)), F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
  ∀ β ∈ Icc (0:ℝ) Real.pi, (∀ v : ℝ, |(F.coeff 3*Complex.exp ((v:ℂ)*Complex.I)).im|=‖F.coeff 3‖*|Real.sin (v+β)|) →
  ∀ k : Fin 32, β ∈ Icc ((k.val*8:ℕ)*(Real.pi/256)) (((k.val*8+8:ℕ):ℝ)*(Real.pi/256)) →
  ∃ mass : ℕ→ℕ, ((#[4181,4130,4025,3918,3815,3737,3667,3606,3547,3509,3474,3450,3509,3562,3630,3717,3749,3816,3859,3886,3869,3855,3873,4054,4180,4276,4342,4368,4347,4326,4256,4209] : Array ℕ)[k.val]?.getD 0) ≤ ∑ i ∈ Finset.Ico 128 256, mass i ∧
  ∀ (i : ℕ), 128 ≤ i → i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ→ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4 then (1:ℝ≥0∞) else 0) θ (-h)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
    have numeric : ∀ q : Fin 32, 7615 ≤ ((#[4886,4960,5038,5103,5147,5187,5171,5174,5119,5001,4881,4749,4621,4567,4524,4501,4418,4294,4142,4040,3902,3863,3923,3980,4063,4144,4241,4339,4453,4560,4719,4824] : Array ℕ)[q.val]?.getD 0) + ((#[4181,4130,4025,3918,3815,3737,3667,3606,3547,3509,3474,3450,3509,3562,3630,3717,3749,3816,3859,3886,3869,3855,3873,4054,4180,4276,4342,4368,4347,4326,4256,4209] : Array ℕ)[q.val]?.getD 0) := by decide +kernel
    rw [← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_Ico_consecutive mass (by decide : 0≤128) (by decide : 128≤256),eqL,eqR]
    exact (numeric k).trans (Nat.add_le_add hl hr)
  · intro i il iu θ hθ
    by_cases e : i < 128
    · simpa [mass,e] using rl i il e θ hθ
    · simpa [mass,e] using rr i (le_of_not_gt e) iu θ hθ
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
