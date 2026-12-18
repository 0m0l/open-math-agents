import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  intro S T' hT t ht
  obtain ⟨h01, h02, h12, hcol⟩ := hT t ht
  rw [collinear_iff_of_mem (p₀ := (t.1 : ℝ²)) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hb⟩ := hv (t.2.1 : ℝ²) (by simp)
  obtain ⟨rc, hc⟩ := hv (t.2.2 : ℝ²) (by simp)
  have eb0 : (t.2.1 : ℝ²) 0 = rb * v 0 + (t.1 : ℝ²) 0 := by rw [hb]; simp [vadd_eq_add]
  have ec0 : (t.2.2 : ℝ²) 0 = rc * v 0 + (t.1 : ℝ²) 0 := by rw [hc]; simp [vadd_eq_add]
  have hrb : rb * v 0 ≠ 0 := by
    intro h
    apply h01
    rw [eb0, h, zero_add]
  have hrc : rc * v 0 ≠ 0 := by
    intro h
    apply h02
    rw [ec0, h, zero_add]
  have hrb' : rb ≠ 0 := left_ne_zero_of_mul hrb
  have hv0 : v 0 ≠ 0 := right_ne_zero_of_mul hrb
  refine ⟨rc / rb, div_ne_zero (left_ne_zero_of_mul hrc) hrb', ?_, ?_, ?_⟩
  · intro h
    rw [div_eq_one_iff_eq hrb'] at h
    apply h12
    rw [eb0, ec0, h]
  · rw [hc, hb]
    simp only [vadd_eq_add]
    rw [smul_add, smul_smul, div_mul_cancel₀ rc hrb']
    module
  · rw [ec0, eb0, add_sub_cancel_right, add_sub_cancel_right, mul_div_mul_right _ _ hv0]

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2.leaf
