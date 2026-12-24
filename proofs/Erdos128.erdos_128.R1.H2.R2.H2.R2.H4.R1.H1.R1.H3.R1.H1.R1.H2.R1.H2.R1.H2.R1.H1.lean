import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Fill the deficit of a short pair with a constant weight on part 3. -/

open Set (Icc)
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s B h Q hs hsize hcut i hi
  let t := (h-s i-s 2)/s 3
  have heq : t*s 3 = h-s i-s 2 := div_mul_cancel₀ _ hs.ne'
  obtain ⟨hshort, hlong⟩ := hsize i hi
  have ht : t ∈ Icc 0 1 := by
    constructor
    · apply div_nonneg _ hs.le
      linarith
    · apply (div_le_iff₀ hs).2
      linarith
  have hcost : Q < 50*(B i 2+t*(B i 3+B 2 3)) := by
    interval_cases i
    · have hm : h ≤ s 0*(1:ℚ)+s 1*(0:ℚ)+s 2*(1:ℚ)+s 3*t := by linarith
      have hr := hcut 1 0 1 t (by simp) (by simp) (by simp) ht hm
      linarith only [show
        50*(B 0 1*(1:ℚ)*0+B 0 2*1*1+B 0 3*1*t+B 1 2*0*1+B 1 3*0*t+B 2 3*1*t)
          = 50*(B 0 2+t*(B 0 3+B 2 3)) by ring, hr]
    · have hm : h ≤ s 0*(0:ℚ)+s 1*(1:ℚ)+s 2*(1:ℚ)+s 3*t := by linarith
      have hr := hcut 0 1 1 t (by simp) (by simp) (by simp) ht hm
      linarith only [show
        50*(B 0 1*(0:ℚ)*1+B 0 2*0*1+B 0 3*0*t+B 1 2*1*1+B 1 3*1*t+B 2 3*1*t)
          = 50*(B 1 2+t*(B 1 3+B 2 3)) by ring, hr]
  calc
    Q*s 3 < (50*(B i 2+t*(B i 3+B 2 3)))*s 3 := mul_lt_mul_of_pos_right hcost hs
    _ = 50*(B i 2*s 3+(t*s 3)*(B i 3+B 2 3)) := by ring
    _ = _ := by rw [heq]
