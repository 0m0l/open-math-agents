import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the cuts with only one remainder class present. -/

open Set (Icc univ)
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s B h Q pos0 pos1 mass0 mass1 cuts
  let k := max 0 (h-s 2-s 3)
  have k0 : 0 ≤ k := le_max_left _ _
  have k0cap : k ≤ s 0 := max_le pos0.le (by linarith only [mass0])
  have k1cap : k ≤ s 1 := max_le pos1.le (by linarith only [mass1])
  have deficit : h-s 2-s 3 ≤ k := le_max_right _ _
  let a := k/s 0
  let b := k/s 1
  have ha : a∈Icc 0 1 := ⟨div_nonneg k0 pos0.le, (div_le_one₀ pos0).2 k0cap⟩
  have hb : b∈Icc 0 1 := ⟨div_nonneg k0 pos1.le, (div_le_one₀ pos1).2 k1cap⟩
  have ma : s 0*a = k := mul_div_cancel₀ _ pos0.ne'
  have mb : s 1*b = k := mul_div_cancel₀ _ pos1.ne'
  have xa := cuts a 0 1 1 ha (by simp) (by simp) (by simp) (by linarith only [ma, deficit])
  have xb := cuts 0 b 1 1 (by simp) hb (by simp) (by simp) (by linarith only [mb, deficit])
  simp only [mul_zero, zero_mul, mul_one, zero_add, add_zero] at xa xb
  have left : s 0*(Q/50-B 2 3)<k*(B 0 2+B 0 3) := by
    have x := mul_lt_mul_of_pos_right xa pos0
    linear_combination x/50 + ma*(B 0 2+B 0 3)
  have right : s 1*(Q/50-B 2 3)<k*(B 1 2+B 1 3) := by
    have x := mul_lt_mul_of_pos_right xb pos1
    linear_combination x/50 + mb*(B 1 2+B 1 3)
  exact ⟨left, right⟩
